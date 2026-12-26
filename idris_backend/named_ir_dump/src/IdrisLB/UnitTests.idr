||| Unit tests of the passes over the translated program: the substitution (`IdrisLB.Term`),
||| the reduction of a redex (`IdrisLB.PostPass`), the parameters dropped and the
||| simplifier (`IdrisLB.Simplify`). The goldens of the translated examples cover what the
||| examples reach; these cover what they do not, such as a binder renamed against capture.
||| `pack --no-prompt run named-ir-dump-tests.ipkg`: one line per failure, the count, exit 1
||| on any failure.
module IdrisLB.UnitTests

import Data.List
import Data.SortedSet
import Data.String
import System
import IdrisLB.SExp
import IdrisLB.Term
import IdrisLB.PostPass
import IdrisLB.Simplify

%default covering

show' : LB -> String
show' = render 0 . toSExp

showFuncs : List Func -> String
showFuncs fs = unwords (map (\f => "(" ++ f.name ++ " " ++ show' f.body ++ ")") fs)

record Test where
  constructor MkTest
  name : String
  got : String
  want : String

||| A test on terms: compared structurally, shown as S-expressions.
term : String -> LB -> LB -> Test
term n got want = MkTest n (if got == want then "=" else show' got) (if got == want then "=" else show' want)

||| A test on programs.
funcs : String -> List Func -> List Func -> Test
funcs n got want =
  let same = length got == length want
             && all (\(f, g) => f.name == g.name && f.body == g.body) (zip got want) in
  MkTest n (if same then "=" else showFuncs got) (if same then "=" else showFuncs want)

v : String -> LB
v = Var

plus : LB -> LB -> LB
plus a b = App (Op "plusInt") [a, b]

call : String -> List LB -> LB
call f = App (Call f)

substTests : List Test
substTests =
  [ term "subst: a free variable"
      (subst [("x", IntL 1)] (plus (v "x") (v "y")))
      (plus (IntL 1) (v "y"))
  , term "subst: a lambda binding the name hides it"
      (subst [("x", IntL 1)] (Lam ["x"] (v "x")))
      (Lam ["x"] (v "x"))
  , term "subst: simultaneous, a value put in is not substituted again"
      (subst [("a", v "b"), ("b", v "a")] (Tuple [v "a", v "b"]))
      (Tuple [v "b", v "a"])
  , term "subst: a lambda that would capture is renamed"
      (subst [("x", v "y")] (Lam ["y"] (plus (v "x") (v "y"))))
      (Lam ["y'1"] (plus (v "y") (v "y'1")))
  , term "subst: the fresh name avoids the body's free variables"
      (subst [("x", v "y")] (Lam ["y"] (Tuple [v "x", v "y", v "y'1"])))
      (Lam ["y'2"] (Tuple [v "y", v "y'2", v "y'1"]))
  , term "subst: an alternative that would capture is renamed"
      (subst [("x", v "p")] (Case (v "s") [MkAlt "C" "p" (Tuple [v "x", v "p"])]))
      (Case (v "s") [MkAlt "C" "p'1" (Tuple [v "p", v "p'1"])])
  , term "subst: the scrutinee is not under the alternative's binder"
      (subst [("x", v "p")] (Case (v "x") [MkAlt "C" "p" (v "p")]))
      (Case (v "p") [MkAlt "C" "p" (v "p")])
  , term "subst: no renaming where the name is not free"
      (subst [("x", v "y")] (Lam ["y"] (v "y")))
      (Lam ["y"] (v "y"))
  , term "subst: only the capturing parameter is renamed"
      (subst [("x", v "y")] (Lam ["y", "z"] (Tuple [v "x", v "y", v "z"])))
      (Lam ["y'1", "z"] (Tuple [v "y", v "y'1", v "z"]))
  , term "subst: renamed under a renamed binder"
      (subst [("x", v "y")] (Lam ["y"] (Lam ["w"] (Tuple [v "x", v "y", v "w"]))))
      (Lam ["y'1"] (Lam ["w"] (Tuple [v "y", v "y'1", v "w"])))
  , term "subst: an inner binder of the same name as the value's variable"
      (subst [("x", v "y")] (Lam ["a"] (Tuple [v "x", Lam ["y"] (plus (v "x") (v "y"))])))
      (Lam ["a"] (Tuple [v "y", Lam ["y'1"] (plus (v "y") (v "y'1"))]))
  ]

redexTests : List Test
redexTests =
  [ term "reduceRedex: a variable put under a binder of its name"
      (fst (reduceRedex empty ["a"] (Lam ["y"] (Tuple [v "a", v "y"])) [v "y"]))
      (Lam ["y'1"] (Tuple [v "y", v "y'1"]))
  , term "reduceRedex: a parameter left bound is renamed against capture"
      (fst (reduceRedex empty ["a", "b"] (Tuple [v "a", v "b", v "b"]) [v "b", call "f" [IntL 1]]))
      (App (Lam ["b'1"] (Tuple [v "b", v "b'1", v "b'1"])) [call "f" [IntL 1]])
  , term "reduceRedex: a value used twice stays bound"
      (fst (reduceRedex empty ["a"] (plus (v "a") (v "a")) [call "f" [IntL 1]]))
      (App (Lam ["a"] (plus (v "a") (v "a"))) [call "f" [IntL 1]])
  , term "reduceRedex: a value used once under a lambda stays bound"
      (fst (reduceRedex empty ["a"] (Lam ["z"] (v "a")) [call "f" [IntL 1]]))
      (App (Lam ["a"] (Lam ["z"] (v "a"))) [call "f" [IntL 1]])
  , term "reduceRedex: an unused value is dropped, extra arguments apply"
      (fst (reduceRedex empty ["a"] (v "g") [call "f" [IntL 1], IntL 2]))
      (App (v "g") [IntL 2])
  ]

none : SortedSet String
none = empty

dropTests : List Test
dropTests =
  let f = MkFunc "f" (Lam ["x", "y"] (v "y"))
      user = \args => MkFunc "main" (Lam ["w"] (call "f" args)) in
  [ funcs "dropUnused: an unread parameter, from the function and its calls"
      (dropUnused none [f, user [IntL 1, IntL 2]])
      [MkFunc "f" (Lam ["y"] (v "y")), user [IntL 2]]
  , funcs "dropUnused: a call with more arguments keeps the extra ones"
      (dropUnused none [f, user [IntL 1, IntL 2, IntL 3]])
      [MkFunc "f" (Lam ["y"] (v "y")), user [IntL 2, IntL 3]]
  , funcs "dropUnused: not for a protected name"
      (dropUnused (fromList ["f", "main"]) [f, user [IntL 1, IntL 2]])
      [f, user [IntL 1, IntL 2]]
  , funcs "dropUnused: not for a function referred to as a value"
      (dropUnused none [f, MkFunc "main" (Lam ["w"] (Tuple [Call "f", call "f" [IntL 1, IntL 2]]))])
      [f, MkFunc "main" (Lam ["w"] (Tuple [Call "f", call "f" [IntL 1, IntL 2]]))]
  , funcs "dropUnused: not for a function called with too few arguments"
      (dropUnused none [f, user [IntL 1]])
      [f, user [IntL 1]]
  , funcs "dropUnused: never the run's tuple"
      (dropUnused none [MkFunc "g" (Lam [runtimeName, "x"] (IntL 0)),
                        MkFunc "main" (Lam ["w"] (call "g" [v runtimeName, IntL 1]))])
      [MkFunc "g" (Lam [runtimeName] (IntL 0)),
       MkFunc "main" (Lam ["w"] (call "g" [v runtimeName]))]
  , funcs "dropUnused: a function that reads none keeps one"
      (dropUnused none [MkFunc "g" (Lam ["x", "y"] (IntL 0)), MkFunc "main" (Lam ["w"] (call "g" [IntL 1, IntL 2]))])
      [MkFunc "g" (Lam ["x"] (IntL 0)), MkFunc "main" (Lam ["w"] (call "g" [IntL 1]))]
  ]

-- the protected entry for `optimise`
entry : SortedSet String
entry = fromList ["main"]

simplifyTests : List Test
simplifyTests =
  [ funcs "optimise: a case on a constructor with a call in a field stays (its effect)"
      (optimise none entry
        [MkFunc "main" (Lam ["w"] (Case (Inj "Box" 0 (Tuple [call "eff" [v "w"]]))
                                        [MkAlt "Box" "b" (v "w")])),
         MkFunc "eff" (Lam ["w"] (App (Op "prim_putStr") [v "w"]))])
      [MkFunc "main" (Lam ["w"] (Case (Inj "Box" 0 (Tuple [call "eff" [v "w"]]))
                                      [MkAlt "Box" "b" (v "w")])),
       MkFunc "eff" (Lam ["w"] (App (Op "prim_putStr") [v "w"]))]
  , funcs "optimise: a case on a constructor with inert fields is decided"
      (optimise none entry
        [MkFunc "main" (Lam ["w"] (Case (Inj "P" 0 (Tuple [IntL 1, IntL 2]))
                                        [MkAlt "P" "p" (App (Sel 2) [v "p"])]))])
      [MkFunc "main" (Lam ["w"] (IntL 2))]
  , funcs "optimise: a comparison of literals decides its case"
      (optimise none entry
        [MkFunc "main" (Lam ["w"] (Case (App (Op "ltInt") [IntL 1, IntL 2])
                                        [MkAlt "False" "_" (IntL 0), MkAlt "True" "_" (IntL 1)]))])
      [MkFunc "main" (Lam ["w"] (IntL 1))]
  , funcs "optimise: the literals compared as the 64-bit Ints the loader reads"
      (optimise none entry
        [MkFunc "main" (Lam ["w"] (Case (App (Op "eqInt") [IntL 18446744073709551616, IntL 0])
                                        [MkAlt "False" "_" (IntL 0), MkAlt "True" "_" (IntL 1)]))])
      [MkFunc "main" (Lam ["w"] (IntL 1))]
  , funcs "optimise: a lambda around a call with every argument is the function"
      (optimise none entry
        [MkFunc "main" (Lam ["w"] (call "g" [Lam ["x", "y"] (call "f" [v "x", v "y"])])),
         MkFunc "f" (Lam ["a", "b"] (call "f" [v "b", v "a"])),
         MkFunc "g" (Lam ["h"] (call "g" [v "h"]))])
      [MkFunc "main" (Lam ["w"] (call "g" [Call "f"])),
       MkFunc "f" (Lam ["a", "b"] (call "f" [v "b", v "a"])),
       MkFunc "g" (Lam ["h"] (call "g" [v "h"]))]
  , funcs "optimise: not where the function would run before the lambda's last argument"
      (optimise none entry
        [MkFunc "main" (Lam ["w"] (call "g" [Lam ["x", "y"] (call "f" [v "x", v "y"])])),
         MkFunc "f" (Lam ["a"] (call "f" [v "a"])),
         MkFunc "g" (Lam ["h"] (call "g" [v "h"]))])
      [MkFunc "main" (Lam ["w"] (call "g" [Lam ["x", "y"] (call "f" [v "x", v "y"])])),
       MkFunc "f" (Lam ["a"] (call "f" [v "a"])),
       MkFunc "g" (Lam ["h"] (call "g" [v "h"]))]
  , funcs "optimise: a leaf goes in with the parameters it has after the drop"
      (optimise none entry
        [MkFunc "main" (Lam ["w"] (call "f" [IntL 0, Lam ["n"] (plus (v "n") (IntL 1)), IntL 7])),
         MkFunc "f" (Lam ["i", "k"] (v "k"))])
      [MkFunc "main" (Lam ["w"] (IntL 8)),
       MkFunc "f" (Lam ["k"] (v "k"))]
  , funcs "optimise: an unread parameter dropped, the let feeding it next"
      (optimise none entry
        [MkFunc "k" (Lam ["a", "b"] (call "heavy" [call "heavy" [v "b"]])),
         MkFunc "main" (Lam ["w"] (App (Lam ["t"] (call "k" [v "t", IntL 3])) [call "heavy" [v "w"]])),
         MkFunc "heavy" (Lam ["w"] (call "heavy" [v "w"]))])
      [MkFunc "k" (Lam ["b"] (call "heavy" [call "heavy" [v "b"]])),
       MkFunc "main" (Lam ["w"] (call "k" [IntL 3])),
       MkFunc "heavy" (Lam ["w"] (call "heavy" [v "w"]))]
  , funcs "optimise: a case on a variable an enclosing case decided"
      (optimise none entry
        [MkFunc "main" (Lam ["w", "xs"]
          (Case (v "xs") [MkAlt "NIL" "a" (IntL 0),
                          MkAlt "CONS" "b" (Case (v "xs") [MkAlt "NIL" "c" (IntL 1),
                                                           MkAlt "CONS" "d" (call "g" [v "d"])])]))])
      [MkFunc "main" (Lam ["w", "xs"]
          (Case (v "xs") [MkAlt "NIL" "a" (IntL 0), MkAlt "CONS" "b" (call "g" [v "b"])]))]
  , funcs "optimise: not where the variable is bound again"
      (optimise none entry
        [MkFunc "main" (Lam ["w", "xs"]
          (Case (v "xs") [MkAlt "NIL" "a" (IntL 0),
                          MkAlt "CONS" "b" (App (Call "h") [Lam ["xs"] (Case (v "xs") [MkAlt "NIL" "c" (IntL 1),
                                                                                       MkAlt "CONS" "d" (v "d")])])]))])
      [MkFunc "main" (Lam ["w", "xs"]
          (Case (v "xs") [MkAlt "NIL" "a" (IntL 0),
                          MkAlt "CONS" "b" (App (Call "h") [Lam ["xs"] (Case (v "xs") [MkAlt "NIL" "c" (IntL 1),
                                                                                       MkAlt "CONS" "d" (v "d")])])]))]
  , funcs "optimise: not where the payload's variable is bound again"
      (optimise none entry
        [MkFunc "main" (Lam ["w", "xs"]
          (Case (v "xs") [MkAlt "NIL" "a" (IntL 0),
                          MkAlt "CONS" "b" (App (Call "h") [Lam ["b"] (Case (v "xs") [MkAlt "NIL" "c" (IntL 1),
                                                                                      MkAlt "CONS" "d" (v "d")])])]))])
      [MkFunc "main" (Lam ["w", "xs"]
          (Case (v "xs") [MkAlt "NIL" "a" (IntL 0),
                          MkAlt "CONS" "b" (App (Call "h") [Lam ["b"] (Case (v "xs") [MkAlt "NIL" "c" (IntL 1),
                                                                                      MkAlt "CONS" "d" (v "d")])])]))]
  , funcs "optimise: a record rebuilt from its fields is the variable"
      (optimise none entry
        [MkFunc "main" (Lam ["w", "r"]
          (Case (v "r") [MkAlt "R" "p" (call "k" [Inj "R" 0 (Tuple [App (Sel 1) [v "p"], App (Sel 2) [v "p"]])])])),
         MkFunc "k" (Lam ["r"] (call "k" [v "r"]))])
      [MkFunc "main" (Lam ["w", "r"] (Case (v "r") [MkAlt "R" "p" (call "k" [v "r"])])),
       MkFunc "k" (Lam ["r"] (call "k" [v "r"]))]
  , funcs "optimise: a record with its fields in another order is built"
      (optimise none entry
        [MkFunc "main" (Lam ["w", "r"]
          (Case (v "r") [MkAlt "R" "p" (call "k" [Inj "R" 0 (Tuple [App (Sel 2) [v "p"], App (Sel 1) [v "p"]])])])),
         MkFunc "k" (Lam ["r"] (call "k" [v "r"]))])
      [MkFunc "main" (Lam ["w", "r"]
          (Case (v "r") [MkAlt "R" "p" (call "k" [Inj "R" 0 (Tuple [App (Sel 2) [v "p"], App (Sel 1) [v "p"]])])])),
       MkFunc "k" (Lam ["r"] (call "k" [v "r"]))]
  ]

-- a fold over a record of functions passed along unchanged, as a graph program's `minChildren`
-- passes its `WeightOps`: `fold r x = fst r (fold r x) x`
recordFold : Func
recordFold = MkFunc "fold" (Lam ["r", "x"]
  (Case (v "r") [MkAlt "R" "p" (App (Sel 1) [v "p", call "fold" [v "r", v "x"], v "x"])]))

recordMain : Func
recordMain = MkFunc "main" (Lam ["w"] (call "fold" [Call "ops", v "w"]))

add : Func
add = MkFunc "add" (Lam ["a", "b"] (call "add" [v "b", v "a"]))

zero : Func
zero = MkFunc "zero" (Inj "Z" 0 (Tuple []))

ops : Func
ops = MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", IntL 0]))

-- `fold` with `n` calls around its body, past `recordCopyLimit` for n = 80
big : Nat -> LB
big n = Lam ["r", "x"] (Case (v "r") [MkAlt "R" "p" (nest n (App (Sel 1) [v "p", v "x", v "x"]))])
  where
  nest : Nat -> LB -> LB
  nest Z e = e
  nest (S k) e = call "add" [nest k e, v "x"]

bool : Bool -> LB
bool b = if b then Inj "True" 1 (Tuple []) else Inj "False" 0 (Tuple [])

-- `case sc of False => f; True => t`
ifte : LB -> LB -> LB -> LB
ifte sc f t = Case sc [MkAlt "False" "_" f, MkAlt "True" "_" t]

-- a function that calls itself, so that no call of it is put in place
loop : Func
loop = MkFunc "loop" (Lam ["x"] (call "loop" [v "x"]))

mainOf : List String -> LB -> Func
mainOf ps b = MkFunc "main" (Lam ps b)

caseTests : List Test
caseTests =
  [ funcs "optimise: a case on the constructors another case gives"
      (optimise none entry
        [mainOf ["w", "b"] (ifte (ifte (v "b") (bool True) (bool False)) (call "loop" [IntL 1]) (call "loop" [IntL 2])), loop])
      [mainOf ["w", "b"] (ifte (v "b") (call "loop" [IntL 2]) (call "loop" [IntL 1])), loop]
  , funcs "optimise: its payload put in, a variable of the outer alternative not captured"
      (optimise none entry
        [mainOf ["w", "p"] (Case (Case (v "w") [MkAlt "A" "p" (Inj "J" 0 (Tuple [IntL 1])), MkAlt "B" "q" (Inj "N" 1 (Tuple []))])
                                 [MkAlt "J" "j" (call "loop" [plus (App (Sel 1) [v "j"]) (v "p")]), MkAlt "N" "n" (IntL 0)]), loop])
      [mainOf ["w", "p"] (Case (v "w") [MkAlt "A" "p'1" (call "loop" [plus (IntL 1) (v "p")]), MkAlt "B" "q" (IntL 0)]), loop]
  , (let two = mainOf ["w", "b"] (Case (Case (v "b") [MkAlt "A" "_" (bool True), MkAlt "B" "_" (bool True)])
                                       [MkAlt "False" "_" (IntL 0), MkAlt "True" "_" (call "loop" [plus (v "w") (plus (v "w") (IntL 1))])]) in
     funcs "optimise: not where that copies an alternative of some size"
      (optimise none entry [two, loop]) [two, loop])
  , (let open' = mainOf ["w", "b"] (ifte (ifte (v "b") (bool True) (call "loop" [v "w"])) (IntL 1) (IntL 2)) in
     funcs "optimise: not where a result of the inner case is not known"
      (optimise none entry [open', loop]) [open', loop])
  ]

letTests : List Test
letTests =
  let heavy = call "loop" [v "w"]
      bind = \x, e, b => App (Lam [x] b) [e]
      branches = \sc => ifte sc (call "loop" [v "t"]) (plus (v "t") (IntL 1)) in
  [ funcs "optimise: a call used once on every path goes into the branches"
      (optimise none entry [mainOf ["w", "b"] (bind "t" heavy (branches (v "b"))), loop])
      [mainOf ["w", "b"] (ifte (v "b") (call "loop" [heavy]) (plus heavy (IntL 1))), loop]
  , (let e = mainOf ["w", "b"] (bind "t" heavy (branches heavy)) in
     funcs "optimise: not past a case on a computation" (optimise none entry [e, loop]) [e, loop])
  , (let e = mainOf ["w", "b"] (bind "c" heavy (bind "t" heavy (plus (branches (v "c")) (v "c")))) in
     funcs "optimise: not past a case on another let" (optimise none entry [e, loop]) [e, loop])
  , (let e = mainOf ["w", "b"] (bind "t" (ifte (v "w") heavy (IntL 1)) (branches (v "b"))) in
     funcs "optimise: not a case block" (optimise none entry [e, loop]) [e, loop])
  -- the same through a leaf: its parameter `a` stands for the caller's argument
  , funcs "optimise: a leaf's call goes into the branches of its case on a variable"
      (optimise none entry [mainOf ["w", "b"] (call "pick" [v "b", heavy]), pick, loop])
      [mainOf ["w", "b"] (ifte (v "b") heavy (plus heavy (IntL 1))), pick, loop]
  , (let e = mainOf ["w", "b"] (call "pick" [heavy, call "loop" [plus (v "w") (IntL 1)]]) in
     funcs "optimise: not a leaf whose case would then be on a computation"
      (optimise none entry [e, pick, loop]) [e, pick, loop])
  ]
  where
  -- `pick a b = case a of False => b; True => b + 1`
  pick : Func
  pick = MkFunc "pick" (Lam ["a", "b"] (ifte (v "a") (v "b") (plus (v "b") (IntL 1))))

wrapperTests : List Test
wrapperTests =
  [ funcs "optimise: a wrapper goes in, its call the caller's own"
      (optimise none entry
        [mainOf ["w"] (call "loop" [call "wr" [v "w"]]),
         MkFunc "wr" (Lam ["x"] (plus (call "loop" [v "x"]) (IntL 1))), loop])
      [mainOf ["w"] (call "loop" [plus (call "loop" [v "w"]) (IntL 1)]),
       MkFunc "wr" (Lam ["x"] (plus (call "loop" [v "x"]) (IntL 1))), loop]
  , (let fs = [mainOf ["w"] (call "loop" [call "wr" [v "w"]]),
               MkFunc "wr" (Lam ["x"] (plus (call "loop" [v "x"]) (IntL 1))), loop] in
     funcs "optimise: not a kept wrapper, which a hint may name by its calls"
      (optimise none (fromList ["main", "wr"]) fs) fs)
  , (let fs = [mainOf ["w"] (call "loop" [call "a" [v "w"]]),
               MkFunc "a" (Lam ["x"] (call "b" [v "x", plus (v "x") (IntL 1)])),
               MkFunc "b" (Lam ["x", "y"] (ifte (v "x") (v "y") (call "a" [v "y"]))), loop] in
     funcs "optimise: not one in a recursion, a function and its case block" (optimise none entry fs) fs)
  , (let fs = [mainOf ["w"] (call "loop" [call "blk" [v "w"]]),
               MkFunc "blk" (Lam ["x"] (ifte (v "x") (IntL 1) (call "loop" [v "x"]))), loop] in
     funcs "optimise: not a block that calls in an alternative" (optimise none entry fs) fs)
  , (let eqO = MkFunc "eqO" (Lam ["a", "b"] (Case (v "a")
                 [MkAlt "LT" "_" (three (v "b") True False False),
                  MkAlt "EQ" "_" (three (v "b") False True False),
                  MkAlt "GT" "_" (three (v "b") False False True)])) in
     funcs "optimise: a comparison with a known Ordering, the case it leaves"
      (optimise none entry [mainOf ["w"] (call "eqO" [v "w", Inj "GT" 2 (Tuple [])]), eqO])
      [mainOf ["w"] (three (v "w") False False True), eqO])
  , (let eqO = MkFunc "eqO" (Lam ["a", "b"] (Case (v "a")
                 [MkAlt "LT" "_" (three (v "b") True False False),
                  MkAlt "EQ" "_" (three (v "b") False True False),
                  MkAlt "GT" "_" (three (v "b") False False True)]))
         e = mainOf ["w", "o"] (call "eqO" [v "w", v "o"]) in
     funcs "optimise: not with one that is not known" (optimise none entry [e, eqO]) [e, eqO])
  , (let eqO = MkFunc "eqO" (Lam ["a", "b"] (Case (v "a")
                 [MkAlt "LT" "_" (three (v "b") True False False),
                  MkAlt "EQ" "_" (three (v "b") False True False),
                  MkAlt "GT" "_" (three (v "b") False False True)])) in
     funcs "optimise: a computation compared with a known Ordering, the case on it"
      (optimise none entry [mainOf ["w"] (call "eqO" [call "loop" [v "w"], Inj "GT" 2 (Tuple [])]), eqO, loop])
      [mainOf ["w"] (three (call "loop" [v "w"]) False False True), eqO, loop])
  ]
  where
  three : LB -> Bool -> Bool -> Bool -> LB
  three sc x y z = Case sc [MkAlt "LT" "_" (bool x), MkAlt "EQ" "_" (bool y), MkAlt "GT" "_" (bool z)]

recordTests : List Test
recordTests =
  [ funcs "optimise: a call on a constant record of functions, its method called by name"
      (optimise none entry
        [recordMain, recordFold, add, zero, MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", Call "zero"]))])
      [MkFunc "main" (Lam ["w"] (call "fold@ops" [v "w"])), recordFold, add, zero,
       MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", Call "zero"])),
       MkFunc "fold@ops" (Lam ["x"] (call "add" [call "fold@ops" [v "x"], v "x"]))]
  , funcs "optimise: not a copy of a big function"
      (optimise none entry
        [recordMain, MkFunc "fold" (big 80), add, ops])
      [recordMain, MkFunc "fold" (big 80), add, ops]
  , funcs "optimise: a copy for each dictionary of a call"
      (optimise (fromList ["D"]) entry
        [MkFunc "main" (Lam ["w"] (call "g" [Call "ops", Inj "D" 0 (Tuple [Call "add"]), v "w"])),
         MkFunc "g" (Lam ["r", "d", "x"]
           (Case (v "d") [MkAlt "D" "p" (App (Sel 1) [v "p", call "g" [v "r", v "d", v "x"], v "x"])])),
         add, ops])
      [MkFunc "main" (Lam ["w"] (call "g@ops@__IdrisDict.0" [v "w"])),
       MkFunc "g" (Lam ["r", "d", "x"]
         (Case (v "d") [MkAlt "D" "p" (App (Sel 1) [v "p", call "g" [v "r", v "d", v "x"], v "x"])])),
       add, ops,
       MkFunc "__IdrisDict.0" (Inj "D" 0 (Tuple [Call "add"])),
       MkFunc "g@ops@__IdrisDict.0" (Lam ["x"] (call "add" [call "g@ops@__IdrisDict.0" [v "x"], v "x"])),
       MkFunc "g@ops" (Lam ["d", "x"]
         (Case (v "d") [MkAlt "D" "p" (App (Sel 1) [v "p", call "g@ops" [v "d", v "x"], v "x"])]))]
  , funcs "optimise: an interface's dictionary that Idris shares as a constant"
      (optimise (fromList ["R"]) entry
        [recordMain, recordFold, add, ops])
      [MkFunc "main" (Lam ["w"] (call "fold@ops" [v "w"])), recordFold, add, ops,
       MkFunc "fold@ops" (Lam ["x"] (call "add" [call "fold@ops" [v "x"], v "x"]))]
  , funcs "optimise: a dictionary that is a field of the one known"
      (optimise (fromList ["R", "O"]) entry
        [MkFunc "main" (Lam ["w"] (call "g" [Inj "O" 0 (Tuple [Call "ops", Call "add"]), v "w"])),
         MkFunc "g" (Lam ["o", "x"] (Case (v "o") [MkAlt "O" "q"
           (call "add" [call "g" [v "o", v "x"], call "fold" [App (Sel 1) [v "q"], v "x"]])])),
         recordFold, add, ops])
      [MkFunc "main" (Lam ["w"] (call "g@__IdrisDict.0" [v "w"])),
       MkFunc "g" (Lam ["o", "x"] (Case (v "o") [MkAlt "O" "q"
         (call "add" [call "g" [v "o", v "x"], call "fold" [App (Sel 1) [v "q"], v "x"]])])),
       recordFold, add, ops,
       MkFunc "__IdrisDict.0" (Inj "O" 0 (Tuple [Call "ops", Call "add"])),
       MkFunc "g@__IdrisDict.0" (Lam ["x"]
         (call "add" [call "g@__IdrisDict.0" [v "x"], call "fold@ops" [v "x"]])),
       MkFunc "fold@ops" (Lam ["x"] (call "add" [call "fold@ops" [v "x"], v "x"]))]
  -- `twice` reads the record it is a field of, as a method that calls another by the
  -- record's name does: without end if the record were put in again inside itself
  , (let twice = Lam ["y"] (Case (Call "ops") [MkAlt "R" "q" (App (Sel 1) [v "q", call "loop" [v "y"], v "y"])])
         self = MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", twice]))
         use = MkFunc "use" (Lam ["r", "x"] (Case (v "r") [MkAlt "R" "p" (App (Sel 2) [v "p", call "use" [v "r", v "x"]])])) in
     funcs "optimise: a record whose function reads the record itself"
      (optimise none entry [MkFunc "main" (Lam ["w"] (call "use" [Call "ops", v "w"])), use, add, loop, self])
      (let twice' = Lam ["y"] (call "add" [call "loop" [v "y"], v "y"]) in
       [MkFunc "main" (Lam ["w"] (call "use@ops" [v "w"])), use, add, loop,
        MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", twice'])),
        MkFunc "use@ops" (Lam ["x"] (App twice' [call "use@ops" [v "x"]]))]))
  , funcs "optimise: not on a constant record without a function"
      (optimise none entry
        [recordMain, recordFold, MkFunc "ops" (Inj "R" 0 (Tuple [IntL 1, IntL 2]))])
      [recordMain, recordFold, MkFunc "ops" (Inj "R" 0 (Tuple [IntL 1, IntL 2]))]
  , funcs "optimise: not on a constant record with data written out in a field"
      (optimise none entry
        [recordMain, recordFold, add, MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", Inj "P" 0 (Tuple [IntL 1])]))])
      [recordMain, recordFold, add, MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", Inj "P" 0 (Tuple [IntL 1])]))]
  , funcs "optimise: not on a constant record with a field to compute"
      (optimise none entry
        [recordMain, recordFold, add, MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", call "add" [IntL 1, IntL 2]]))])
      [recordMain, recordFold, add, MkFunc "ops" (Inj "R" 0 (Tuple [Call "add", call "add" [IntL 1, IntL 2]]))]
  , funcs "optimise: not on a constant list of functions"
      (optimise none entry
        [recordMain, recordFold, add, MkFunc "ops" (Inj "_builtin.CONS" 1 (Tuple [Call "add", Inj "_builtin.NIL" 0 (Tuple [])]))])
      [recordMain, recordFold, add, MkFunc "ops" (Inj "_builtin.CONS" 1 (Tuple [Call "add", Inj "_builtin.NIL" 0 (Tuple [])]))]
  ]

main : IO ()
main = do
  let tests = substTests ++ redexTests ++ dropTests ++ simplifyTests ++ caseTests ++ letTests ++ wrapperTests ++ recordTests
      failed = filter (\t => t.got /= t.want) tests
  for_ failed $ \t => putStrLn ("FAIL " ++ t.name ++ "\n  got  " ++ t.got ++ "\n  want " ++ t.want)
  putStrLn (show (minus (length tests) (length failed)) ++ "/" ++ show (length tests) ++ " passed")
  if null failed then pure () else exitWith (ExitFailure 1)
