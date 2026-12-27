#!/bin/sh
# Builds the web page of the documents: build/site/ with index.html and, of every Typst file
# under docs/, NAME.pdf and NAME.html. The HTML is Typst's export (experimental there),
# finished below: the stylesheet, a line to the index and the PDF, an id on every heading
# (#s5.2 is section 5.2) and the contents made from them. Needs typst and perl.
set -eu
cd "$(dirname "$0")/.."
sh docs/build.sh
S=build/site
mkdir -p "$S"
rm -f "$S"/*.html "$S"/*.pdf "$S"/*.css
cp docs/site.css "$S/"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

# The documents in the index's order: the file's name and what the index says of it. A Typst
# file that is not here stops the build, so a new document is not forgotten.
cat > "$T/list" << 'EOF'
lambdam-language-manual	LambdaM, the source language
lambdabase-language-manual	LambdaBase, the core language that LambdaM is compiled to
client-manual	the client: building, the options, the interactive mode, the two engines, a service
typechecking-spec	the static semantics of LambdaM
primitive-semantics-spec	what each primitive operation yields
endpoint-protocol-spec	the job a client hands to an endpoint, its result, the routes of a service
lambdabase-toolchain-concept	the design of the loader for <code>.lbs</code> files
EOF

for f in docs/*.typ docs/specs/*.typ; do
  n=$(basename "${f%.typ}")
  grep -q "^$n	" "$T/list" || { echo "site: $f is not in the list of docs/site.sh" >&2; exit 1; }
  cp "build/docs/$n.pdf" "$S/$n.pdf"
  typst compile --features html --format html --input web=1 "$f" "$T/$n.html" 2> "$T/$n.log" || { cat "$T/$n.log" >&2; exit 1; }
  # What the export leaves out it says in a warning. Spacing, the page and a rule are the
  # paper's; anything else would be text missing from the page.
  if grep '^warning: .* was ignored during HTML export' "$T/$n.log" | grep -v -E '^warning: (v|h|line|page set rule) was ignored' >&2; then
    echo "site: $f: the HTML export drops the above; write it so that both forms keep it" >&2; exit 1
  fi
  perl -CSD -0777 -e '
    my ($name, @docs) = @ARGV; my $t = <STDIN>; my (%seen, @toc);
    # a document named in the text leads to its page
    my $docs = join "|", map { quotemeta } @docs;
    $t =~ s{<code>(docs/(?:specs/)?($docs)(?:\.typ)?)</code>}{$2 eq $name ? "<code>$1</code>" : "<a href=\"$2.html\"><code>$1</code></a>"}ge;
    $t =~ s{<code>(docs/Idris2-to-LambdaBase\.md)</code>}{<a href="https://github.com/Symbolian/Massimult/blob/master/$1"><code>$1</code></a>}g;
    $t =~ s{<(h[234])>(.*?)</\1>}{
      my ($h, $body) = ($1, $2); (my $plain = $body) =~ s/<[^>]+>//g;
      my $id = $plain =~ /^(\d+(?:\.\d+)*)[. ]/ ? "s$1" : lc($plain =~ s/[^A-Za-z0-9]+/-/gr =~ s/^-|-$//gr);
      $id .= "-" . $seen{$id} if $seen{$id}++;
      push @toc, [$h, $id, $body]; "<$h id=\"$id\">$body</$h>" }ge;
    my $toc = ""; my $open = 0;
    for my $e (@toc) {
      my ($h, $id, $body) = @$e; next if $h eq "h4";
      if ($h eq "h2") { $toc .= "</ul></li>" if $open == 2; $toc .= "</li>" if $open == 1; $toc .= "<li><a href=\"#$id\">$body</a>"; $open = 1 }
      else { $toc .= "<ul>" if $open == 1; $open = 2; $toc .= "<li><a href=\"#$id\">$body</a></li>" }
    }
    $toc .= "</ul></li>" if $open == 2; $toc .= "</li>" if $open == 1;
    my $top = "<p class=\"top\"><a href=\"index.html\">Massimult: the documents</a> &#183; <a href=\"$name.pdf\">this document as PDF</a></p>";
    $t =~ s{</head>}{<link rel="stylesheet" href="site.css"></head>} or die "no head\n";
    $t =~ s{<body>}{<body>$top<main>} or die "no body\n";
    $t =~ s{</body>}{</main></body>};
    $t =~ m{<h1>} or die "no title\n";
    # the contents after the title block, before the first section
    $t =~ s{(<h2 )}{<details class="toc" open><summary>Contents</summary><ul>$toc</ul></details>$1} or die "no section\n";
    print $t;' "$n" $(cut -f1 "$T/list") < "$T/$n.html" > "$S/$n.html" || { echo "site: $f: the page could not be finished" >&2; exit 1; }
done

# The examples: the programs under LambdaM/Alg and LambdaM/Suite, by their first two lines
# (tests/examples says what the lines are and checks them).
find LambdaM/Alg LambdaM/Suite -name '*.lm' | LC_ALL=C sort > "$T/examples"
perl -CSD -e '
  my $src = "https://github.com/Symbolian/Massimult/blob/master/"; my (%rows, @dirs);
  sub esc { my $s = shift; $s =~ s/&/&amp;/g; $s =~ s/</&lt;/g; $s =~ s/>/&gt;/g; $s }
  while (my $f = <STDIN>) {
    chomp $f; open my $in, "<:utf8", $f or die "$f\n"; my $a = <$in>; my $b = <$in>; chomp($a, $b);
    $a =~ s/^-- Example: // or die "site: $f has no line -- Example:\n";
    $b =~ s/^-- (Engine|Module): // or die "site: $f has no line -- Engine: or -- Module:\n";
    my $runs = $1 eq "Module" ? "a module (" . esc($b) . ")" : $b eq "Lambda" ? "runs on engine Lambda" : $b eq "Lambda, long" ? "runs on engine Lambda, for long" : "needs an endpoint: engine " . esc($b);
    (my $dir = $f) =~ s{/[^/]*$}{}; (my $name = $f) =~ s{.*/}{};
    push @dirs, $dir unless $rows{$dir}; $a = ucfirst esc($a);
    $rows{$dir} .= "<tr><td><a href=\"$src$f\"><code>$name</code></a></td><td>$a</td><td>$runs</td></tr>\n";
  }
  print "<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\"><title>Massimult: examples</title><link rel=\"stylesheet\" href=\"site.css\"></head><body><p class=\"top\"><a href=\"index.html\">Massimult: the documents</a></p><main>\n<h1>Examples</h1>\n";
  print "<p>LambdaM programs of <a href=\"https://github.com/Symbolian/Massimult\">the repository</a>. One runs with the client: <code>LambdaMachine -l . -t LambdaM/Suite/Sieve1000.lm</code> evaluates <code>main</code> and prints its value. Engine Lambda is the reference evaluator inside the client; a program that needs an endpoint runs on engine Matrima (the client manual, sections 4 and 5).</p>\n";
  for my $d (@dirs) { print "<h2 id=\"" . ($d =~ s{/}{-}gr) . "\"><code>$d/</code></h2>\n<table class=\"examples\">\n$rows{$d}</table>\n" }
  print "</main></body></html>\n";' < "$T/examples" > "$S/examples.html" || exit 1

# The index
{
  cat << 'EOF'
<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>Massimult: the documents</title><link rel="stylesheet" href="site.css"></head><body><main>
<h1>Massimult: the documents</h1>
<p>Massimult compiles LambdaM, a typed functional language, to LambdaBase. These are its manuals and specifications, built from the sources under <code>docs/</code> of <a href="https://github.com/Symbolian/Massimult">the repository</a>.</p>
<table class="index">
EOF
  while IFS='	' read -r n what; do
    [ -f "$S/$n.html" ] || { echo "site: the list names $n, which is no document" >&2; exit 1; }
    title=$(sed -n 's/.*<title>\([^<]*\)<\/title>.*/\1/p' "$S/$n.html" | head -1)
    printf '<tr><td><a href="%s.html">%s</a></td><td>%s</td><td><a href="%s.pdf">PDF</a></td></tr>\n' "$n" "$title" "$what" "$n"
  done < "$T/list"
  cat << 'EOF'
<tr><td><a href="https://github.com/Symbolian/Massimult/blob/master/docs/Idris2-to-LambdaBase.md">From Idris 2 to LambdaBase</a></td><td>the backend for Idris 2 that writes LambdaBase</td><td></td></tr>
<tr><td><a href="examples.html">Examples</a></td><td>LambdaM programs to read and to run: sieves, sorts, shortest paths</td><td></td></tr>
</table>
</main></body></html>
EOF
} > "$S/index.html"

# Every link inside the page leads somewhere.
perl -e '
  my $bad = 0;
  for my $f (glob("$ARGV[0]/*.html")) {
    open my $in, "<", $f or die; local $/; my $t = <$in>; my %id = map { $_ => 1 } $t =~ /\bid="([^"]+)"/g;
    for my $l ($t =~ /href="([^"]+)"/g) {
      next if $l =~ m{^https?://};
      if ($l =~ /^#(.*)/) { $id{$1} or do { print STDERR "site: $f: no target for $l\n"; $bad++ } }
      else { -f "$ARGV[0]/$l" or do { print STDERR "site: $f: no file for $l\n"; $bad++ } }
    }
  }
  exit($bad ? 1 : 0)' "$S"
echo "site: $(ls "$S"/*.html | wc -l) pages and $(ls "$S"/*.pdf | wc -l) PDFs in $S"
