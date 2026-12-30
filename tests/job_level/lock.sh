#!/bin/sh
# The lock of the job's level (docs/specs/endpoint-protocol-spec, section 9).
#   lock.sh            checks: the files of the job are as they were when its level was looked at
#   lock.sh --record   writes the lock anew, after the level was looked at
# The files below are what a client and an endpoint must agree on: the job's form, the hint
# lines, the LambdaBase text, the operations and the errors by name. The file `lock` holds
# the level and their checksum (cksum: it shall notice a change, not withstand an attack).
cd "$(dirname "$0")/../.."
files="src/Massimult/Job.idr src/Massimult/Hints.idr src/LambdaBase/SExp.idr src/LambdaBase/Prim.idr src/LambdaBase/EvalError.idr"
lock=tests/job_level/lock
spec=docs/specs/endpoint-protocol-spec.typ
level=$(sed -n 's/^protocolVersion = \([0-9][0-9]*\)$/\1/p' src/Massimult/Job.idr)
digest=$(cat $files | cksum | tr ' ' -)
if [ "$1" = --record ]; then
  printf 'level %s\nfiles %s\n' "$level" "$digest" > "$lock"
  echo "recorded: level $level"
  exit 0
fi
[ -n "$level" ] || { echo "src/Massimult/Job.idr names no protocolVersion"; exit 1; }
grep -q "^/ level $level:" "$spec" || { echo "$spec has no line of level $level in the list of the levels (section 9)"; exit 1; }
was=$(sed -n 's/^level //p' "$lock"); had=$(sed -n 's/^files //p' "$lock")
if [ "$level" = "$was" ] && [ "$digest" = "$had" ]; then
  echo "the job's level and its files are as recorded"
  exit 0
fi
cat <<END
The files of the job changed since its level was looked at (recorded: level $was, now: level $level):
  $files
A level says what a client and an endpoint take from each other. Look at the change:
  - Could an endpoint of level $was misread a job of now, or a client of level $was a result of now?
    Does a job of now ask for what an endpoint of level $was cannot do (a new operation, a new
    key, a new hint)? Then raise protocolVersion in src/Massimult/Job.idr and add the line of
    the new level to the list in $spec.
    A level that an endpoint of this library can no longer read right raises oldestProtocol.
  - Else the level stays.
Then record that it was looked at:  sh tests/job_level/lock.sh --record
END
exit 1
