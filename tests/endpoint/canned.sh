#!/bin/sh
# An endpoint of a few lines, for the answers the reference endpoint never gives:
#   canned.sh run --job DIR --result DIR
# CANNED says which: needs (the program once more with Data.Bool whole, then the
# reference endpoint runs it), killed, or error (an error by name with the program's text).
job=$3; result=$5
case "$CANNED" in
  needs)
    if grep -q '"roots": \[\]' "$job/options.json"; then
      printf '{\n  "status": "needs-modules",\n  "needs": ["Data.Bool"],\n  "limits": {}\n}\n' > "$result/result.json"
    else
      grep '"roots"' "$job/options.json"
      exec "$REFERENCE" run --job "$job" --result "$result"
    fi;;
  killed) printf '{\n  "status": "killed",\n  "killed": "time",\n  "limits": {"wall-seconds": 1}\n}\n' > "$result/result.json";;
  error) printf '{\n  "status": "error",\n  "error": {"name": "UserError", "text": "no such row"},\n  "limits": {}\n}\n' > "$result/result.json";;
  *) exit 3;;
esac
