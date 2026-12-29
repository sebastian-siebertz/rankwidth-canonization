#!/bin/sh
set -eu
cd "$(dirname "$0")"

# A source check complements the dependency audit, which also catches
# indirect use of extra axioms. Keep all proof modules in Rankwidth/.
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|implemented_by)([^[:alnum:]_]|$)' Rankwidth.lean Rankwidth/*.lean
then
  echo 'Unexpected proof shortcut or axiom in a project module' >&2
  exit 1
else
  status=$?
  [ "$status" -eq 1 ] || exit "$status"
fi

lake build Rankwidth
lake env lean -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Rankwidth
