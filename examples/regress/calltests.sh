#!/bin/bash
# Compiles every .v file under examples/regress (or under the directories given) against the
# SMTCoq of this checkout, regardless of where it's invoked from. Each file is compiled with its
# own directory as the working directory, since the smt2/proof file paths inside each .v file are
# relative to the file's own location.
#
# Usage: ./calltests.sh [timeout_seconds] [jobs] [dir...]
#   timeout_seconds: per-file timeout, default 120
#   jobs: number of files compiled at the same time, default 4
#
# Requires `make` to have been run at the root of the repository. The library is taken from the
# build tree (_build/install), never from an SMTCoq installed in the opam switch: `-boot` drops
# the default load path, and only the libraries SMTCoq depends on are added back.

set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

if [ "${1:-}" = "--one" ]; then
  # Internal: compile one file, print its verdict, leave its output in $OUT_DIR
  vfile="$2"
  out="$OUT_DIR/$(echo "$vfile" | tr '/' '_').out"
  # shellcheck disable=SC2086
  (cd "$(dirname "$vfile")" && timeout "$TIMEOUT" rocq c $ROCQ_FLAGS "$(basename "$vfile")") > "$out" 2>&1
  status=$?
  if [ "$status" -eq 124 ]; then verdict=TIMEOUT
  elif grep -q "= false" "$out"; then verdict=FALSE
  elif [ "$status" -ne 0 ]; then verdict=ERROR
  elif grep -q "= true" "$out"; then verdict=TRUE
  else verdict=OK
  fi
  printf '%-8s %s\n' "$verdict" "$vfile"
  exit 0
fi

export TIMEOUT="${1:-120}"
JOBS="${2:-4}"
shift $(( $# > 2 ? 2 : $# ))
if [ "$#" -gt 0 ]; then DIRS=(); for d in "$@"; do DIRS+=("$(cd "$d" && pwd)"); done
else DIRS=("$SCRIPT_DIR"); fi

LIB="$ROOT/_build/install/default/lib"
if [ ! -f "$LIB/coq/user-contrib/SMTCoq/SMTCoq.vo" ]; then
  echo "SMTCoq is not built: run 'make' in $ROOT first." >&2
  exit 2
fi
ROCQLIB="$(rocq c -where)"
ROCQ_FLAGS="-boot -R $ROCQLIB/theories Corelib"
for l in Stdlib Ltac2 Trakt elpi elpi_elpi; do
  [ -d "$ROCQLIB/user-contrib/$l" ] && ROCQ_FLAGS+=" -Q $ROCQLIB/user-contrib/$l $l"
done
export ROCQ_FLAGS="$ROCQ_FLAGS -Q $LIB/coq/user-contrib/SMTCoq SMTCoq"
export OCAMLPATH="$LIB${OCAMLPATH:+:$OCAMLPATH}"

LOG_FILE="$SCRIPT_DIR/calltests.log"
OUT_DIR="$(mktemp -d)"; export OUT_DIR
trap 'rm -rf "$OUT_DIR"' EXIT

find "${DIRS[@]}" -name "*.v" -print0 | sort -z \
  | xargs -0 -P "$JOBS" -I{} bash "$SCRIPT_DIR/calltests.sh" --one {} \
  | sed -u "s#$ROOT/##" | tee "$OUT_DIR/verdicts"
sort -k2 "$OUT_DIR/verdicts" -o "$OUT_DIR/verdicts"

while read -r _ rel; do
  echo "==== $rel ===="
  cat "$OUT_DIR/$(echo "$ROOT/$rel" | tr '/' '_').out"
  echo
done < "$OUT_DIR/verdicts" > "$LOG_FILE"

count() { grep -c "^$1 " "$OUT_DIR/verdicts"; }
n_true=$(( $(count TRUE) + $(count OK) ))
total=$(wc -l < "$OUT_DIR/verdicts")
echo
echo "===================================================="
echo "Total: $total   True/OK: $n_true   False: $(count FALSE)   Error: $(count ERROR)   Timeout: $(count TIMEOUT)"
echo "Full output logged to: $LOG_FILE"
if [ "$n_true" -ne "$total" ] || [ "$total" -eq 0 ]; then
  echo
  echo "Non-passing files:"
  grep -vE '^(TRUE|OK) ' "$OUT_DIR/verdicts" | sed 's/^/  /'
  exit 1
fi
