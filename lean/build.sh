#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake. Then print
# the axioms of the two theorems compared by Comparator and replay every module in Lean's kernel
# (leanchecker). The defaults are paths on the machine where the proof was checked; override them:
#   LEAN   the lean 4.37.1 binary (leanchecker is taken from the same directory)
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...), for
#          example the .lake/packages directory of a built project that requires Mathlib v4.37.1
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
# Compiled files go to lean/build/, which git ignores. The script stops at the first failure and
# ends with the line PASS when every step succeeded.
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/.cache/oqm-lean/toolchains/lean-4.37.1-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/v4.37.1/.lake/packages}
EXTRA=${EXTRA:-}
BIN=$(dirname "$LEAN")
if [ ! -x "$LEAN" ] || [ ! -x "$BIN/leanchecker" ]; then
  echo "error: set LEAN to a Lean 4.37.1 binary with leanchecker next to it" >&2; exit 2
fi
if [ ! -d "$PKG/mathlib/.lake/build/lib/lean" ]; then
  echo "error: set PKG to the built lake packages of Mathlib v4.37.1" >&2; exit 2
fi
export LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')
"$LEAN" --version

# 1. Compile every module, in dependency order, with warnings as errors. Challenge.lean states the
# two theorems with `sorry` on purpose, so it is compiled without that flag, and its output may
# contain only the two warnings "declaration uses `sorry`".
MODS="O12.Defs O12.Modes O12.Witness O12.Spectrum O12.Overlap O12.Main Challenge Solution"
for M in $MODS; do
  F=${M//.//}
  WAE=true; [ "$M" = Challenge ] && WAE=false
  mkdir -p "build/$(dirname "$F")"
  nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=$WAE \
    -o "build/$F.olean" -i "build/$F.ilean" "$F.lean" 2>&1 | tee "build/$F.out"
  if [ "$M" = Challenge ] && grep -v -e 'warning: declaration uses `sorry`' \
      -e '^[[:space:]]*$' "build/$F.out" >/dev/null; then
    echo "error: Challenge.lean printed more than its deliberate sorry warnings" >&2; exit 1
  fi
  echo "$M: ok"
done

# 2. Print the axioms of the compared theorems, reached through Solution, and check that they are
# among propext, Classical.choice and Quot.sound. The check file is written outside the repository.
THMS="O12.counterexample O12.tripletConjecture_false"
TMP=$(mktemp -d "${TMPDIR:-/tmp}/o12-axioms.XXXXXX")
trap 'rm -rf "$TMP"' EXIT
{ echo "import Solution"; for T in $THMS; do echo "#print axioms $T"; done; } > "$TMP/Axioms.lean"
nice -n 19 "$LEAN" -j1 "$TMP/Axioms.lean" 2>&1 | tee "$TMP/axioms.out"
N=$(grep -cE 'depends on axioms|does not depend on any axioms' "$TMP/axioms.out" || true)
if [ "$N" != "$(echo $THMS | wc -w)" ]; then
  echo "error: the axiom report is incomplete" >&2; exit 1
fi
if tr '\n' ' ' < "$TMP/axioms.out" | grep -o '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' | tr -d ' ' |
    grep -vxE 'propext|Classical\.choice|Quot\.sound'; then
  echo "error: a non-standard axiom is listed above" >&2; exit 1
fi
echo "axioms: ok"

# 3. Replay each module in Lean's kernel, one module per run. leanchecker looks for a program named
# lean on the PATH.
for M in $MODS; do
  PATH=$BIN:$PATH nice -n 19 "$BIN/leanchecker" "$M"
  echo "$M: replayed"
done
echo "leanchecker: ok"
echo PASS
