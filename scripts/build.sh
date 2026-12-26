#!/bin/bash
# Compile spec/ (Rocq 9.2, switch opam riscv-verified).  Sous WSL.
# Échoue sur un fichier qui ne compile pas, un Admitted, un admit ou un axiome.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
cd "$root"
python3 scripts/test-check.py
python3 scripts/check-rocq.py sources spec/*.v
rm -f spec/*.vo spec/*.vos spec/*.vok   # pas de .vo d'une compilation précédente
out=$(mktemp); log=$(mktemp); trap 'rm -f "$out" "$log"' EXIT
for f in spec/Matching.v spec/Capacity.v spec/Priority.v spec/BookProps.v spec/TestMatching.v spec/MatchingImpl.v; do
  python3 scripts/rocq-guard.py "${GUARD_KB:-6000000}" rocq compile -Q spec AizelinMatching "$f" > "$out" || { cat "$out"; echo "ECHEC $f"; exit 1; }
  cat "$out"; cat "$out" >> "$log"
  python3 scripts/check-rocq.py sortie "$f" "$out" || { echo "ECHEC $f"; exit 1; }
done
python3 scripts/check-axioms.py --log "$log" spec
