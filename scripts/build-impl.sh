#!/bin/bash
# Jalon 2 : code bedrock2 (src/) et preuves (proofs/)  ; WSL, switch opam riscv-verified.
# Variables : F fiat-crypto déjà construit (défaut ~/sb4/fiat : fournit bedrock2, compiler, riscv, coqutil construits),
#             ONLY="Module ..." pour ne compiler qu'une partie, WORK dossier de travail (défaut ~/am-impl).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
F=${F:-$HOME/sb4/fiat}; WORK=${WORK:-$HOME/am-impl}
export PATH="$HOME/.opam/riscv-verified/bin:$PATH" TERM=dumb
mkdir -p "$WORK"; rsync -a --delete --exclude '*.vo*' --exclude '*.glob' "$root/spec" "$root/src" "$root/proofs" "$WORK/"; cd "$WORK"
B=$F/rupicola/bedrock2
FF="-Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/deps/coqutil/src/coqutil coqutil -Q spec AizelinMatching -Q src AizelinMatching -Q proofs AizelinMatching"
ALL="spec/Matching spec/Capacity spec/Priority spec/MatchingImpl spec/InsertImpl spec/CancelImpl src/MatchCode src/GlueCode src/RunCode proofs/Tactics proofs/MemOrd proofs/LoopInv proofs/Loop proofs/MatchStep proofs/MatchRun proofs/InsertLoop proofs/InsertStep proofs/CancelLoop proofs/CancelStep proofs/HasId proofs/GlueSpec proofs/RunPure proofs/Glue proofs/Run proofs/MatchLinked proofs/MatchAssumptions proofs/MatchSize proofs/MatchC proofs/Machine proofs/Binary proofs/BinaryWitness proofs/MatchE2E proofs/MatchWitness"
for m in ${ONLY:-$ALL}; do
  echo "== $m"; rm -f "$m.vo"
  ( timeout 3000 python3 "$root/scripts/rocq-guard.py" ${GUARD_KB:-8000000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$m.v" ) 2>&1 | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory"
  [ -f "$m.vo" ] || { echo "ECHEC $m"; exit 1; }
done
echo "== Admitted :"; grep -n "Admitted\|admit\." proofs/*.v src/*.v || echo aucun
echo PASS
