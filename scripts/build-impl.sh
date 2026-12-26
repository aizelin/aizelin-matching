#!/bin/bash
# Jalon 2 : code bedrock2 (src/) et preuves (proofs/)  ; WSL, switch opam riscv-verified.
# Variables : F fiat-crypto déjà construit (défaut ~/sb4/fiat : fournit bedrock2, compiler, riscv, coqutil construits),
#             ONLY="Module ..." pour ne compiler qu'une partie, WORK dossier de travail (défaut ~/am-impl).
# Échoue si un module ne compile pas, si une source contient un Admitted, un admit ou un axiome, si un fichier .v n'est compilé
# par aucun script, ou si Print Assumptions donne un axiome non prévu (permis : extensionnalité, dans *E2E et *Witness).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
F=${F:-$HOME/sb4/fiat}; WORK=${WORK:-$HOME/am-impl}
export PATH="$HOME/.opam/riscv-verified/bin:$PATH" TERM=dumb
mkdir -p "$WORK" && rsync -a --delete --exclude '*.vo*' --exclude '*.glob' "$root/spec" "$root/src" "$root/proofs" "$WORK/" && cd "$WORK" || { echo "ECHEC copie des sources vers $WORK"; exit 1; }
# compilation complète : aucun .vo d'une compilation précédente (avec ONLY, les .vo déjà construits sont réutilisés)
[ -n "${ONLY:-}" ] || find spec src proofs -name '*.vo*' -delete
log="$WORK/build-impl.log"; logx="$WORK/build-impl-ext.log"; : > "$log"; : > "$logx"   # logx : modules *E2E et *Witness
B=$F/rupicola/bedrock2
FF="-Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/deps/coqutil/src/coqutil coqutil -Q spec AizelinMatching -Q src AizelinMatching -Q proofs AizelinMatching"
ALL="spec/Matching spec/Capacity spec/Priority spec/MatchingImpl spec/InsertImpl spec/CancelImpl src/MatchCode src/GlueCode src/RunCode proofs/Tactics proofs/MemOrd proofs/LoopInv proofs/Loop proofs/MatchStep proofs/MatchRun proofs/InsertLoop proofs/InsertStep proofs/CancelLoop proofs/CancelStep proofs/HasId proofs/GlueSpec proofs/RunPure proofs/Glue proofs/Run proofs/MatchLinked proofs/MatchAssumptions proofs/MatchSize proofs/MatchC proofs/Machine proofs/Binary proofs/BinaryWitness proofs/MatchE2E proofs/MatchWitness"
check="$root/scripts/check-rocq.py"; mkdir -p log
for f in spec/*.v src/*.v proofs/*.v; do
  case " $ALL " in *" ${f%.v} "*) ;; *) grep -qF " $f" "$root/scripts/build.sh" || { echo "ECHEC $f : compilé par aucun script"; exit 1; } ;; esac
done
python3 "$check" sources spec/*.v src/*.v proofs/*.v || { echo "ECHEC sources"; exit 1; }
for m in ${ONLY:-$ALL}; do
  echo "== $m"; rm -f "$m.vo"; l="log/${m##*/}"
  timeout 3000 python3 "$root/scripts/rocq-guard.py" ${GUARD_KB:-8000000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$m.v" > "$l.out" 2> "$l.err"
  rc=$?
  cat "$l.out" "$l.err" | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory"
  [ $rc = 0 ] && [ -f "$m.vo" ] || { rm -f "$m.vo"; echo "ECHEC $m (code $rc)"; exit 1; }
  case $m in *E2E|*Witness) ax="FunctionalExtensionality.functional_extensionality_dep PropExtensionality.propositional_extensionality" ;; *) ax= ;; esac
  python3 "$check" sortie "$m.v" "$l.out" $ax || { rm -f "$m.vo"; echo "ECHEC $m"; exit 1; }
  if [ -n "$ax" ]; then cat "$l.out" >> "$logx"; else cat "$l.out" >> "$log"; fi
done
python3 "$root/scripts/check-axioms.py" --log "$log" spec src proofs || { echo FAIL; exit 1; }
python3 "$root/scripts/check-axioms.py" --permis functional_extensionality_dep --permis propositional_extensionality --log "$logx" spec src proofs || { echo FAIL; exit 1; }
echo PASS
