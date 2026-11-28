#!/bin/bash
# Exécute sur le RTL d'Aizelin (Verilator, système complet) le binaire de l'appariement produit par le compilateur prouvé de bedrock2.
# Usage : bash tools/match-rtl/run.sh   (build-host ou WSL ; riscv64-unknown-elf-gcc, verilator, python3)
# Variables : RV = dépôt principal construit (défaut ~/risc-v : system.v, scripts), GEN = Verilog régénéré avec IADDR=12
#   (GEN_OUT=… IADDR=12 scripts/regen-verilog.sh ; défaut ~/gen12/generated-iaddr12), CODE = sortie Rocq de proofs/MatchSize.v
#   (match-code.out, match-finfo.out ; défaut ~/am-impl), NEV = nombre d'événements (défaut 4000), CYCLES.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
RV=${RV:-$HOME/risc-v}; GEN=${GEN:-$HOME/gen12/generated-iaddr12}; CODE=${CODE:-$HOME/am-impl}; NEV=${NEV:-4000}; CYCLES=${CYCLES:-60000000}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
w=${W:-$HOME/match-rtl-build}; mkdir -p "$w/obj"; cd "$w"
fn=book_step; hs=harness.c; rb=0
if [ "${RUN:-0}" = 1 ]; then fn=book_run; hs=harness_run.c; rb=10; fi  # RUN=1 : un appel book_run par lot de 10 événements
bs=$(tr -d '\n' < "$CODE/match-finfo.out" | grep -o "(\"$fn\", [0-9]*)" | grep -o '[0-9]*)$' | tr -d ')')
P=riscv64-unknown-elf
cp "$root"/tools/match-rtl/{crt0.S,link.ld,harness.c,harness_run.c} .
$P-gcc -march=rv32im_zicsr -mabi=ilp32 -O1 -ffreestanding -nostdlib -static -mno-relax -DNEV=$NEV -DCODE_BASE=0x2000 -DBOOK_STEP=$bs -DBOOK_RUN=$bs \
  -Wl,-T,link.ld crt0.S $hs -o h.elf
$P-objcopy -O binary h.elf h.bin
python3 "$root/tools/match-rtl/mkimg.py" h.bin "$CODE/match-code.out" .
lo=$(( 0x$($P-nm h.elf | awk '$3=="hist"{print $1}') / 4 )); hi=$(( lo + NEV / 100 + 1 ))
if [ ! -x obj/sim ] || [ "${REBUILD:-0}" = 1 ]; then
  cp "$RV/verif/arch-test/tb.v" tb.v
  python3 "$RV/scripts/fix-system-ram.py" "$RV/deps/bedrock2/processor/integration/system.v" system.v > /dev/null
  verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE \
    --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-4}" --top-module tb -Mdir obj -o sim tb.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
    "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 || { tail -20 build.log; exit 1; }
fi
start=$(date +%s)
./obj/sim +lo=$lo +hi=$hi +cycles=$CYCLES | grep '^S ' | cut -c3- > got.txt
echo "simulation : $(( $(date +%s) - start )) s, $CYCLES cycles"
python3 "$root/tools/match-test/ref.py" $NEV | python3 "$root/tools/match-rtl/refhash.py" $rb > want.txt
if cmp -s got.txt want.txt; then echo "RTL : $NEV événements, condensés identiques à la spécification ($(wc -l < got.txt) points de contrôle)"
else echo "ECART"; diff got.txt want.txt | head; exit 1; fi
