#!/bin/bash
# Copie le dépôt vers build-host et lance build-impl.sh (arguments : ONLY="..." etc. par l'environnement).
set -e
cd "$(dirname "$0")/.." && scp -q -r spec src proofs scripts _CoqProject build-host:aizelin-matching/ && ssh build-host "cd ~/aizelin-matching && ONLY='${ONLY:-}' bash scripts/build-impl.sh 2>&1 | head -${LINES_MAX:-60}"
