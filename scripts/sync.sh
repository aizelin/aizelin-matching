#!/bin/bash
# Copie le dépôt vers build-host et compile.
set -e
cd "$(dirname "$0")/.." && scp -q -r spec scripts _CoqProject build-host:aizelin-matching/ && ssh build-host 'cd ~/aizelin-matching && bash scripts/build.sh 2>&1 | head -${LINES_MAX:-40}'
