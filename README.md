# aizelin-matching

**Français** · projet 7 d'Aizelin : moteur d'appariement d'ordres (carnet à limites, priorité prix-temps) prouvé. Cadrage : [docs/cadrage.md](docs/cadrage.md) ([EN](docs/cadrage.en.md)). Licence PolyForm Noncommercial 1.0.0.

## État
- `spec/Matching.v` : spécification fonctionnelle (`step`, `run`) et preuves, sans axiome : invariant du carnet (tri, quantités, identifiants, pas de croisement), conservation des quantités, priorité prix-temps, annulation.
- `spec/TestMatching.v` : scénario calculé.
- Compilation : `bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`) ; `bash scripts/sync.sh` copie vers build-host et compile.
- Reste : bedrock2 (jalon 2), RV32IM sur Aizelin (jalon 3).

**English** · Aizelin project 7: proved order-matching engine (limit order book, price-time priority). Status: functional specification and proofs of the book invariants (no crossing, conservation, priority) in Rocq, axiom-free; bedrock2 implementation and RV32IM execution not started.
