# aizelin-matching

**Français** · projet 7 d'Aizelin : moteur d'appariement d'ordres (carnet à limites, priorité prix-temps) prouvé. Cadrage : [docs/cadrage.md](docs/cadrage.md) ([EN](docs/cadrage.en.md)). Licence PolyForm Noncommercial 1.0.0.

## État
- `spec/Matching.v` : spécification fonctionnelle (`step`, `run`) et preuves, sans axiome : invariant du carnet (tri, quantités, identifiants, pas de croisement), conservation des quantités, priorité prix-temps, annulation.
- `spec/TestMatching.v` : scénario calculé.
- Compilation : `bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`) ; `bash scripts/sync.sh` copie vers build-host et compile.
- Jalon 2 (partiel) : code bedrock2 de la boucle d'appariement (`src/MatchCode.v`) prouvé raffiner `match_` (`proofs/`), sans axiome, 1 128 octets RV32IM : [docs/implantation.md](docs/implantation.md). Compilation : `bash scripts/build-impl.sh` (build-host).
- Reste : insertion, annulation et pas complet en bedrock2 ; exécution sur Aizelin (jalon 3).

**English** · Aizelin project 7: proved order-matching engine (limit order book, price-time priority). Status: functional specification and proofs of the book invariants (no crossing, conservation, priority) in Rocq, axiom-free; bedrock2 matching loop proved to refine the specification (axiom-free, 1,128 bytes of RV32IM); insertion, cancellation and execution on Aizelin remain.
