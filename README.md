# aizelin-matching

**Français** · [English](README.en.md)

Projet 7 d'Aizelin : moteur d'appariement d'ordres (carnet à limites, priorité prix-temps) prouvé. Cadrage : [docs/cadrage.md](docs/cadrage.md). Licence [Apache-2.0](LICENSE).

## État
- `spec/Matching.v` : spécification fonctionnelle (`step`, `run`) et preuves, sans axiome : invariant du carnet (tri, quantités, identifiants, pas de croisement), conservation des quantités, priorité prix-temps, annulation. `spec/Priority.v` : conservation ordre par ordre, priorité stricte, prix du teneur, épuisement par un ordre au marché. `spec/Capacity.v` : spécification à capacité fixe (`step_cap`, `run_cap`). `spec/TestMatching.v` : scénarios calculés.
- `src/`, `proofs/` : code bedrock2 de l'appariement, de l'insertion, de l'annulation, du collage `book_step` et de la suite `book_run`, prouvé raffiner `match_`, `insert`, `rm`, `step_cap` et `run_cap`, côtés pleins compris (sans axiome) ; compilé en RV32IM (1 493 instructions, 5 972 octets) : [docs/implantation.md](docs/implantation.md).
- Exécution : test croisé sous QEMU RV32IM et sur le RTL d'Aizelin (Verilator, système complet), identique à la spécification sur 4 000 événements, en `book_step` et en `book_run` par lots de 10 (`tools/match-test`, `tools/match-rtl`).

## Compilation
- Spécification : `bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`).
- Implantation et preuves : `bash scripts/build-impl.sh` (fiat-crypto déjà construit, variable `F`).
- Documentation : `python3 scripts/check-docs.py`.

## Limites
Capacité fixe du carnet (un ordre limit est refusé quand son côté est plein), bornes 32 bits, théorème de correction du compilateur non instancié (le binaire n'est pas couvert par les théorèmes), exécution matérielle testée et non prouvée : détail dans [docs/implantation.md](docs/implantation.md#limites).

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
