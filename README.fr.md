<div align="center">

# aizelin-matching

**Français** · [English](README.md)

**Un moteur d'appariement d'ordres, prouvé en Rocq.**<br/>
Le prix d'abord, puis l'ancienneté ; les quantités se conservent ; le carnet ne se croise jamais.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[Comment ça marche](#comment-ça-marche) · [État](#état) · [Compilation](#compilation) · [Limites](#limites)

</div>

---

## Comment ça marche

<p align="center">
  <img alt="aizelin-matching : les ordres vont à une spécification prouvée respecter la priorité prix puis temps et conserver les quantités ; le code bedrock2 est prouvé la raffiner ; le binaire n'est pas couvert par les théorèmes" src="docs/img/how-it-works.fr.svg" width="640">
</p>

## État
- `spec/Matching.v` : spécification fonctionnelle (`step`, `run`) et preuves, sans axiome : invariant du carnet (tri, quantités, identifiants, pas de croisement), conservation des quantités, priorité prix-temps, annulation. `spec/Priority.v` : conservation ordre par ordre du côté consommé, priorité stricte, prix du teneur, épuisement par un ordre au marché. `spec/Capacity.v` : spécification à capacité fixe (`step_cap`, `run_cap`). `spec/TestMatching.v` : scénarios calculés.
- `src/`, `proofs/` : code bedrock2 de l'appariement, de l'insertion, de l'annulation, du collage `book_step` et de la suite `book_run`, prouvé raffiner `match_`, `insert`, `rm`, `step_cap` et `run_cap`, côtés pleins compris (sans axiome) ; compilé en RV32IM (1 493 instructions, 5 972 octets) : [docs/implantation.md](docs/implantation.md).
- Exécution : test croisé sous QEMU RV32IM et sur le RTL d'Aizelin (Verilator, système complet), identique à une réécriture Python de la spécification sur 4 000 événements, en `book_step` et en `book_run` par lots de 10 (`tools/match-test`, `tools/match-rtl`).

## Compilation
- Spécification : `bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`).
- Implantation et preuves : `bash scripts/build-impl.sh` (fiat-crypto déjà construit, variable `F`).
- Documentation : `python3 scripts/check-docs.py`.

## Limites
Capacité fixe du carnet (un ordre limit est refusé quand son côté est plein), bornes 32 bits, théorème de correction du compilateur non instancié (le binaire n'est pas couvert par les théorèmes), exécution matérielle testée et non prouvée : détail dans [docs/implantation.md](docs/implantation.md#limites).
Les preuves ont été recompilées depuis un clone neuf pour cette version et les essais en simulation RTL ont été rejoués ; l'essai sur émulateur l'a été sous qemu-user, avec une sortie par appel système, et non par `tools/match-test/run.sh` (QEMU système). Ces essais donnent aux annulations un mot de sens aléatoire, cas que les hypothèses de `book_step_ok` excluent dans cette version.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
