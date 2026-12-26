<div align="center">

# aizelin-matching

**Français** · [English](README.md)

**Un moteur d'appariement d'ordres, prouvé en Rocq.**<br/>
Le prix d'abord, puis l'ancienneté ; les quantités se conservent ; le carnet ne se croise jamais.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[Comment ça marche](#comment-ça-marche) · [État](#état) · [Code machine](#code-machine-rv32im) · [Compilation](#compilation) · [Limites](#limites)

</div>

---

## Comment ça marche

<p align="center">
  <img alt="aizelin-matching : les ordres vont à une spécification prouvée respecter la priorité prix puis temps et conserver les quantités ; le code bedrock2 est prouvé la raffiner ; le binaire RV32IM est prouvé rendre les mêmes résultats sur le modèle de machine riscv-coq ; son exécution sur le RTL est testée, pas prouvée" src="docs/img/how-it-works.fr.svg" width="640">
</p>

## État
Cadrage, propriétés et état de l'art : [docs/cadrage.md](docs/cadrage.md).

- `spec/Matching.v` : spécification fonctionnelle (`step`, `run`) et preuves, sans axiome : invariant du carnet (tri, quantités, identifiants, pas de croisement), conservation des quantités, priorité prix-temps, annulation. `spec/Priority.v` : conservation ordre par ordre du côté consommé, priorité stricte, prix du teneur, épuisement par un ordre au marché, acceptation d'un ordre limit valide, annulation du seul ordre désigné, ordre limit refusé sans effet, file conservée (après un pas, ce qui reste du côté consommé est un suffixe de la file, dont seul le premier ordre peut être réduit : un teneur entamé reste en tête, à son prix). `spec/BookProps.v` : garanties sur toute une suite d'événements, depuis le carnet vide, pour `step` et `step_cap` : chaque échange au prix limite d'un ordre du teneur déposé avant l'événement qui le produit, prix accepté par cet événement ; comptes exacts de chaque identifiant (déposé = échangé + au carnet + rendu) ; aucun ordre exécuté au-delà de sa quantité et priorité prix-temps (un ordre au repos n'est servi qu'une fois entièrement exécutés les ordres prioritaires ni refusés ni annulés), ces deux dernières si chaque ordre a un identifiant neuf ; renommer les identifiants par une fonction injective ne change rien d'autre. Chaque propriété y est réfutée par un moteur fautif. Ces garanties portent sur la spécification seule : aucun théorème ne les transporte jusqu'au code bedrock2 (`book_linked`) ; portée : [docs/cadrage.md](docs/cadrage.md#garanties-sur-une-suite-dévénements). `spec/Capacity.v` : spécification à capacité fixe (`step_cap`, `run_cap`). `spec/TestMatching.v` : scénarios calculés et contre-épreuve (un teneur entamé renvoyé en queue de son prix ne conserve pas la file).
- `src/`, `proofs/` : code bedrock2 de l'appariement, de l'insertion, de l'annulation, du collage `book_step` et de la suite `book_run`, prouvé raffiner `match_`, `insert`, `rm`, `step_cap` et `run_cap`, côtés pleins compris, appels liés (`book_linked`, sans axiome) ; compilé en RV32IM (1 493 instructions, 5 972 octets) : [docs/implantation.md](docs/implantation.md).
- Exécution, comparée à une réécriture en Python de la spécification sur 4 000 événements : C engendré par bedrock2 et compilé par gcc sous QEMU RV32IM (`tools/match-test`) ; binaire du compilateur prouvé sur le RTL d'Aizelin (Verilator, système complet), en `book_step` et en `book_run` par lots de 10, par condensés (`tools/match-rtl`).

## Code machine (RV32IM)
`proofs/MatchE2E.v` compose le théorème de correction du compilateur prouvé de bedrock2 avec `book_linked`. Le binaire des vingt-quatre fonctions (5 972 octets, pile 165 mots), appelé à `book_step` ou `book_run` et exécuté par la sémantique riscv-coq (`Run.run1 RV32IM`), revient à l'appelant après un nombre fini de pas sans échec :
- `book_step_binary` : carnet, transactions et résultat en mémoire sont ceux de `step_cap capn b e` ;
- `book_run_binary` : carnet et transactions sont ceux de `run_cap capn b es` ; le contenu final de la zone de résultat n'est pas spécifié.

Hypothèses : binaire, pile, carnet, zones de travail et reste de la mémoire disjoints ; pile d'au moins 165 mots, de taille multiple de 4 ; code exécutable à une adresse multiple de 4, adresse de retour multiple de 4 ; registres selon l'ABI, `nextPc = pc + 4` ; les 31 registres définis ; trace de fuites présente dans l'état initial (`getTrace initial <> None`) ; préconditions de `book_step` / `book_run` (`step_args`, `run_args` : invariant du carnet, capacités, zone des transactions assez grande, bornes 32 bits). Elles sont satisfiables : `proofs/MatchWitness.v` construit un état initial (carnet vide, 2 places par côté, 3 événements), y applique les deux théorèmes et exécute le binaire par calcul, sans eux. Axiomes (`Print Assumptions`, hérités de bedrock2) : `propositional_extensionality`, `functional_extensionality_dep`.

## Compilation
- Spécification : `bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`).
- Implantation et preuves : `bash scripts/build-impl.sh` (fiat-crypto déjà construit, variable `F`).
- Documentation : `python3 scripts/check-docs.py`.

## Limites
Capacité fixe du carnet (un ordre limit est refusé quand son côté est plein), bornes 32 bits, théorèmes sur le binaire énoncés pour la machine riscv-coq (mémoire plate, sans privilèges ni interruptions) : ni le RTL, ni le chargement, ni le code appelant ne sont couverts, exécution matérielle testée et non prouvée : détail dans [docs/implantation.md](docs/implantation.md#limites).
Les preuves ont été recompilées depuis un clone neuf pour cette version et les essais en simulation RTL ont été rejoués ; l'essai sur émulateur l'a été sous qemu-user, avec une sortie par appel système, et non par `tools/match-test/run.sh` (QEMU système). Ces essais donnent aux annulations un mot de sens aléatoire, cas que couvrent les hypothèses de `book_step_ok`.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
