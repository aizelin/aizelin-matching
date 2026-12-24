# Implantation bedrock2 (jalon 2) : état

**Français** · [English](implantation.en.md)

## Fait (sans axiome)
- **Représentation** : un côté du carnet est un tableau d'ordres de 3 mots 32 bits (id, prix, quantité), le meilleur ordre en dernier ; consommer la tête de la spécification retire le dernier. Les échanges sont écrits dans un tableau de 4 mots (preneur, teneur, prix, quantité). L'état de l'appariement tient en 4 mots (quantité restante, nombre d'échanges, drapeau d'arrêt, nombre d'ordres retirés).
- **Modèle d'état** (`spec/MatchingImpl.v`) : `mstep` consomme au plus un ordre ; `iter_match` : n pas, n ≥ longueur de la file, donnent exactement `match_` (restes, échanges, quantité).
- **Code** (`src/MatchCode.v`) : appariement `ms_stop`, `ms_full`, `ms_part`, `match_step`, `match_run` ; insertion `ins_stop`, `ins_move`, `ins_step`, `ins_put`, `ins_run` ; annulation `cx_copy`, `cx_step`, `cx_run`.
- **Preuves** (`proofs/`, sémantique à fuites de bedrock2, logique de séparation) : `match_step` raffine `mstep` (`MatchStep.v`) ; `match_run` raffine `match_` : la mémoire finale contient le côté restant et les échanges de la spécification (`MatchRun.v`) ; invariants de boucle (`LoopInv.v`).
- **Insertion** (`spec/InsertImpl.v`, `proofs/InsertStep.v`) : `ins_run` raffine `insert` (`iiter_insert`) ; **annulation** (`spec/CancelImpl.v`, `proofs/CancelStep.v`) : `cx_run` raffine `rev (rm i l)` et `rmq` sous identifiants distincts (`cancel_model`). **Contrôle d'identifiant** : `has_run` met dans `st` `existsb (Nat.eqb i) (ids l)` (`proofs/HasId.v`).
- **Hypothèses des théorèmes** : champs d'ordre, quantité du preneur, prix et nombre d'ordres < 2^32 ; capacité du tableau d'échanges > nombre d'ordres de chaque côté.
- **Taille** (compilateur prouvé de bedrock2, RV32IM ; `proofs/MatchSize.v`) : 1 493 instructions = 5 972 octets pour les vingt-quatre fonctions, pile requise 165 mots. `limit` et `book_step` reçoivent des pointeurs vers des structures en mémoire (limite de 8 arguments du compilateur).
- `Print Assumptions` (`proofs/MatchAssumptions.v`) : « Closed under the global context » pour `iter_match`, `ms_stop_ok`, `ms_full_ok`, `ms_part_ok`, `match_step_ok`, `match_run_ok`, `iiter_insert`, `ins_step_ok`, `ins_put_ok`, `ins_run_ok`, `cancel_model`, `cx_copy_ok`, `cx_step_ok`, `cx_run_ok`.

- **Collage** (`src/GlueCode.v`, `proofs/Glue.v`, `proofs/GlueSpec.v`) : `lim_check`, `lim_match`, `lim_rest`, `limit`, `market`, `cancel_side`, `cancel`, `book_step`. **`book_step_ok`** : pour un événement `e` (limit, market, cancel) et un carnet `b` satisfaisant `Inv`, la mémoire finale contient les deux côtés de `rbook (step_cap C b e)`, les échanges `rtrades (step_cap C b e)` et le résultat `[nombre d'échanges ; posé ; abandonné ; statut]`, où `C` est la capacité ; un côté plein donne le statut 2, sans modifier le carnet ni produire d'échange. Aucune hypothèse de place. Aucun axiome. **Capacité** : `book_step_ok` donne aussi, pour chaque côté, `|O'| + |OS'| = capacité` après l'événement (propagée par `match_step`, `match_run`, `lim_match`, `limit`, `market`).
- **Suite d'événements** (`src/RunCode.v`, `proofs/RunPure.v`, `proofs/Run.v`) : `book_run` appelle `book_step` sur un tableau de `n` événements de 5 mots et fait avancer le pointeur de sortie du nombre d'échanges produits. **`book_run_ok`** : la mémoire finale contient les deux côtés de `fst (run_cap C b es)` et les échanges `snd (run_cap C b es)` mis bout à bout dans la zone de sortie. Hypothèses : `Inv`, zone de sortie > `n × capacité + capacité`. Aucun axiome.


## Test croisé en exécution
`bash tools/match-test/run.sh` (WSL : riscv64-unknown-elf-gcc, qemu-system-riscv32, python3) : le C engendré par le back-end `ToCString` de bedrock2 (`src/match.gen.c`, `proofs/MatchC.v`) est compilé en RV32IM et exécuté sous QEMU sur 4 000 événements pseudo-aléatoires (1 562 avec échanges, 1 526 reliquats posés, 73 refus « côté plein », 18 annulations effectives) ; les sorties sont identiques à celles de `tools/match-test/ref.py` (spécification en Python). 

## Exécution sur le RTL
`bash tools/match-rtl/run.sh` (WSL : verilator, riscv64-unknown-elf-gcc) : le binaire encodé par `proofs/MatchSize.v` (1 493 instructions, 5 972 octets, à 0x2000), lié derrière un harnais C (`tools/match-rtl/`), s'exécute sur le système complet (`system.v` + `mkTop`, IADDR=12) en simulation Verilator. 4 000 événements : condensés de contrôle (FNV-1a, 41 points) identiques à ceux de `tools/match-test/ref.py`. `RUN=1 bash tools/match-rtl/run.sh` : même binaire, un appel `book_run` par lot de 10 événements (`harness_run.c`, `refhash.py 10`) ; mêmes 41 condensés (117 s).

## Régénérer `src/match.gen.c`
Sortie de `proofs/MatchC.v` (`match_c_out.out`, dans le dossier de travail de `build-impl.sh`) : retirer le préfixe `     = "`, la fin `"` et `: string`, puis remplacer `""` par `"`.

## Limites
- **Capacité** : le carnet est un tableau de capacité fixe. Un ordre limit est refusé (statut 2) quand son côté de pose est plein, même s'il devait s'exécuter en entier : le test précède l'appariement. Ce refus est celui de `step_cap` (`spec/Capacity.v`), que raffinent `book_step_ok` et `book_run_ok` ; `run_cap` vaut la spécification non bornée `run` tant qu'aucun côté n'est plein (`run_cap_run`).
- **Bornes de 32 bits** : champs d'ordre, prix, quantités, nombre d'ordres et d'événements < 2^32 (hypothèses des théorèmes).
- **Événements** : un événement fait 5 mots ; après chaque événement, le pointeur de sortie avance de `res[0] × 16` octets.
- **Base de confiance** : les théorèmes portent sur la sémantique bedrock2. Le théorème de correction du compilateur prouvé n'est pas instancié sur ces fonctions : aucun théorème ne porte sur le binaire RV32IM ; l'exécution sur le RTL et sous QEMU est un test croisé (4 000 événements, 41 condensés), non une preuve de l'exécution matérielle du binaire.
- **Modèle** : entiers naturels, un seul instrument, pas d'ordres iceberg ni d'horodatage : l'ordre du carnet est l'ordre d'arrivée.
