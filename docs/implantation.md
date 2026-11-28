# Implantation bedrock2 (jalon 2) : état

[English](implantation.en.md)

## Fait (sans axiome)
- **Représentation** : un côté du carnet est un tableau d'ordres de 3 mots 32 bits (id, prix, quantité), le meilleur ordre en dernier ; consommer la tête de la spécification retire le dernier. Les échanges sont écrits dans un tableau de 4 mots (preneur, teneur, prix, quantité). L'état de l'appariement tient en 4 mots (quantité restante, nombre d'échanges, drapeau d'arrêt, nombre d'ordres retirés).
- **Modèle d'état** (`spec/MatchingImpl.v`) : `mstep` consomme au plus un ordre ; `iter_match` : n pas, n ≥ longueur de la file, donnent exactement `match_` (restes, échanges, quantité).
- **Code** (`src/MatchCode.v`) : appariement `ms_stop`, `ms_full`, `ms_part`, `match_step`, `match_run` ; insertion `ins_stop`, `ins_move`, `ins_step`, `ins_put`, `ins_run` ; annulation `cx_copy`, `cx_step`, `cx_run`.
- **Preuves** (`proofs/`, sémantique à fuites de bedrock2, logique de séparation) : `match_step` raffine `mstep` (`MatchStep.v`) ; `match_run` raffine `match_` : la mémoire finale contient le côté restant et les échanges de la spécification (`MatchRun.v`) ; invariants de boucle (`LoopInv.v`).
- **Insertion** (`spec/InsertImpl.v`, `proofs/InsertStep.v`) : `ins_run` raffine `insert` (`iiter_insert`) ; **annulation** (`spec/CancelImpl.v`, `proofs/CancelStep.v`) : `cx_run` raffine `rev (rm i l)` et `rmq` sous identifiants distincts (`cancel_model`). **Contrôle d'identifiant** : `has_run` met dans `st` `existsb (Nat.eqb i) (ids l)` (`proofs/HasId.v`).
- **Hypothèses des théorèmes** : champs d'ordre, quantité du preneur, prix et nombre d'ordres < 2^32 ; capacité du tableau d'échanges > nombre d'ordres du côté consommé.
- **Taille** (compilateur prouvé de bedrock2, RV32IM ; `proofs/MatchSize.v`) : 629 instructions = 2 516 octets pour les treize fonctions (appariement, insertion, annulation), pile requise 45 mots.
- `Print Assumptions` (`proofs/MatchAssumptions.v`) : « Closed under the global context » pour `iter_match`, `ms_stop_ok`, `ms_full_ok`, `ms_part_ok`, `match_step_ok`, `match_run_ok`, `iiter_insert`, `ins_step_ok`, `ins_put_ok`, `ins_run_ok`, `cancel_model`, `cx_copy_ok`, `cx_step_ok`, `cx_run_ok`.

## Reste
- Fonction de pas (`step` : limit, market, cancel) sur la structure du carnet et théorème de raffinement de `step`.
- Refus sur capacité pleine.
- Exécution sur le processeur Aizelin (jalon 3).
