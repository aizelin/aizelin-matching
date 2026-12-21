# Cadrage : moteur d'appariement prouvé (projet 7)

**Français** · [English](cadrage.en.md)

## Sémantique
Carnet à limites : deux listes d'ordres au repos, achats (`bids`, prix décroissants) et ventes (`asks`, prix croissants) ; à prix égal, l'ordre de la liste est l'ordre d'arrivée (priorité prix-temps). Un ordre au repos : identifiant, prix, quantité > 0 (entiers naturels, pas de flottants).

Événements :
- `Limit s i p q` : apparie contre le côté opposé tant que son prix croise la limite `p`, dans l'ordre du carnet ; le reliquat se pose, derrière tous les ordres de même prix. Refusé (sans effet, quantité « abandonnée ») si `q = 0` ou si l'identifiant `i` est déjà au carnet.
- `Market s i q` : apparie contre le côté opposé sans limite de prix ; le reliquat est abandonné (jamais posé).
- `Cancel i` : retire l'ordre `i` du carnet ; sans effet s'il est absent.

Chaque échange se fait au prix du teneur (l'ordre au repos), pour `min(restant, quantité du teneur)` ; une exécution partielle laisse le teneur en tête de sa file avec sa quantité réduite. Un pas renvoie le nouveau carnet, la liste ordonnée des échanges, la quantité posée et la quantité abandonnée.

## Propriétés (jalon 1 : toutes prouvées, `spec/Matching.v`)
- **Invariant** `Inv`, conservé par tout pas et toute suite d'événements depuis le carnet vide : listes triées, quantités > 0, identifiants distincts (et disjoints entre côtés), **pas de croisement** (tout prix d'achat < tout prix de vente).
- **Conservation** : pour limit/market, échangé + posé + abandonné = quantité entrante, et total du carnet après + échangé = avant + posé ; pour cancel, total après + retiré = avant ; l'ordre annulé n'est plus au carnet.
- **Priorité** : les teneurs des échanges forment un préfixe de la file du côté opposé (`step_fifo`) ; prix des échanges monotones et dans la limite du preneur (`step_price_priority`) ; le reliquat posé passe après tous les ordres de prix égal ou meilleur et avant tous les autres (`rest_time_priority_*`).
- **Déterminisme** : `step` est une fonction totale de Rocq ; une égalité de prix n'est tranchée que par l'ordre de la liste.
- Aucun axiome (`Print Assumptions` : « Closed under the global context »).

## Voie d'implantation
Comme `aizelin-secure-boot` : programme bedrock2 qui raffine `step`, correction prouvée contre `spec/`, compilé par le compilateur prouvé vers RV32IM, exécuté sur le processeur Aizelin. Le carnet sera un tableau en mémoire de capacité fixe (pas d'allocation dynamique), trié par insertion. La capacité bornée (carnet plein) devra figurer dans la spécification de l'implantation (ordre refusé). Non fait : jalons suivants.

## État de l'art
Garg et Sarswat, *The Design and Regulation of Exchanges: A Formal Approach* (arXiv 2210.05447, FSTTCS 2022) : spécification Coq (~6 000 lignes) d'enchères doubles continues ; priorité prix-temps, spread positif et conservation déterminent de façon unique le comportement ; algorithme prouvé, extrait en OCaml comme vérificateur de journaux d'échanges. Pas d'ordres iceberg, pas d'implantation sur processeur vérifié. Ici : même famille de propriétés, sur un modèle exécutable minimal, avec l'implantation bedrock2/RV32IM de bout en bout en vue.

## Jalons
0 cadrage (ce document) · 1 spécification et invariants en Rocq (fait) · 2 programme bedrock2 et preuve de raffinement · 3 RV32IM et exécution sur Aizelin.
