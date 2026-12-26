# Cadrage : moteur d'appariement prouvé (projet 7)

**Français** · [English](cadrage.en.md)

## Sémantique
Carnet à limites : deux listes d'ordres au repos, achats (`bids`, prix décroissants) et ventes (`asks`, prix croissants) ; à prix égal, l'ordre de la liste est l'ordre d'arrivée (priorité prix-temps). Un ordre au repos : identifiant, prix, quantité > 0 (entiers naturels, pas de flottants).

Événements :
- `Limit s i p q` : apparie contre le côté opposé tant que son prix croise la limite `p`, dans l'ordre du carnet ; le reliquat se pose, derrière tous les ordres de même prix. Refusé (sans effet, quantité « abandonnée ») si `q = 0` ou si l'identifiant `i` est déjà au carnet.
- `Market s i q` : apparie contre le côté opposé sans limite de prix ; le reliquat est abandonné (jamais posé).
- `Cancel i` : retire l'ordre `i` du carnet ; sans effet s'il est absent.

Chaque échange se fait au prix du teneur (l'ordre au repos), pour `min(restant, quantité du teneur)` ; une exécution partielle laisse le teneur en tête de sa file avec sa quantité réduite. Un pas renvoie le nouveau carnet, la liste ordonnée des échanges, la quantité posée et la quantité abandonnée.

## Propriétés (jalon 1 : toutes prouvées ; `spec/Matching.v` sauf mention)
Les théorèmes de priorité et ceux qui suivent un identifiant (`step_fifo`, `step_price_priority`, `step_conserve_per_order`, `step_strict_priority`, `step_cancel_only`, `cancel_removes`) supposent `Inv` sur le carnet de départ ; `rest_time_priority_buy` et `rest_time_priority_sell` supposent seulement la liste triée.
- **Invariant** `Inv`, conservé par tout pas et toute suite d'événements depuis le carnet vide : listes triées, quantités > 0, identifiants distincts (et disjoints entre côtés), **pas de croisement** (tout prix d'achat < tout prix de vente).
- **Conservation** : pour limit/market, échangé + posé + abandonné = quantité entrante, et total du carnet après + échangé = avant + posé ; pour cancel, total après + retiré = avant ; l'ordre annulé n'est plus au carnet.
- **Priorité** : les teneurs des échanges forment un préfixe de la file du côté opposé (`step_fifo`) ; prix des échanges monotones et dans la limite du preneur (`step_price_priority`) ; le reliquat posé passe après tous les ordres de prix égal ou meilleur et avant tous les autres (`rest_time_priority_*`).
- **Ordre par ordre** (`spec/Priority.v`) : du côté consommé, la quantité au repos sous chaque identifiant ne diminue que de ce qui figure à son nom dans les échanges (`step_conserve_per_order`) ; un ordre au repos n'échange que si tous ceux qui le précèdent dans la file sont entièrement exécutés (`step_strict_priority`) ; chaque échange porte le preneur, un teneur du côté opposé et son prix (`step_trade_maker_price`) ; un ordre au marché n'abandonne de quantité que si le côté opposé est vidé (`step_market_exhausts`) ; un ordre limit de quantité non nulle et d'identifiant libre n'abandonne rien et pose son reliquat (`step_limit_accept`) ; un ordre au marché ne touche pas à son côté (`step_market_own_side`) ; une annulation ne retire que l'ordre désigné (`step_cancel_only`) ; un ordre limit refusé ne change pas le carnet (`step_limit_refuse`) ; après un pas, le côté consommé est un suffixe de la file, dont seul le premier ordre peut avoir une quantité réduite, à identifiant et prix égaux (`step_queue_kept`).
- **Capacité** (`spec/Capacity.v`) : `step_cap C` refuse (statut 2, quantité abandonnée) un ordre limit dont le côté de pose compte déjà `C` ordres, avant tout appariement, et vaut `step` sinon. Invariant conservé, aucun côté ne dépasse `C` depuis le carnet vide (`reachable_cap`) ; `run_cap C` vaut `run` si aucun côté n'est trouvé plein (`run_cap_run`), en particulier si `C` couvre les ordres présents et un ordre par événement (`run_cap_large`).
- **Déterminisme** : `step` est une fonction totale de Rocq ; une égalité de prix n'est tranchée que par l'ordre de la liste.
- Aucun axiome (`Print Assumptions` : « Closed under the global context »).

## Garanties sur une suite d'événements
`spec/BookProps.v`, depuis le carnet vide, pour `step` et `step_cap C` : prix d'exécution, comptes par identifiant, pas de sur-exécution, priorité prix-temps, neutralité des identifiants. Portée :
- Elles portent sur la spécification seule : aucun théorème ne les transporte jusqu'au code bedrock2 (`book_linked`).
- « Identifiant neuf » (`unique`, hypothèse de la non-sur-exécution et de la priorité prix-temps) vaut pour tous les ordres de la suite, ordres au marché compris. Le moteur ne l'impose pas (il ne refuse que l'ordre limite dont l'identifiant est déjà au carnet) : c'est à l'appelant de le garantir. Sans elle, le prix d'un échange est celui d'un dépôt antérieur de même identifiant et de même côté, pas forcément l'ordre au repos.
- La neutralité des identifiants sur une suite (`id_neutral`) compare le carnet final et les échanges ; les quantités posées et abandonnées sont comparées pas à pas (`ren_step`, `ren_step_cap`).
- `price_time` juge l'état après l'événement entier : elle ne contraint pas l'ordre des échanges à l'intérieur d'un événement (pour `step` : `step_fifo`).
- Ce sont des propriétés de sûreté : `step_cap 0`, qui refuse tout ordre limit, les vérifie.

## Voie d'implantation
Comme `aizelin-secure-boot` : programme bedrock2 qui raffine `step`, correction prouvée contre `spec/`, compilé par le compilateur prouvé vers RV32IM, exécuté sur le processeur Aizelin. Le carnet est un tableau en mémoire de capacité fixe (pas d'allocation dynamique), trié par insertion. La capacité bornée (carnet plein, ordre refusé) figure dans la spécification de l'implantation (`spec/Capacity.v`).

## État de l'art
Garg et Sarswat, *The Design and Regulation of Exchanges: A Formal Approach* (arXiv 2210.05447, FSTTCS 2022) : spécification formelle d'enchères doubles continues ; trois propriétés (priorité prix-temps, écart achat-vente positif, conservation) déterminent entièrement le comportement ; algorithme prouvé, extrait en vérificateur automatique. Ici : mêmes trois familles de propriétés (l'écart positif est l'absence de croisement de `Inv`), sans théorème d'unicité, sur un modèle exécutable minimal, avec une implantation bedrock2 compilée en RV32IM.

## Jalons
0 cadrage (ce document) · 1 spécification et invariants en Rocq (fait) · 2 programme bedrock2 et preuve de raffinement (fait, [implantation.md](implantation.md)) · 3 RV32IM : théorèmes sur le binaire pour la machine riscv-coq (fait), exécution sur le RTL d'Aizelin (testée, non prouvée).
