# GOAL-D8 — unicité périodique de l'hexagonal (Faulhuber–Petersen, arXiv:2611.06278)

Boucle : choisir le premier échelon ouvert → un producteur (modèle selon la difficulté) → un vérificateur indépendant (autre agent,
recompile, relit l'énoncé, audite les axiomes) → je commite → mise à jour de ce tableau. Pas de promotion de tier par une IA seule.
Règles : cœurs 2,3 (`taskset`), aucun axiome personnalisé, résultats externes en hypothèse explicite, un fichier par agent.

| id | objectif | modèle | critère de réussite | état |
|---|---|---|---|---|
| D8a-1..5 | Laplace, PeriodicConfig, sommabilité, asymptotique, contrôle A, rigidité, unicité sous h_pack | — | noyau Lean, axiomes standard | fait (PR #6) |
| G1 | `DensityOne` d'upstream pour la `carrier` d'un `ofZLattice` de covolume n (comptage de points : `ZLattice` de Mathlib) | opus (difficile) | théorème compilé, 0 sorry, axiomes standard ; sinon blocage précis | ouvert |
| G2 | contrôle négatif : `A \ {0}` n'est la `carrier` d'aucune `PeriodicConfig` (argument de cosets : Λ ⊆ A, 0 ∉ carrier) | sonnet (moyen) | idem | ouvert |
| G3 | audit amont : `scripts/audit_upstream_cone.py` + rapport (dépendances de `universal_energy_minimum`, présence d'une borne de première couche G_α > f_α pour D8b) | sonnet | script exécuté, rapport sourcé (chemins:lignes) | ouvert |
| G4 | pont `energy` (liminf d'upstream) = somme de cosets pour une `carrier` périodique | opus | dépend de G1 | bloqué par G1 |
| G5 | D8b : identité de déficit LP + première couche stricte | opus | dépend de G3 | bloqué par G3 |
| G6 | D8c : démonstration de `h_pack` (Fejes Tóth, Voronoï) | — | long, non engagé | différé |

Arrêt : tous les échelons ouverts faits ou bloqués avec raison précise ; sinon deux tours sans progrès.
Humain : lecture de la fidélité des énoncés, e-mail aux auteurs, tout tier A/B.
