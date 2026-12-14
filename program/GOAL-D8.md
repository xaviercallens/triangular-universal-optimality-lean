# GOAL-D8 — unicité périodique de l'hexagonal (Faulhuber–Petersen, arXiv:2611.06278)

Boucle : choisir le premier échelon ouvert → un producteur (modèle selon la difficulté) → un vérificateur indépendant (autre agent,
recompile, relit l'énoncé, audite les axiomes) → je commite → mise à jour de ce tableau. Pas de promotion de tier par une IA seule.
Règles : cœurs 2,3 (`taskset`), aucun axiome personnalisé, résultats externes en hypothèse explicite, un fichier par agent.

| id | objectif | modèle | critère de réussite | état |
|---|---|---|---|---|
| D8a-1..5 | Laplace, PeriodicConfig, sommabilité, asymptotique, contrôle A, rigidité, unicité sous h_pack | — | noyau Lean, axiomes standard | fait (PR #6) |
| G1 | `DensityOne` d'upstream pour la `carrier` d'un `ofZLattice` de covolume n (comptage de points : `ZLattice` de Mathlib) | opus (difficile) | théorème compilé, 0 sorry, axiomes standard ; sinon blocage précis | **fait** (tour 1, opus ; vérifié par sonnet puis recompilé par le lead) : `ofZLattice_upDensityOne`, `periodic_upLocallyFinite` ; définitions Up* copiées mot pour mot d'upstream |
| G2 | contrôle négatif : `A \ {0}` n'est la `carrier` d'aucune `PeriodicConfig` (argument de cosets : Λ ⊆ A, 0 ∉ carrier) | sonnet (moyen) | idem | **fait** : `vacancy_not_periodic`, contrôle positif `periodicA_carrier_eq` |
| G3 | audit amont : `scripts/audit_upstream_cone.py` + rapport (dépendances de `universal_energy_minimum`, présence d'une borne de première couche G_α > f_α pour D8b) | sonnet | script exécuté, rapport sourcé (chemins:lignes) | **fait** : aucune borne stricte G_α > f_α en amont (grep) → G5 devra la prouver ou la prendre en hypothèse ; centrage à 0 de l'énergie à traiter en G4 |
| G4 | pont `energy` (liminf d'upstream) = somme de cosets pour une `carrier` périodique | opus | dépend de G1 | **fait** (tour 2, opus ; vérifié par sonnet, recompilé par le lead) : `upEnergy_gauss_eq` pour tout α > 0, `covolume_latticeA = 1`, `periodic_minSep_eq_of_upEnergy` |
| G5 | D8b : identité de déficit LP + première couche stricte | opus | dépend de G3 | **cœur algébrique fait** (tour 3) : `minSep_ge_of_single_gaussian_eq`, `periodic_unique_single_gaussian` (un seul α₀) ; hypothèses explicites [Tier L] : identité de déficit (Poisson, éq. (14) de l'article), minorant, première couche stricte (Lemme 4.2). **Reste G5b** : Poisson décalé pour un réseau de rang 2 (500-900 lignes, rien dans Mathlib ni en amont) ; Lemme 4.2 hors de portée à court terme ; remplacer les copies `Up*` par les vrais modules amont (Energy.Basic est construit, contrairement à ce que nous pensions) ; utiliser `sharp_gaussian_minorants` d'amont pour f_α |
| G6 | D8c : démonstration de `h_pack` (Fejes Tóth, Voronoï) | — | long, non engagé | différé |

Arrêt : tous les échelons ouverts faits ou bloqués avec raison précise ; sinon deux tours sans progrès.
Humain : lecture de la fidélité des énoncés, e-mail aux auteurs, tout tier A/B.
