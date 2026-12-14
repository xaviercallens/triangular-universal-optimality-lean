# D8a — état (14 déc. 2026)

Préenregistré : `prereg/D8a.json` (commit 25d7ae7, avant tout code).

**Fait [Tier A, sous réserve de fidélité des énoncés]** — `lean/Triangular/HighAlphaSeparation.lean`, compilé avec Lean 4.34.1 /
Mathlib d13f23b7 sur les cœurs 2,3 (`HighAlphaSeparation.log`, 15 s) :
- `gauss_sum_asymptotic` : pour des distances `d i ≥ r > 0`, minimum atteint, `Σ exp(-π d²)` finie, alors
  `-(1/(πα)) log Σ exp(-π α d²) → r²`. Empreinte `[propext, Classical.choice, Quot.sound]`.
- `separation_rigidity_abstract` : deux familles de sommes gaussiennes égales le long de `α_k → ∞` ont le même minimum.
- Contrôles : `ctl_two_points` (positif, propre) ; `ctl_sorry` déclare bien `sorryAx` (l'audit détecte un `sorry`).

**Ajouté le 14 déc. (PR #6)** — tous compilés, empreinte `[propext, Classical.choice, Quot.sound]` (journaux `*.log`) :
- `PeriodicConfig.lean` : `PeriodicConfig` (sous-groupe discret Λ + n translations à cosets distincts), `locallyFinite`
  (toute boule ne contient qu'un nombre fini de points), `exists_sep` (séparation minimale r > 0).
- `PeriodicEnergy.lean` : `summable_gauss_coset`, `summable_gauss_pairs` (poids gaussiens sommables sur un ℤ-réseau, par
  `ZLattice.summable_norm_rpow` de Mathlib).
- `PeriodicAsymptotic.lean` : `periodic_gaussian_asymptotic` : pour un ℤ-réseau Λ du plan et n ≥ 1 translations, la plus petite
  distance non nulle r > 0 est atteinte et `-(1/(πα)) log Σ exp(-πα‖v_i-v_j+l‖²) → r²` (Lemme 3.1 de Faulhuber–Petersen,
  démontré ici, pas supposé).

**Ajouté ensuite (PR #6)** — mêmes garanties (journaux `*.log`, 0 erreur, 0 `sorryAx`) :
- `PeriodicTriangular.lean` : `ofZLattice` (un ℤ-réseau + cosets distincts donne un `PeriodicConfig`) ; `latticeA` = ℤ-span de
  `triangularPoint (1,0)`, `(0,1)`, ℤ-réseau du plan, d'ensemble sous-jacent `A` d'upstream (`mem_latticeA`, `periodicA_carrier`) ;
  **contrôle positif** `triangular_decay_rate` : le taux de décroissance gaussien de A vaut `triMinDist² = 2/√3`.
- `PeriodicRigidity.lean` : `periodic_minSep_eq` : si l'énergie de paires normalisée (1/n)·Σ de C égale celle de A le long de
  α_k → ∞ (α_k ≥ 1), alors la séparation minimale de C est `triMinDist = √(2/√3)`.
- `PeriodicUnique.lean` : `CongruentToA`, `PeriodicMaxPackingUnique` (énoncé de Thue / Fejes Tóth, **hypothèse `h_pack`, jamais un axiome**),
  `periodic_unique_of_packing` : sous `h_pack`, une telle C est congruente à A. [Tier L] pour `h_pack`, le reste est vérifié par le noyau.

**Pas fait** : la densité un (covolume) comme *conséquence* ; l'identification de `energy` (liminf d'upstream) avec la somme sur
les cosets (ici l'hypothèse d'égalité porte sur les sommes de cosets, pas sur `energy`) ; le contrôle négatif « A \ {0} n'est pas
périodique » ; D8b (déficit LP, force de la première couche) et D8c (démonstration de `h_pack`). Le statut de `PeriodicMaxPackingUnique`
(vrai en dimension 2, cité Tier L : Thue / Fejes Tóth) n'est pas démontré ici ; un relecteur humain doit confirmer que l'énoncé formel
traduit bien la littérature (covolume = n, séparation ≥ triMinDist). Aucune promotion de tier par une IA seule.
