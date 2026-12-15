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

## Tours de boucle 1 et 2 (14 déc., workflow, producteur ≠ vérificateur, recompilés par le lead)
- `PeriodicDensity.lean` (G1) : `ofZLattice_upDensityOne`, `periodic_upLocallyFinite` (DensityOne et LocallyFinite au sens d'upstream, définitions copiées mot pour mot sous `Up*`).
- `PeriodicVacancy.lean` (G2) : `vacancy_not_periodic` (A \ {0} n'est la carrier d'aucune `PeriodicConfig`), contrôle positif `periodicA_carrier_eq`.
- `PeriodicEnergyBridge.lean` (G4) : `upEnergy_gauss_eq` : l'`energy` (liminf) d'upstream d'une carrier périodique de covolume n vaut `(1/n)·Σ exp(-πα d²)` pour tout α > 0 ; `periodic_minSep_eq_of_upEnergy` : l'hypothèse d'égalité d'énergies d'upstream avec celles de `A` le long de α_k → ∞ donne `minSep = triMinDist`.
- G3 : `scripts/audit_upstream_cone.py`, `docs/UPSTREAM_CERTIFICATE_AND_ADEQUACY_AUDIT.md` : pas de borne stricte G_α > f_α en amont (grep).
Toujours **non fait** : D8b (borne de première couche, hypothèse ou preuve), D8c (`h_pack`) ; fidélité des énoncés à relire par un humain (les définitions `Up*` sont des copies, pas des imports : le module amont `Energy.Basic` n'est pas construit ici). Aucune promotion de tier.

## Tour 3 (G5, D8b conditionnel)
- `PeriodicDeficit.lean` : `minSep_ge_of_single_gaussian_eq`, `periodic_unique_single_gaussian` (et variante `UpEnergy`) : si l'identité de déficit (éq. (14) de l'article, Poisson), le minorant `f ≤ G`, la stricte première couche (Lemme 4.2) et l'égalité d'énergie en **un seul** α₀ tiennent, alors toutes les distances sont ≥ `triMinDist`, d'où C ≅ A sous `h_pack`. Les trois hypothèses analytiques sont [Tier L], non démontrées ici. Contrôle de non-vacuité sur C = A (f jouet, non Schwartz) ; contrôle négatif : f = G n'est pas strict.
- Éclaireurs : `docs/D8B_SCOUT_PAPER.md` (preuve de l'article, étapes algébriques vs Poisson) et `docs/D8B_SCOUT_UPSTREAM.md` (amont : `sharp_gaussian_minorants`, `GaussianPair.lattice_contact`, `sharp_value`, pas de strict ; Poisson Mathlib seulement en dimension 1 sur ℤ). Estimations de travail = jugement des agents, pas des mesures.
- Limite relevée par le vérificateur : l'hypothèse de déficit laisse T et f libres (T ≥ 0 seulement) ; le lien avec le f_t de l'article n'est que dans les docstrings.

## Tour 4 (G5b) — énoncés sur les vrais modules d'amont
- `PeriodicUpstream.lean` (15 `#print axioms` propres, recompilé par le lead) : les copies `Up*` sont égales par `rfl` aux définitions d'amont (`upEnergy_eq_energy`, `upDensityOne_iff`, …) ; `A_eq_triangularLattice` par `A_eq_support` d'amont ; restatements sur `OAI.TriangularUniversal.energy`.
- `fAlpha α := (gaussianPair α hα).first` (vraie fonction de Schwartz d'amont, tout α > 0) : `fAlpha_le`, `fAlpha_minorant` (hypothèse Minorant de `PeriodicDeficit` déchargée), `fAlpha_contact`, `EA_eq_sharp_value` (éq. (10)), `periodic_unique_single_gaussian_fAlpha`.
- Toujours hypothèses : identité de déficit (Poisson, TODO), `FirstShellStrict` (Lemme 4.2), `0 ≤ T`, sommabilité des termes de déficit pour un Λ général, `h_pack`. Le théorème d'unicité n'est donc PAS inconditionnel.
