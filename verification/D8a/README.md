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

**Pas fait** : le lien `PeriodicConfig` (sous-groupe discret) ↔ `IsZLattice` (même objet dans le plan, non formalisé),
le contrôle positif « A est périodique, minSep A = √(2/√3) » ; la densité un (covolume) ; l'identification de `energy`
(liminf d'upstream) avec la somme sur les cosets ; `periodic_universal_minimizer_minSep_eq` ; l'étape d'empilement
planaire (Thue / Fejes Tóth), qui restera une hypothèse explicite `h_pack`. Ces points sont [Tier L] (arXiv:2611.06278) : cités, non re-prouvés.
Le résultat ci-dessus n'est PAS le théorème de Faulhuber–Petersen ; c'est son lemme analytique (leur Lemme 3.1 sans la géométrie).
Aucune promotion de tier par une IA seule.
