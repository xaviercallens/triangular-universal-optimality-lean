# D8a — état (14 déc. 2026)

Préenregistré : `prereg/D8a.json` (commit 25d7ae7, avant tout code).

**Fait [Tier A, sous réserve de fidélité des énoncés]** — `lean/Triangular/HighAlphaSeparation.lean`, compilé avec Lean 4.34.1 /
Mathlib d13f23b7 sur les cœurs 2,3 (`HighAlphaSeparation.log`, 15 s) :
- `gauss_sum_asymptotic` : pour des distances `d i ≥ r > 0`, minimum atteint, `Σ exp(-π d²)` finie, alors
  `-(1/(πα)) log Σ exp(-π α d²) → r²`. Empreinte `[propext, Classical.choice, Quot.sound]`.
- `separation_rigidity_abstract` : deux familles de sommes gaussiennes égales le long de `α_k → ∞` ont le même minimum.
- Contrôles : `ctl_two_points` (positif, propre) ; `ctl_sorry` déclare bien `sorryAx` (l'audit détecte un `sorry`).

**Pas fait** (H3 du prereg, non promis) : `PeriodicConfig` (base du réseau, covolume), `minSep > 0`, densité un d'un ensemble
périodique, identification de `energy` (liminf d'upstream) avec la somme sur les cosets, étape d'empilement planaire
(Thue / Fejes Tóth) qui restera une hypothèse explicite. Ces points sont [Tier L] (arXiv:2611.06278) : cités, non re-prouvés.
Le résultat ci-dessus n'est PAS le théorème de Faulhuber–Petersen ; c'est son lemme analytique (leur Lemme 3.1 sans la géométrie).
Aucune promotion de tier par une IA seule.
