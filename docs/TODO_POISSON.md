# TODO (travail futur) — identité de Poisson décalée pour un réseau de rang 2

**Status (15 Dec 2026, branch `poisson-falpha`, not merged):** done for the upstream minorant. `lean/Triangular/PoissonFAlpha.lean`
proves `shiftedPoisson_fAlpha` (shifted Poisson on every rank-2 lattice for `f_α` and `f̂_α`, every `α > 0`),
`deficitIdentity_fAlpha` (`DeficitIdentity` with `T = Tpaper ≥ 0`, deficit terms summable) and
`periodic_unique_single_gaussian_fAlpha_poisson` (the uniqueness theorem without the hypotheses `DeficitIdentity`, `0 ≤ T`,
summability). Route (1)/(2) was not needed in general: upstream writes `f_α` as continuous linear functionals of Gaussian atoms
`e^{-π z(t)‖x‖²}` on a compact parameter set, and A4 (`lattice_poisson_clm`) already covered those. Still hypotheses:
`FirstShellStrict` (Lemma 4.2) and `h_pack`. Axioms: `[propext, Classical.choice, Quot.sound]`. Shifted Poisson for a general
Schwartz function is still not proved.

**Décision du propriétaire (14 déc. 2026)** : l'identité de Poisson reste un travail futur ; en attendant elle est une hypothèse
explicite [Tier L] (identité de déficit, éq. (14) de arXiv:2611.06278), jamais un axiome.

À prouver : pour un ℤ-réseau Λ de rang 2 de EuclideanSpace ℝ (Fin 2), de réseau dual Λ*, de covolume N, f de Schwartz et c ∈ Plane :
Σ_{λ∈Λ} f(c+λ) = (1/N) Σ_{ξ∈Λ*} \hat f(ξ) e^{2πi⟨ξ,c⟩}.
Constat des éclaireurs (estimations de jugement, non mesurées) : Mathlib n'a Poisson qu'en dimension 1 sur ℤ ; l'amont ne l'a que
pour A à l'origine (Energy/Theta.lean, LatticePoisson.lean, PairPoisson.lean). Estimation : 500-900 lignes pour le Poisson décalé,
puis 200-350 pour l'algèbre |S(ξ)|² et la sommabilité, 3-5 tours opus + vérificateur.
Pistes : (1) changement de variables par une isométrie/application linéaire vers ℤ², puis Poisson 1D deux fois (comme Energy/Theta.lean) ;
(2) séries de Fourier multidimensionnelles `hasSum_mFourier_series_apply_of_summable` (AddCircleMulti.lean) sur le tore ℝ²/Λ.
Sortie attendue : un théorème remplaçant l'hypothèse `DeficitIdentity` de PeriodicDeficit.lean (avec T = (1/N²) Σ_{ξ≠0} \hat f(ξ)|S(ξ)|²).
