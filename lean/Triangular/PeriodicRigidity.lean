import Triangular.PeriodicTriangular

/-!
# D8a: separation rigidity for periodic configurations (Faulhuber–Petersen, Route I, Theorem 1.2(A) up to packing)

If a periodic configuration `C = ⋃ (v i + Λ)` (`n` cosets) has the same normalised Gaussian pair energy as the
triangular lattice `A` along a sequence `α_k → ∞`, then its minimum separation equals `triMinDist = √(2/√3)`.
The energies here are the *coset sums*; identifying them with upstream's `energy` (a `liminf`) is a separate
bridge, not done in this file. The planar packing step stays outside (hypothesis `h_pack`).
-/

namespace TriangularPeriodic

open Filter Topology Real Set

/-- The single translation `0` of the configuration `A`. -/
def zeroV : Fin 1 → Plane := fun _ => 0

/-- **Separation rigidity.** -/
theorem periodic_minSep_eq {n : ℕ} [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (ha1 : ∀ k, 1 ≤ a k)
    (heq : ∀ k, (1 / (n : ℝ)) * ∑' p : PairIdx Λ v, Real.exp (-π * a k * (pairDist Λ v p) ^ 2) =
      ∑' p : PairIdx latticeA zeroV,
        Real.exp (-π * a k * (pairDist latticeA zeroV p) ^ 2)) :
    ∃ r : ℝ, 0 < r ∧ (∀ p : PairIdx Λ v, r ≤ pairDist Λ v p) ∧ (∃ p, pairDist Λ v p = r) ∧
      r = triMinDist := by
  obtain ⟨r, hr, hall, hex, hlim⟩ := periodic_gaussian_asymptotic Λ v
  refine ⟨r, hr, hall, hex, ?_⟩
  have hA := (triangular_decay_rate).comp ha
  have hC := hlim.comp ha
  obtain ⟨pd, hpd⟩ := pairDist_A_attained
  have hsA : ∀ k, 0 < ∑' p : PairIdx latticeA zeroV,
      Real.exp (-π * a k * (pairDist latticeA zeroV p) ^ 2) := by
    intro k
    have hs : Summable fun p : PairIdx latticeA zeroV =>
        Real.exp (-π * (pairDist latticeA zeroV p) ^ 2) := (summable_gauss_pairs latticeA zeroV).subtype _
    exact (summable_of_ge_one (pairDist latticeA zeroV) hs (ha1 k)).tsum_pos (fun _ => (Real.exp_pos _).le) pd (Real.exp_pos _)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  -- the `C`-function equals the `A`-function plus `-(log n)/(π α_k)`
  have hfun : ∀ k, (-(1 / (π * a k)) * Real.log (∑' p : PairIdx Λ v, Real.exp (-π * a k * (pairDist Λ v p) ^ 2)))
      = (-(1 / (π * a k)) * Real.log (∑' p : PairIdx latticeA zeroV,
          Real.exp (-π * a k * (pairDist latticeA zeroV p) ^ 2))) + (-(1 / (π * a k)) * Real.log n) := by
    intro k
    have h1 : ∑' p : PairIdx Λ v, Real.exp (-π * a k * (pairDist Λ v p) ^ 2) =
        n * ∑' p : PairIdx latticeA zeroV,
          Real.exp (-π * a k * (pairDist latticeA zeroV p) ^ 2) := by
      rw [← heq k]; field_simp
    rw [h1, Real.log_mul hn.ne' (hsA k).ne']
    ring
  have hlogn : Tendsto (fun k => -(1 / (π * a k)) * Real.log n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => (a k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ha
    have := h0.mul_const (-(1 / π) * Real.log n)
    simp only [zero_mul] at this
    refine this.congr (fun k => ?_)
    have : a k ≠ 0 := by linarith [ha1 k]
    field_simp
  have hC' : Tendsto (fun k => (-(1 / (π * a k)) * Real.log (∑' p : PairIdx Λ v,
      Real.exp (-π * a k * (pairDist Λ v p) ^ 2)))) atTop (𝓝 (triMinDist ^ 2 + 0)) := by
    refine (hA.add hlogn).congr (fun k => (hfun k).symm)
  have hsq : r ^ 2 = triMinDist ^ 2 := by
    have := tendsto_nhds_unique hC hC'
    simpa using this
  have hd : 0 < triMinDist := Real.sqrt_pos.2 (by positivity)
  nlinarith [sq_nonneg (r - triMinDist), mul_pos hr hd]

end TriangularPeriodic

#print axioms TriangularPeriodic.periodic_minSep_eq
