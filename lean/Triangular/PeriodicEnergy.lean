import Triangular.HighAlphaSeparation
import Triangular.PeriodicConfig
import Mathlib

/-!
# D8a: summability of the periodic Gaussian sum on a `ℤ`-lattice of the plane

For a `ℤ`-lattice `Λ` of the plane (Mathlib's `IsZLattice`) and translations `v : Fin n → Plane`, the family of
pair displacements `v i - v j + l` (`l ∈ Λ`) has summable Gaussian weights `exp(-π ‖·‖²)`. This is the hypothesis
of `gauss_sum_asymptotic`. The zero displacement is included in this file (the summable family is on all of
`(Fin n × Fin n) × Λ`); excluding it is the next step.
-/

namespace TriangularPeriodic

open Filter Topology Real Set Metric

variable (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Gaussian tail bound: `exp(-π x²/4) ≤ (384/π³) · x⁻⁶` for `x > 0`. -/
lemma exp_neg_quarter_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-π * x ^ 2 / 4) ≤ (384 / π ^ 3) * x ^ (-6 : ℝ) := by
  have hy : 0 ≤ π * x ^ 2 / 4 := by positivity
  have h := Real.pow_div_factorial_le_exp (π * x ^ 2 / 4) hy 3
  have hexp : Real.exp (-π * x ^ 2 / 4) = (Real.exp (π * x ^ 2 / 4))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hpos : 0 < (π * x ^ 2 / 4) ^ 3 / (Nat.factorial 3 : ℝ) := by positivity
  rw [hexp, Real.rpow_neg hx.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h hpos
  calc (Real.exp (π * x ^ 2 / 4))⁻¹ ≤ ((π * x ^ 2 / 4) ^ 3 / 6)⁻¹ := inv_anti₀ hpos h
    _ = 384 / π ^ 3 * (x ^ 6)⁻¹ := by field_simp; ring

/-- For fixed `c`, the Gaussian weights of the shifted lattice are summable. -/
theorem summable_gauss_coset (c : Plane) :
    Summable fun l : Λ => Real.exp (-π * ‖c + (l : Plane)‖ ^ 2) := by
  have hrank : (-6 : ℝ) < -Module.finrank ℤ Λ := by
    rw [ZLattice.rank ℝ Λ]; simp [finrank_euclideanSpace]; norm_num
  have hS := (ZLattice.summable_norm_rpow Λ (-6) hrank).mul_left (384 / π ^ 3)
  refine Summable.of_norm_bounded_eventually hS ?_
  -- eventually (outside the finite ball of radius 2‖c‖+1) the bound holds
  have hfin : {l : Λ | ‖(l : Plane)‖ ≤ 2 * ‖c‖ + 1}.Finite := by
    have h0 : DiscreteTopology (Λ : Set Plane) := inferInstance
    have hc : IsClosed (Λ : Set Plane) := by
      have : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
      exact Λ.toAddSubgroup.isClosed_of_discreteTopology
    have := Metric.finite_isBounded_inter_isClosed (DiscreteTopology.isDiscrete (s := (Λ : Set Plane)))
      (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2 * ‖c‖ + 1)) hc
    refine (this.preimage_embedding (Function.Embedding.subtype _)).subset ?_
    intro l hl
    exact ⟨by simpa using hl, l.2⟩
  filter_upwards [hfin.compl_mem_cofinite] with l hl
  have hl' : 2 * ‖c‖ + 1 < ‖(l : Plane)‖ := by simpa using hl
  have hlpos : 0 < ‖(l : Plane)‖ := by linarith [norm_nonneg c]
  have hge : ‖(l : Plane)‖ / 2 ≤ ‖c + (l : Plane)‖ := by
    have := norm_sub_norm_le (l : Plane) (-c)
    have h2 : ‖(l : Plane) - -c‖ = ‖c + (l : Plane)‖ := by rw [sub_neg_eq_add, add_comm]
    rw [h2, norm_neg] at this
    linarith
  have hnonneg : 0 ≤ Real.exp (-π * ‖c + (l : Plane)‖ ^ 2) := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnonneg]
  calc Real.exp (-π * ‖c + (l : Plane)‖ ^ 2)
      ≤ Real.exp (-π * ‖(l : Plane)‖ ^ 2 / 4) := by
        apply Real.exp_le_exp.2
        have : (‖(l : Plane)‖ / 2) ^ 2 ≤ ‖c + (l : Plane)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hge 2
        nlinarith [Real.pi_pos]
    _ ≤ (384 / π ^ 3) * ‖(l : Plane)‖ ^ (-6 : ℝ) := exp_neg_quarter_le hlpos
    _ = _ := by simp [norm_norm]

/-- The Gaussian weights of all pair displacements `v i - v j + l` are summable. -/
theorem summable_gauss_pairs {n : ℕ} (v : Fin n → Plane) :
    Summable fun p : (Fin n × Fin n) × Λ =>
      Real.exp (-π * ‖(v p.1.1 - v p.1.2) + (p.2 : Plane)‖ ^ 2) := by
  rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
  exact ⟨fun x => summable_gauss_coset Λ (v x.1 - v x.2), Summable.of_finite⟩

end TriangularPeriodic

#print axioms TriangularPeriodic.summable_gauss_coset
#print axioms TriangularPeriodic.summable_gauss_pairs
