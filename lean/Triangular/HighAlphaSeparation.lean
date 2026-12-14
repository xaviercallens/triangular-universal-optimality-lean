import Mathlib

/-!
# D8a (core): Laplace asymptotics behind the minimum-separation route

Faulhuber–Petersen, arXiv:2611.06278, Section 3 (Lemma 3.1): the decay rate of a periodic Gaussian energy as
`α → ∞` is the squared minimum distance. This file proves the analytic heart for any family of distances, with
no lattice geometry:

* `gauss_sum_asymptotic`: if `d i ≥ r > 0`, the value `r` is attained, and `∑ exp(-π (d i)²)` converges, then
  `-(1/(π α)) · log ∑ exp(-π α (d i)²) → r²`.
* `separation_rigidity_abstract`: two such families with equal sums along a sequence `α k → ∞` have equal
  minimum distance.

Not here: `PeriodicConfig`, density one, identification with upstream's `energy`, and the planar packing
uniqueness (Thue / Fejes Tóth), which will enter later only as an explicit hypothesis.
-/

namespace TriangularPeriodic

open Filter Topology Real

section Laplace

variable {ι : Type*}

private lemma summable_of_ge_one (d : ι → ℝ) (hs : Summable fun i => Real.exp (-π * (d i) ^ 2))
    {α : ℝ} (hα : 1 ≤ α) : Summable fun i => Real.exp (-π * α * (d i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i => ?_) hs
  apply Real.exp_le_exp.2
  have h0 : 0 ≤ π * (α - 1) * (d i) ^ 2 :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (sq_nonneg _)
  nlinarith [h0]

/-- Upper bound: `∑ exp(-π α d²) ≤ exp(-π (α-1) r²) · ∑ exp(-π d²)` for `α ≥ 1`. -/
private lemma tsum_upper (d : ι → ℝ) (r : ℝ) (hge : ∀ i, r ≤ d i) (hr : 0 < r)
    (hs : Summable fun i => Real.exp (-π * (d i) ^ 2)) {α : ℝ} (hα : 1 ≤ α) :
    ∑' i, Real.exp (-π * α * (d i) ^ 2) ≤
      Real.exp (-π * (α - 1) * r ^ 2) * ∑' i, Real.exp (-π * (d i) ^ 2) := by
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) (summable_of_ge_one d hs hα) (hs.mul_left _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : r ^ 2 ≤ (d i) ^ 2 := by nlinarith [hge i]
  have h2 : 0 ≤ α - 1 := by linarith
  nlinarith [Real.pi_pos, mul_nonneg h2 (sub_nonneg.2 h1), mul_nonneg Real.pi_pos.le (mul_nonneg h2 (sub_nonneg.2 h1))]

/-- **Laplace asymptotics.** -/
theorem gauss_sum_asymptotic (d : ι → ℝ) (r : ℝ) (hr : 0 < r) (hge : ∀ i, r ≤ d i)
    (hex : ∃ i0, d i0 = r) (hs : Summable fun i => Real.exp (-π * (d i) ^ 2)) :
    Tendsto (fun α : ℝ => -(1 / (π * α)) * Real.log (∑' i, Real.exp (-π * α * (d i) ^ 2)))
      atTop (𝓝 (r ^ 2)) := by
  obtain ⟨i0, hi0⟩ := hex
  set S1 := ∑' i, Real.exp (-π * (d i) ^ 2) with hS1
  have hS1pos : 0 < S1 := by
    refine (Summable.tsum_pos hs (fun i => (Real.exp_pos _).le) i0 (Real.exp_pos _))
  -- the two-sided bound, valid for α ≥ 1
  have key : ∀ α : ℝ, 1 ≤ α →
      Real.exp (-π * α * r ^ 2) ≤ ∑' i, Real.exp (-π * α * (d i) ^ 2) := by
    intro α hα
    have := (summable_of_ge_one d hs hα).le_tsum i0 (fun j _ => (Real.exp_pos _).le)
    simpa [hi0] using this
  have hpos : ∀ α : ℝ, 1 ≤ α → 0 < ∑' i, Real.exp (-π * α * (d i) ^ 2) :=
    fun α hα => lt_of_lt_of_le (Real.exp_pos _) (key α hα)
  -- lower and upper functions
  have hlow : Tendsto (fun α : ℝ => r ^ 2 - (α⁻¹) * (r ^ 2 + Real.log S1 / π)) atTop (𝓝 (r ^ 2)) := by
    have : Tendsto (fun α : ℝ => α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using tendsto_const_nhds.sub (this.mul_const (r ^ 2 + Real.log S1 / π))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    have hα0 : 0 < α := by linarith
    have hup := tsum_upper d r hge hr hs hα
    have hlog : Real.log (∑' i, Real.exp (-π * α * (d i) ^ 2)) ≤
        -π * (α - 1) * r ^ 2 + Real.log S1 := by
      calc Real.log (∑' i, Real.exp (-π * α * (d i) ^ 2))
          ≤ Real.log (Real.exp (-π * (α - 1) * r ^ 2) * S1) :=
            Real.log_le_log (hpos α hα) hup
        _ = -π * (α - 1) * r ^ 2 + Real.log S1 := by
            rw [Real.log_mul (Real.exp_pos _).ne' hS1pos.ne', Real.log_exp]
    have hπα : 0 < π * α := mul_pos Real.pi_pos hα0
    have hneg : -(1 / (π * α)) ≤ 0 := by
      have : 0 < 1 / (π * α) := by positivity
      linarith
    have := mul_le_mul_of_nonpos_left hlog hneg
    calc r ^ 2 - α⁻¹ * (r ^ 2 + Real.log S1 / π)
        = -(1 / (π * α)) * (-π * (α - 1) * r ^ 2 + Real.log S1) := by
          field_simp
          ring
      _ ≤ _ := this
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    have hα0 : 0 < α := by linarith
    have hlog : -π * α * r ^ 2 ≤ Real.log (∑' i, Real.exp (-π * α * (d i) ^ 2)) := by
      have := Real.log_le_log (Real.exp_pos _) (key α hα)
      rwa [Real.log_exp] at this
    have hπα : 0 < π * α := mul_pos Real.pi_pos hα0
    have hneg : -(1 / (π * α)) ≤ 0 := by
      have : 0 < 1 / (π * α) := by positivity
      linarith
    have := mul_le_mul_of_nonpos_left hlog hneg
    calc -(1 / (π * α)) * Real.log (∑' i, Real.exp (-π * α * (d i) ^ 2))
        ≤ -(1 / (π * α)) * (-π * α * r ^ 2) := this
      _ = r ^ 2 := by field_simp

end Laplace

section Rigidity

variable {ι κ : Type*}

/-- **Separation rigidity (abstract form).** If two families have equal Gaussian sums for a sequence
`α k → ∞`, their minimum distances coincide. -/
theorem separation_rigidity_abstract
    (d : ι → ℝ) (r : ℝ) (hr : 0 < r) (hge : ∀ i, r ≤ d i) (hex : ∃ i, d i = r)
    (hs : Summable fun i => Real.exp (-π * (d i) ^ 2))
    (e : κ → ℝ) (q : ℝ) (hq : 0 < q) (hge' : ∀ i, q ≤ e i) (hex' : ∃ i, e i = q)
    (hs' : Summable fun i => Real.exp (-π * (e i) ^ 2))
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (heq : ∀ k, ∑' i, Real.exp (-π * a k * (d i) ^ 2) = ∑' i, Real.exp (-π * a k * (e i) ^ 2)) :
    r = q := by
  have h1 := (gauss_sum_asymptotic d r hr hge hex hs).comp ha
  have h2 := (gauss_sum_asymptotic e q hq hge' hex' hs').comp ha
  have : Tendsto ((fun α : ℝ => -(1 / (π * α)) * Real.log (∑' i, Real.exp (-π * α * (d i) ^ 2))) ∘ a)
      atTop (𝓝 (q ^ 2)) := by
    refine h2.congr (fun k => ?_)
    simp only [Function.comp]
    rw [heq k]
  have hsq : r ^ 2 = q ^ 2 := tendsto_nhds_unique h1 this
  nlinarith [sq_nonneg (r - q), sq_nonneg (r + q), hr, hq, hsq,
    mul_pos hr hq]

end Rigidity

/-! ## Planted controls -/

/-- Positive control: the two-point family `d = (1, 2)` has limit `1² = 1`. -/
theorem ctl_two_points :
    Tendsto (fun α : ℝ => -(1 / (π * α)) * Real.log (∑' i : Fin 2, Real.exp (-π * α * (![1, 2] i) ^ 2)))
      atTop (𝓝 ((1 : ℝ) ^ 2)) :=
  gauss_sum_asymptotic (![1, 2] : Fin 2 → ℝ) 1 one_pos
    (fun i => by fin_cases i <;> norm_num) ⟨0, rfl⟩ (Summable.of_finite)

/-- Planted `sorry`: the audit below must report `sorryAx` for this one. -/
theorem ctl_sorry : (1 : ℕ) = 2 := by sorry

end TriangularPeriodic

#print axioms TriangularPeriodic.gauss_sum_asymptotic
#print axioms TriangularPeriodic.separation_rigidity_abstract
#print axioms TriangularPeriodic.ctl_two_points
#print axioms TriangularPeriodic.ctl_sorry
