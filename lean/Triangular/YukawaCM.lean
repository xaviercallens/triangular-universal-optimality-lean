import OAI.Analysis.Triangular.Energy.Universal

/-!
# The Yukawa potential is admissible

In the variable `t = r²` the screened Coulomb potential `exp(-κ r) / r` is `yukawa κ t = exp(-κ √t) / √t`. For every
`κ > 0` it satisfies upstream's `AdmissiblePotential`: smooth on `(0, ∞)`, non-negative, and
`0 ≤ (-1)^n * iteratedDeriv n (yukawa κ) t` for all `n` and `t > 0`.

The proof is elementary (no integral representation). With `y = κ √t`,

`(-1)^n * iteratedDeriv n (yukawa κ) t = exp(-y) * Pₙ(y) / (√t)^(2n+1)`,

where `P₀ = 1` and `Pₙ₊₁ = ½ ((X + (2n+1)) Pₙ - X Pₙ')`. The coefficients of `Pₙ` stay non-negative because the
coefficient of `X^j` in `Pₙ₊₁` is `½ (pⱼ₋₁ + (2n+1-j) pⱼ)` and `pⱼ = 0` for `j > n`.

`yukawa_admissible` does not use `universal_energy_minimum`. Any optimality statement deduced from it does, and is
conditional on it in the same way as `triangular_riesz_optimal` (see LIMITATIONS, L1).
-/

namespace TriangularYukawa

open OAI.AtomicTriangular Polynomial

/-- Yukawa (screened Coulomb) potential in the variable `t = r²`. -/
noncomputable def yukawa (κ : ℝ) : ℝ → ℝ := fun t => Real.exp (-(κ * √t)) / √t

/-- Statement shape: `yukawa κ (r²) = exp(-κ r) / r` for `r > 0`. -/
example (κ r : ℝ) (hr : 0 < r) : yukawa κ (r ^ 2) = Real.exp (-(κ * r)) / r := by
  unfold yukawa
  rw [Real.sqrt_sq hr.le]

/-- One differentiation step of the closed form. -/
private lemma hasDerivAt_step (κ : ℝ) (n : ℕ) (P : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => Real.exp (-(κ * √u)) * P.eval (κ * √u) / √u ^ (2 * n + 1))
      (-(Real.exp (-(κ * √t)) *
        (C (1 / 2) * ((X + C (2 * (n : ℝ) + 1)) * P - X * derivative P)).eval (κ * √t) /
          √t ^ (2 * (n + 1) + 1))) t := by
  have hx : 0 < √t := Real.sqrt_pos.2 ht
  have hs : HasDerivAt (fun u => √u) (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hy : HasDerivAt (fun u => κ * √u) (κ * (1 / (2 * √t))) t := hs.const_mul κ
  have hP : HasDerivAt (fun u => P.eval (κ * √u)) ((derivative P).eval (κ * √t) * (κ * (1 / (2 * √t)))) t :=
    HasDerivAt.comp (h₂ := fun y => P.eval y) (h := fun u => κ * √u) t (P.hasDerivAt (κ * √t)) hy
  have hD := (hy.neg.exp.mul hP).div (hs.pow (2 * n + 1)) (pow_ne_zero _ hx.ne')
  refine hD.congr_deriv ?_
  simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
    Nat.add_sub_cancel]
  push_cast
  have hx' := hx.ne'
  field_simp
  ring

/-- **Closed form of the iterated derivatives**, with the sign and support of the coefficients of `Pₙ`. -/
private lemma iteratedDeriv_yukawa (κ : ℝ) (n : ℕ) :
    ∃ P : ℝ[X], (∀ j, 0 ≤ P.coeff j) ∧ (∀ j, n < j → P.coeff j = 0) ∧ 0 < P.coeff 0 ∧ 0 < P.coeff n ∧
      ∀ t : ℝ, 0 < t → iteratedDeriv n (yukawa κ) t =
        (-1) ^ n * (Real.exp (-(κ * √t)) * P.eval (κ * √t) / √t ^ (2 * n + 1)) := by
  induction n with
  | zero =>
    refine ⟨1, fun j => ?_, fun j hj => ?_, by simp, by simp, fun t _ => by simp [yukawa]⟩
    · rw [coeff_one]; split_ifs <;> norm_num
    · rw [coeff_one]
      split_ifs with h
      · omega
      · rfl
  | succ n ih =>
    obtain ⟨P, hnn, hdeg, h0, hn, hP⟩ := ih
    have hc0 : (C (1 / 2) * ((X + C (2 * (n : ℝ) + 1)) * P - X * derivative P)).coeff 0 =
        1 / 2 * ((2 * n + 1) * P.coeff 0) := by
      rw [coeff_C_mul, coeff_sub, add_mul, coeff_add, coeff_X_mul_zero, coeff_X_mul_zero, coeff_C_mul]
      ring
    have hcs (j : ℕ) : (C (1 / 2) * ((X + C (2 * (n : ℝ) + 1)) * P - X * derivative P)).coeff (j + 1) =
        1 / 2 * (P.coeff j + (2 * n - j) * P.coeff (j + 1)) := by
      rw [coeff_C_mul, coeff_sub, add_mul, coeff_add, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_derivative]
      ring
    refine ⟨C (1 / 2) * ((X + C (2 * (n : ℝ) + 1)) * P - X * derivative P), fun j => ?_, fun j hj => ?_, ?_, ?_,
      fun t ht => ?_⟩
    · cases j with
      | zero => rw [hc0]; have := hnn 0; positivity
      | succ j =>
        rw [hcs]
        have h1 : 0 ≤ (2 * (n : ℝ) - j) * P.coeff (j + 1) := by
          rcases Nat.lt_or_ge n (j + 1) with h | h
          · rw [hdeg _ h, mul_zero]
          · have h2 : ((j + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h
            push_cast at h2
            have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
            exact mul_nonneg (by linarith) (hnn _)
        have := hnn j
        positivity
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hcs, hdeg i (by omega), hdeg (i + 1) (by omega)]
      ring
    · rw [hc0]; positivity
    · rw [hcs, hdeg (n + 1) (by omega)]
      linarith
    · have hev : iteratedDeriv n (yukawa κ) =ᶠ[nhds t]
          fun u => (-1) ^ n * (Real.exp (-(κ * √u)) * P.eval (κ * √u) / √u ^ (2 * n + 1)) := by
        filter_upwards [Ioi_mem_nhds ht] with u hu using hP u hu
      rw [iteratedDeriv_succ, hev.deriv_eq, ((hasDerivAt_step κ n P ht).const_mul ((-1) ^ n)).deriv]
      ring

/-- **The Yukawa potential is admissible.** For every `κ > 0`, `t ↦ exp(-κ √t) / √t` is smooth on `(0, ∞)`,
non-negative and completely monotone. -/
theorem yukawa_admissible {κ : ℝ} (hκ : 0 < κ) : AdmissiblePotential (yukawa κ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => √u) t := Real.contDiffAt_sqrt (ne_of_gt ht)
    exact (((contDiffAt_const.mul hs).neg.exp).div hs (Real.sqrt_pos.2 ht).ne').contDiffWithinAt
  · intro t _
    exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg t)
  · intro n t ht
    obtain ⟨P, hnn, -, -, -, hP⟩ := iteratedDeriv_yukawa κ n
    have hx : 0 < √t := Real.sqrt_pos.2 ht
    have hev : 0 ≤ P.eval (κ * √t) := by
      rw [eval_eq_sum_range]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hnn j) (by positivity)
    have h1 : ((-1 : ℝ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; norm_num
    rw [hP t ht, ← mul_assoc, h1, one_mul]
    positivity

/-- **Negative control.** Multiplying by `√t` instead of dividing breaks admissibility, for every `κ > 0`: at
`t = 1 / (2κ)²` the first derivative of `exp(-κ √t) * √t` is positive. -/
private theorem yukawa_mul_not_admissible {κ : ℝ} (hκ : 0 < κ) :
    ¬ AdmissiblePotential (fun t => Real.exp (-(κ * √t)) * √t) := by
  intro h
  have ht : 0 < (1 / (2 * κ)) ^ 2 := by positivity
  have h1 := h.2.2 1 _ ht
  have hsq : √((1 / (2 * κ)) ^ 2) = 1 / (2 * κ) := Real.sqrt_sq (by positivity)
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hD := (hs.const_mul κ).neg.exp.mul hs
  have hval : deriv (fun t => Real.exp (-(κ * √t)) * √t) ((1 / (2 * κ)) ^ 2) = Real.exp (-(1 / 2)) * (κ / 2) := by
    refine (hD.congr_deriv ?_).deriv
    simp only [Pi.neg_apply, hsq]
    have hk : κ * (1 / (2 * κ)) = 1 / 2 := by field_simp
    rw [hk]
    field_simp
    ring
  rw [iteratedDeriv_one, hval] at h1
  have : 0 < Real.exp (-(1 / 2)) * (κ / 2) := by positivity
  linarith

#print axioms yukawa_admissible
#print axioms iteratedDeriv_yukawa
#print axioms yukawa_mul_not_admissible

end TriangularYukawa
