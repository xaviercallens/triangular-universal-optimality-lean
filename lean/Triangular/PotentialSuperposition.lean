import Triangular.Riesz

/-!
# Conic closure of `AdmissiblePotential` and multi-power Riesz optimality

Proves that `OAI.TriangularUniversal.AdmissiblePotential` is closed under non-negative scalar
multiplication and pointwise addition on `(0, ∞)`. Consequently, any non-negative superposition
`t ↦ c₁ * riesz s₁ t + c₂ * riesz s₂ t` (`s₁, s₂ > 0`, `c₁, c₂ ≥ 0`) — including repulsive
bi-power cores such as `c₁ r⁻¹² + c₂ r⁻⁶` — is minimized at density one by the triangular lattice.

Conditional on upstream `universal_energy_minimum` (LIMITATIONS, L1). If a term with a positive
coefficient has `s ≤ 2`, the lattice energy is infinite and the inequality only reads `∞ ≤ ∞` (L5).
-/

namespace TriangularRiesz

open OAI.AtomicTriangular Set

/-- Non-negative scalar multiples of an admissible potential remain admissible. -/
theorem admissible_smul {g : ℝ → ℝ} (hg : AdmissiblePotential g) {c : ℝ} (hc : 0 ≤ c) :
    AdmissiblePotential (fun t => c * g t) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · exact contDiffOn_const.mul h1
  · intro t ht
    exact mul_nonneg hc (h2 t ht)
  · intro r t ht
    rw [iteratedDeriv_const_mul_field c g]
    have hcr : 0 ≤ (-1) ^ r * iteratedDeriv r g t := h3 r t ht
    calc (0 : ℝ) ≤ c * ((-1) ^ r * iteratedDeriv r g t) := mul_nonneg hc hcr
      _ = (-1) ^ r * (c * iteratedDeriv r g t) := by ring

/-- Pointwise sums of admissible potentials remain admissible. -/
theorem admissible_add {g₁ g₂ : ℝ → ℝ}
    (hg₁ : AdmissiblePotential g₁) (hg₂ : AdmissiblePotential g₂) :
    AdmissiblePotential (fun t => g₁ t + g₂ t) := by
  obtain ⟨h1₁, h2₁, h3₁⟩ := hg₁
  obtain ⟨h1₂, h2₂, h3₂⟩ := hg₂
  refine ⟨?_, ?_, ?_⟩
  · exact h1₁.add h1₂
  · intro t ht
    exact add_nonneg (h2₁ t ht) (h2₂ t ht)
  · intro r t ht
    have hd₁ : ContDiffAt ℝ r g₁ t := (h1₁.contDiffAt (Ioi_mem_nhds ht)).of_le (by simp)
    have hd₂ : ContDiffAt ℝ r g₂ t := (h1₂.contDiffAt (Ioi_mem_nhds ht)).of_le (by simp)
    rw [iteratedDeriv_fun_add hd₁ hd₂]
    have h_sum := add_nonneg (h3₁ r t ht) (h3₂ r t ht)
    calc (0 : ℝ) ≤ (-1) ^ r * iteratedDeriv r g₁ t + (-1) ^ r * iteratedDeriv r g₂ t := h_sum
      _ = (-1) ^ r * (iteratedDeriv r g₁ t + iteratedDeriv r g₂ t) := by ring

/-- Any non-negative bi-power Riesz core `c₁ * riesz s₁ + c₂ * riesz s₂` (`s₁, s₂ > 0`) is admissible. -/
theorem bi_riesz_admissible {s₁ s₂ c₁ c₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    AdmissiblePotential (fun t => c₁ * riesz s₁ t + c₂ * riesz s₂ t) :=
  admissible_add (admissible_smul (riesz_admissible hs₁) hc₁)
    (admissible_smul (riesz_admissible hs₂) hc₂)

/-- **Bi-power Riesz optimality.** At density one, the triangular lattice minimizes every
non-negative bi-power Riesz core `c₁ r^{-s₁} + c₂ r^{-s₂}` among locally finite configurations.
Conditional on upstream `universal_energy_minimum`. -/
theorem triangular_bi_riesz_optimal {s₁ s₂ c₁ c₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (C : Set Plane) (hC : LocallyFinite C) (hd : DensityOne C) :
    latticeEnergy (fun t => c₁ * riesz s₁ t + c₂ * riesz s₂ t) ≤
      energy (fun t => c₁ * riesz s₁ t + c₂ * riesz s₂ t) C :=
  (universal_energy_minimum (fun t => c₁ * riesz s₁ t + c₂ * riesz s₂ t) C
    (bi_riesz_admissible hs₁ hs₂ hc₁ hc₂) hC hd).1

#print axioms admissible_smul
#print axioms admissible_add
#print axioms bi_riesz_admissible
#print axioms triangular_bi_riesz_optimal

end TriangularRiesz
