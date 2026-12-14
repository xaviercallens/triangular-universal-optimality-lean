import Triangular.PeriodicRigidity

/-!
# D8a: periodic uniqueness, conditional on the planar periodic packing theorem

`CongruentToA C`: `C` is an isometric image of `A`. `PeriodicMaxPackingUnique` is the classical planar statement
(Thue / Fejes Tóth) written as a `Prop`; it is never declared as an axiom: it is an explicit hypothesis `h_pack`.

`periodic_unique_of_packing` (Faulhuber–Petersen Theorem 1.2(A), Route I, in coset-sum form): a periodic
configuration of covolume `n` with `n` cosets whose normalised Gaussian pair energy equals that of `A` along
`α_k → ∞` is congruent to `A`, given `h_pack`. [Tier L] for the packing statement; the rest is kernel-checked.
-/

namespace TriangularPeriodic

open Filter Topology Real Set
open OAI.AtomicTriangular (A)

/-- `C` is an isometric image of the triangular lattice. -/
def CongruentToA (C : Set Plane) : Prop :=
  ∃ f : Plane → Plane, Isometry f ∧ f '' A = C

/-- Planar periodic circle packing uniqueness (Thue / Fejes Tóth), as a hypothesis-statement:
every periodic density-one configuration with minimum separation `≥ triMinDist` is congruent to `A`. -/
def PeriodicMaxPackingUnique : Prop :=
  ∀ (n : ℕ) [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (v : Fin n → Plane)
    (hv : ∀ i j, v i - v j ∈ Λ → i = j),
    ZLattice.covolume Λ = n →
    (∀ x ∈ (ofZLattice Λ v hv).carrier, ∀ y ∈ (ofZLattice Λ v hv).carrier, x ≠ y → triMinDist ≤ dist x y) →
    CongruentToA (ofZLattice Λ v hv).carrier

/-- Distinct points of the configuration are separated by the minimum pair distance. -/
lemma sep_of_pairDist {n : ℕ} (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ Λ → i = j) {r : ℝ}
    (h : ∀ p : PairIdx Λ v, r ≤ pairDist Λ v p) :
    ∀ x ∈ (ofZLattice Λ v hv).carrier, ∀ y ∈ (ofZLattice Λ v hv).carrier, x ≠ y → r ≤ dist x y := by
  intro x hx y hy hxy
  obtain ⟨i, l, hl, rfl⟩ := (PeriodicConfig.mem_carrier _).1 hx
  obtain ⟨j, m, hm, rfl⟩ := (PeriodicConfig.mem_carrier _).1 hy
  have hl' : l ∈ Λ := hl
  have hm' : m ∈ Λ := hm
  have hne : (v i - v j) + (l - m) ≠ 0 := by
    intro h0; apply hxy
    have : v i + l - (v j + m) = 0 := by rw [← h0]; abel
    exact sub_eq_zero.1 this
  have := h ⟨((i, j), ⟨l - m, Λ.sub_mem hl' hm'⟩), hne⟩
  simp only [pairDist] at this
  rw [dist_eq_norm]
  show r ≤ ‖v i + l - (v j + m)‖
  have e : v i + l - (v j + m) = (v i - v j) + (l - m) := by abel
  rw [e]
  exact this

/-- **Periodic uniqueness, conditional on `h_pack`.** -/
theorem periodic_unique_of_packing (h_pack : PeriodicMaxPackingUnique)
    {n : ℕ} [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ Λ → i = j) (hcov : ZLattice.covolume Λ = n)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (ha1 : ∀ k, 1 ≤ a k)
    (heq : ∀ k, (1 / (n : ℝ)) * ∑' p : PairIdx Λ v, Real.exp (-π * a k * (pairDist Λ v p) ^ 2) =
      ∑' p : PairIdx latticeA zeroV, Real.exp (-π * a k * (pairDist latticeA zeroV p) ^ 2)) :
    CongruentToA (ofZLattice Λ v hv).carrier := by
  obtain ⟨r, hr, hall, hex, hrd⟩ := periodic_minSep_eq Λ v a ha ha1 heq
  refine h_pack n Λ v hv hcov ?_
  have := sep_of_pairDist Λ v hv hall
  simpa [hrd] using this

end TriangularPeriodic

#print axioms TriangularPeriodic.periodic_unique_of_packing
#print axioms TriangularPeriodic.sep_of_pairDist
