import Triangular.PeriodicTriangular

/-!
# D8a: negative control — no periodic configuration is the vacancy lattice `A \ {0}`

Positive control: `periodicA.carrier = A` (`periodicA_carrier`, from `PeriodicTriangular`), restated below.
Negative control: `vacancy_not_periodic`: for every `PeriodicConfig n`, `carrier ≠ A \ {0}`.
-/

namespace TriangularPeriodic

open Set
open OAI.AtomicTriangular (triangularPoint A b)

/-- Positive control (not vacuous): the single-coset configuration has carrier exactly `A`. -/
theorem periodicA_carrier_eq : periodicA.carrier = A := periodicA_carrier

/-- `A` is infinite-in-the-needed-sense: `A \ {0}` is not a finite set. -/
lemma A_diff_zero_infinite : (A \ {0} : Set Plane).Infinite := by
  have hp : triangularPoint (1, 0) ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 0) h
    have hb := b_pos'
    have hbs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
    simp [triangularPoint] at this
    exact hbs.ne' (by simpa using this)
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + 1 : ℕ) : ℝ) • triangularPoint (1, 0))
    ?_ ?_
  · intro a b hab
    have := smul_left_injective ℝ hp hab
    exact_mod_cast Nat.succ_injective (by exact_mod_cast this)
  · intro k
    refine ⟨⟨(((k + 1 : ℕ) : ℤ), 0), ?_⟩, ?_⟩
    · rw [tp_add_smul]; simp
    · simp only [mem_singleton_iff]
      exact smul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) hp

/-- **Negative control.** A periodic configuration is never the triangular lattice with the origin removed. -/
theorem vacancy_not_periodic {n : ℕ} (P : PeriodicConfig n) : P.carrier ≠ A \ {0} := by
  intro h
  have hsub : ∀ x ∈ P.carrier, x ∈ A := fun x hx => (h ▸ hx : x ∈ A \ {0}).1
  -- a nonzero element of the carrier gives a coset representative
  obtain ⟨p, hpA, hp0⟩ := A_diff_zero_infinite.nonempty
  have hpc : p ∈ P.carrier := h ▸ (⟨hpA, hp0⟩ : p ∈ A \ {0})
  obtain ⟨i, m, hm, -⟩ := (P.mem_carrier).1 hpc
  have hvA : P.v i ∈ latticeA := mem_latticeA.2 (hsub _ ((P.mem_carrier).2 ⟨i, 0, P.Λ.zero_mem, by simp⟩))
  have hΛA : ∀ l ∈ P.Λ, l ∈ latticeA := by
    intro l hl
    have h1 : P.v i + l ∈ latticeA := mem_latticeA.2 (hsub _ ((P.mem_carrier).2 ⟨i, l, hl, rfl⟩))
    have := latticeA.sub_mem h1 hvA
    simpa using this
  -- Λ is nontrivial, else the carrier is finite
  have hnt : ∃ l ∈ P.Λ, l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hfin : P.carrier.Finite := by
      refine (Set.finite_range P.v).subset ?_
      intro x hx
      obtain ⟨j, l, hl, rfl⟩ := (P.mem_carrier).1 hx
      rw [hcon l hl, add_zero]; exact ⟨j, rfl⟩
    rw [h] at hfin
    exact A_diff_zero_infinite hfin
  obtain ⟨l, hl, hl0⟩ := hnt
  have hlc : l ∈ P.carrier := h ▸ (⟨mem_latticeA.1 (hΛA l hl), hl0⟩ : l ∈ A \ {0})
  obtain ⟨j, m', hm', hjm⟩ := (P.mem_carrier).1 hlc
  have hvj : P.v j ∈ P.Λ := by
    have : P.v j = l - m' := by rw [hjm]; abel
    rw [this]; exact P.Λ.sub_mem hl hm'
  have h0c : (0 : Plane) ∈ P.carrier :=
    (P.mem_carrier).2 ⟨j, -P.v j, P.Λ.neg_mem hvj, by simp⟩
  have := h ▸ h0c
  exact this.2 rfl

end TriangularPeriodic

#print axioms TriangularPeriodic.vacancy_not_periodic
#print axioms TriangularPeriodic.periodicA_carrier_eq
