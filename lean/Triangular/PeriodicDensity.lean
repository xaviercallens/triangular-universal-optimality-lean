import Triangular.PeriodicTriangular

/-!
# D8 G1: a periodic configuration of covolume `n` with `n` distinct cosets has density one

Upstream definitions (`OAI/Analysis/Triangular/Energy/Basic.lean`, namespace `OAI.TriangularUniversal`,
which opens `Classical`) are **copied verbatim** below under the names `UpLocallyFinite`, `UpDiskPoints`,
`UpDiskCount`, `UpDensityOne`: the bodies are the same text, with `diskPoints`/`diskCount` renamed. They are
copied because the upstream module `OAI.Analysis.Triangular.Energy.Basic` is not prebuilt in this environment.
Upstream's `Plane` is the abbreviation `EuclideanSpace ℝ (Fin 2)`, the same as `TriangularPeriodic.Plane`.

Results (no custom axiom, no `sorry`, no external hypothesis):

* `lattice_count_tendsto`: for a `ℤ`-lattice `L` of the plane,
  `#(L ∩ closedBall 0 R) / (π R²) → 1 / covolume L` (from Mathlib's
  `ZLattice.covolume.tendsto_card_le_div'`).
* `coset_count_tendsto`: the same for a translate `v + L`.
* `periodic_upLocallyFinite`: every `PeriodicConfig` carrier is `UpLocallyFinite`.
* `ofZLattice_upDensityOne`: if `ZLattice.covolume L = n` and the `n` cosets are pairwise distinct, the carrier of
  `ofZLattice L v hv` satisfies upstream's `DensityOne` (copied as `UpDensityOne`).
-/

namespace TriangularPeriodic

open Filter Topology Real Set Metric MeasureTheory Module

/-! ## Verbatim copies of upstream definitions -/

section Upstream
open Classical

/-- Verbatim copy of upstream `OAI.TriangularUniversal.LocallyFinite`. -/
def UpLocallyFinite (C : Set Plane) : Prop :=
  ∀ R : ℝ, (C ∩ Metric.closedBall (0 : Plane) R).Finite

/-- Verbatim copy of upstream `OAI.TriangularUniversal.diskPoints`. -/
noncomputable def UpDiskPoints (C : Set Plane) (R : ℝ) : Finset Plane :=
  if h : (C ∩ Metric.closedBall (0 : Plane) R).Finite then h.toFinset else ∅

/-- Verbatim copy of upstream `OAI.TriangularUniversal.diskCount`. -/
noncomputable def UpDiskCount (C : Set Plane) (R : ℝ) : ℕ := (UpDiskPoints C R).card

/-- Verbatim copy of upstream `OAI.TriangularUniversal.DensityOne`. -/
def UpDensityOne (C : Set Plane) : Prop :=
  Tendsto (fun R : ℝ => (UpDiskCount C R : ℝ) / (Real.pi * R ^ 2))
    atTop (𝓝 1)

lemma upDiskCount_eq {C : Set Plane} {R : ℝ} (h : (C ∩ closedBall (0 : Plane) R).Finite) :
    UpDiskCount C R = (C ∩ closedBall (0 : Plane) R).ncard := by
  unfold UpDiskCount UpDiskPoints
  rw [dite_eq_left_of_eq_true (eq_true h), Set.ncard_eq_toFinset_card _ h]

end Upstream

/-- Every periodic configuration is locally finite in upstream's sense. -/
theorem periodic_upLocallyFinite {n : ℕ} (P : PeriodicConfig n) : UpLocallyFinite P.carrier :=
  fun R => P.locallyFinite R

/-! ## Lattice point counting -/

section Count

variable (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L]

lemma zlattice_ball_finite (R : ℝ) : ((L : Set Plane) ∩ closedBall 0 R).Finite := by
  let P0 : PeriodicConfig 0 := ofZLattice L (fun _ => 0) (fun i => i.elim0)
  exact P0.lattice_ball_finite R

/-- Number of lattice points in the closed disk of radius `R`. -/
noncomputable def latCount (R : ℝ) : ℕ := ((L : Set Plane) ∩ closedBall 0 R).ncard

lemma volume_real_closedBall_one : volume.real (closedBall (0 : Plane) 1) = π := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]

/-- **Lattice point counting** (Mathlib): `#(L ∩ B(0,R)) / (π R²) → 1 / covolume L`. -/
theorem lattice_count_tendsto :
    Tendsto (fun R : ℝ => (latCount L R : ℝ) / (π * R ^ 2)) atTop (𝓝 (1 / ZLattice.covolume L)) := by
  have hset : {x ∈ (univ : Set Plane) | ‖x‖ ^ 2 ≤ 1} = closedBall 0 1 := by
    ext x
    simp
  have h := ZLattice.covolume.tendsto_card_le_div' L (X := (univ : Set Plane))
    (F := fun x : Plane => ‖x‖ ^ 2) (by simp)
    (by
      intro x r hr
      simp [norm_smul, finrank_euclideanSpace, mul_pow, abs_of_nonneg hr])
    (by rw [hset]; exact isBounded_closedBall)
    (by rw [hset]; exact measurableSet_closedBall)
    (by
      rw [hset, frontier_closedBall (0 : Plane) one_ne_zero]
      exact Measure.addHaar_sphere _ _ _)
  rw [hset, volume_real_closedBall_one] at h
  have h2 := (h.comp (tendsto_pow_atTop (two_ne_zero : (2 : ℕ) ≠ 0))).div_const π
  have hlim : π / ZLattice.covolume L / π = 1 / ZLattice.covolume L := by
    field_simp
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [Function.comp_apply]
  have hs : ({x ∈ (univ : Set Plane) | ‖x‖ ^ 2 ≤ R ^ 2} ∩ (L : Set Plane)) =
      (L : Set Plane) ∩ closedBall 0 R := by
    ext x
    simp [sq_le_sq₀ (norm_nonneg x) hR, and_comm]
  rw [hs, Nat.card_coe_set_eq]
  unfold latCount
  rw [div_div, mul_comm (R ^ 2) π]

/-- Shifted radius: `#(L ∩ B(0, R + a)) / (π R²) → 1 / covolume L`. -/
lemma lattice_count_shift_tendsto (a : ℝ) :
    Tendsto (fun R : ℝ => (latCount L (R + a) : ℝ) / (π * R ^ 2)) atTop
      (𝓝 (1 / ZLattice.covolume L)) := by
  have h1 := (lattice_count_tendsto L).comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have h2 : Tendsto (fun R : ℝ => (1 + a / R) ^ 2) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => a / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add this).pow 2
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop |a|] with R hR
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg a) hR
  have hRa : 0 < R + a := by
    have := neg_abs_le a
    linarith
  simp only [Function.comp_apply, id]
  have hpi := Real.pi_pos
  field_simp

/-- **Counting a translate of a lattice**: `#((v + L) ∩ B(0,R)) / (π R²) → 1 / covolume L`. -/
theorem coset_count_tendsto (v : Plane) :
    Tendsto (fun R : ℝ =>
      ((((fun l : Plane => v + l) '' (L : Set Plane)) ∩ closedBall 0 R).ncard : ℝ) / (π * R ^ 2))
      atTop (𝓝 (1 / ZLattice.covolume L)) := by
  set a := ‖v‖
  -- the coset count equals a count of lattice points in a shifted disk
  have himg : ∀ R : ℝ, ((fun l : Plane => v + l) '' (L : Set Plane)) ∩ closedBall 0 R =
      (fun l : Plane => v + l) '' ((L : Set Plane) ∩ {l | ‖v + l‖ ≤ R}) := by
    intro R
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, hx⟩; exact ⟨l, ⟨hl, hx⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hx⟩, rfl⟩; exact ⟨⟨l, hl, rfl⟩, hx⟩
  have hcard : ∀ R : ℝ, (((fun l : Plane => v + l) '' (L : Set Plane)) ∩ closedBall 0 R).ncard =
      ((L : Set Plane) ∩ {l | ‖v + l‖ ≤ R}).ncard := by
    intro R
    rw [himg R, Set.ncard_image_of_injective _ (add_right_injective v)]
  have hlo : ∀ R : ℝ, latCount L (R + -a) ≤ ((L : Set Plane) ∩ {l | ‖v + l‖ ≤ R}).ncard := by
    intro R
    unfold latCount
    refine Set.ncard_le_ncard ?_ ?_
    · rintro l ⟨hl, hb⟩
      refine ⟨hl, ?_⟩
      simp only [mem_closedBall, dist_zero_right] at hb
      simp only [Set.mem_ofPred_eq]
      have := norm_add_le v l
      linarith
    · refine (zlattice_ball_finite L (R + a)).subset ?_
      rintro l ⟨hl, hb⟩
      refine ⟨hl, ?_⟩
      simp only [Set.mem_ofPred_eq] at hb
      simp only [mem_closedBall, dist_zero_right]
      have : ‖l‖ ≤ ‖v + l‖ + ‖v‖ := by
        calc ‖l‖ = ‖(v + l) - v‖ := by simp
          _ ≤ ‖v + l‖ + ‖v‖ := norm_sub_le _ _
      linarith
  have hhi : ∀ R : ℝ, ((L : Set Plane) ∩ {l | ‖v + l‖ ≤ R}).ncard ≤ latCount L (R + a) := by
    intro R
    unfold latCount
    refine Set.ncard_le_ncard ?_ (zlattice_ball_finite L (R + a))
    rintro l ⟨hl, hb⟩
    refine ⟨hl, ?_⟩
    simp only [Set.mem_ofPred_eq] at hb
    simp only [mem_closedBall, dist_zero_right]
    have : ‖l‖ ≤ ‖v + l‖ + ‖v‖ := by
      calc ‖l‖ = ‖(v + l) - v‖ := by simp
        _ ≤ ‖v + l‖ + ‖v‖ := norm_sub_le _ _
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (lattice_count_shift_tendsto L (-a))
    (lattice_count_shift_tendsto L a) ?_ ?_
  · intro R
    simp only [hcard R]
    have hd : (0 : ℝ) ≤ π * R ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo R) hd
  · intro R
    simp only [hcard R]
    have hd : (0 : ℝ) ≤ π * R ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi R) hd

end Count

/-! ## Density one -/

/-- **Density one.** A periodic configuration built from a `ℤ`-lattice `L` of covolume `n` and `n` pairwise
distinct cosets has density one in upstream's sense (`DensityOne`, copied verbatim as `UpDensityOne`). -/
theorem ofZLattice_upDensityOne {n : ℕ} (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ L → i = j) (hcov : ZLattice.covolume L = n) :
    UpDensityOne (ofZLattice L v hv).carrier := by
  set S : Fin n → ℝ → Set Plane := fun i R =>
    ((fun l : Plane => v i + l) '' (L : Set Plane)) ∩ closedBall 0 R with hS
  have hcar : ∀ R : ℝ, (ofZLattice L v hv).carrier ∩ closedBall 0 R = ⋃ i, S i R := by
    intro R
    simp only [PeriodicConfig.carrier, hS, Set.iUnion_inter]
    rfl
  have hfin : ∀ i R, (S i R).Finite := fun i R =>
    (ofZLattice L v hv).coset_ball_finite (v i) R
  have hdisj : ∀ R, Pairwise (fun i j => Disjoint (S i R) (S j R)) := by
    intro R i j hij
    rw [Set.disjoint_left]
    rintro x ⟨⟨l, hl, rfl⟩, _⟩ ⟨⟨m, hm, hx⟩, _⟩
    apply hij
    apply hv
    have hx' : v j + m = v i + l := hx
    have : v i - v j = m - l := by
      rw [sub_eq_sub_iff_add_eq_add, ← hx', add_comm]
    rw [this]
    exact L.sub_mem hm hl
  have hcount : ∀ R : ℝ, (UpDiskCount (ofZLattice L v hv).carrier R : ℝ) =
      ∑ i, ((S i R).ncard : ℝ) := by
    intro R
    rw [upDiskCount_eq ((ofZLattice L v hv).locallyFinite R), hcar R,
      Set.ncard_iUnion_of_finite (fun i => hfin i R) (hdisj R), finsum_eq_sum_of_fintype]
    push_cast
    rfl
  have hpos := ZLattice.covolume_pos L volume
  have hlim : ∑ _i : Fin n, 1 / ZLattice.covolume L = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcov]
    have : (n : ℝ) ≠ 0 := by rw [← hcov]; exact hpos.ne'
    field_simp
  unfold UpDensityOne
  rw [← hlim]
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin n))
    (fun i _ => coset_count_tendsto L (v i))
  refine hsum.congr' (Eventually.of_forall fun R => ?_)
  show _ = (UpDiskCount (ofZLattice L v hv).carrier R : ℝ) / (π * R ^ 2)
  rw [hcount R, Finset.sum_div]

/-- The same carrier is locally finite in upstream's sense. -/
theorem ofZLattice_upLocallyFinite {n : ℕ} (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ L → i = j) :
    UpLocallyFinite (ofZLattice L v hv).carrier :=
  periodic_upLocallyFinite _

end TriangularPeriodic

#print axioms TriangularPeriodic.lattice_count_tendsto
#print axioms TriangularPeriodic.coset_count_tendsto
#print axioms TriangularPeriodic.ofZLattice_upDensityOne
#print axioms TriangularPeriodic.ofZLattice_upLocallyFinite
