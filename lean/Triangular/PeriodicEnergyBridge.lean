import Triangular.PeriodicDensity
import Triangular.PeriodicRigidity

/-!
# D8 G4: upstream's lower energy of a periodic configuration equals the coset sum (Gaussian potentials)

Upstream definitions (`OAI/Analysis/Triangular/Energy/Basic.lean`, lines 30-37, and `Energy/Gaussian.lean`, line 17;
namespace `OAI.TriangularUniversal`, which opens `Classical`) are **copied verbatim** below as `UpDiskEnergy`,
`UpEnergy`, `UpGaussPot`: same bodies, with `diskPoints`/`diskCount` renamed to the verbatim copies
`UpDiskPoints`/`UpDiskCount` of `PeriodicDensity.lean`. They are copied because the upstream energy modules are not
prebuilt in this environment.

Main result (`upEnergy_gauss_eq`): for a `ℤ`-lattice `L` of the plane with `ZLattice.covolume L = n`, translations
`v : Fin n → Plane` with pairwise distinct cosets, and `α > 0`,
`UpEnergy (UpGaussPot α) (ofZLattice L v hv).carrier = ofReal ((1/n) · ∑' p : PairIdx L v, exp(-π α pairDist²))`.
The disk energy actually converges (so the `liminf` is a limit); the boundary effect of the disk centred at `0` is
controlled by a Gaussian tail (sandwich argument, see `tendsto_ER`).

Also: `covolume_latticeA` (`ZLattice.covolume latticeA = 1`), and the corollary `periodic_minSep_eq_of_upEnergy`:
if `UpEnergy (UpGaussPot (a k))` of the periodic carrier equals that of upstream's `A` along `a k → ∞`
(`a k ≥ 1`), the hypothesis `heq` of `periodic_minSep_eq` holds, so the minimum separation is `triMinDist`.
No custom axiom, no `sorry`, no external hypothesis.
-/

namespace TriangularPeriodic

open Filter Topology Real Set Metric MeasureTheory Module
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ## Verbatim copies of upstream definitions -/

section Upstream
open Classical

/-- Verbatim copy of upstream `OAI.TriangularUniversal.diskEnergy` (`diskPoints`, `diskCount` renamed to their
verbatim copies `UpDiskPoints`, `UpDiskCount`). -/
noncomputable def UpDiskEnergy (g : ℝ → ℝ) (C : Set Plane) (R : ℝ) : ℝ≥0∞ :=
  (UpDiskCount C R : ℝ≥0∞)⁻¹ *
    ∑ x ∈ UpDiskPoints C R, ∑ y ∈ (UpDiskPoints C R).erase x,
      ENNReal.ofReal (g (‖x - y‖ ^ 2))

/-- Verbatim copy of upstream `OAI.TriangularUniversal.energy` (`diskEnergy` renamed `UpDiskEnergy`). -/
noncomputable def UpEnergy (g : ℝ → ℝ) (C : Set Plane) : ℝ≥0∞ :=
  Filter.liminf (UpDiskEnergy g C) atTop

/-- Verbatim copy of upstream `OAI.TriangularUniversal.gaussPot` (`Energy/Gaussian.lean`). -/
noncomputable def UpGaussPot (α : ℝ) (s : ℝ) : ℝ := Real.exp (-Real.pi*α*s)

end Upstream

/-! ## Parametrisation of the carrier by `Fin n × L` -/

section Param

variable {n : ℕ} (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L] (v : Fin n → Plane)

/-- The point `v i + l`. -/
def eP (a : Fin n × L) : Plane := v a.1 + (a.2 : Plane)

lemma eP_injective (hv : ∀ i j, v i - v j ∈ L → i = j) : Function.Injective (eP L v) := by
  rintro ⟨i, l⟩ ⟨j, m⟩ h
  simp only [eP] at h
  have hij : i = j := hv i j (by
    have : v i - v j = (m : Plane) - l := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    rw [this]; exact L.sub_mem m.2 l.2)
  subst hij
  have : (l : Plane) = m := add_left_cancel h
  simp [Subtype.ext this]

/-- Gaussian weight with the zero displacement removed. -/
noncomputable def gaussG (α : ℝ) (w : Plane) : ℝ := if w = 0 then 0 else Real.exp (-π * α * ‖w‖ ^ 2)

lemma gaussG_nonneg (α : ℝ) (w : Plane) : 0 ≤ gaussG α w := by
  unfold gaussG; split_ifs <;> positivity

lemma Qset_finite (R : ℝ) : {a : Fin n × L | ‖eP L v a‖ ≤ R}.Finite := by
  set M : ℝ := ∑ i, ‖v i‖
  have hM : ∀ i, ‖v i‖ ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  refine ((Set.finite_univ (α := Fin n)).prod (lattice_norm_le_finite L (R + M))).subset ?_
  rintro ⟨i, l⟩ hl
  refine ⟨Set.mem_univ _, ?_⟩
  have h1 : ‖v i + (l : Plane)‖ ≤ R := hl
  have h2 : ‖(l : Plane)‖ ≤ ‖v i + (l : Plane)‖ + ‖v i‖ := by
    calc ‖(l : Plane)‖ = ‖(v i + (l : Plane)) - v i‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  show ‖(l : Plane)‖ ≤ R + M
  linarith [hM i]

/-- The indices of the points of the closed disk of radius `R`. -/
noncomputable def Q (R : ℝ) : Finset (Fin n × L) := (Qset_finite L v R).toFinset

lemma mem_Q {R : ℝ} {a : Fin n × L} : a ∈ Q L v R ↔ ‖eP L v a‖ ≤ R := by
  simp [Q]

lemma diskPoints_eq (hv : ∀ i j, v i - v j ∈ L → i = j) (R : ℝ) :
    UpDiskPoints (ofZLattice L v hv).carrier R = (Q L v R).image (eP L v) := by
  classical
  unfold UpDiskPoints
  rw [dite_eq_left_of_eq_true (eq_true ((ofZLattice L v hv).locallyFinite R))]
  ext x
  simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, mem_closedBall, dist_zero_right,
    Finset.mem_image, mem_Q, PeriodicConfig.mem_carrier]
  constructor
  · rintro ⟨⟨i, l, hl, rfl⟩, hR⟩
    exact ⟨(i, ⟨l, hl⟩), hR, rfl⟩
  · rintro ⟨⟨i, l⟩, hR, rfl⟩
    exact ⟨⟨i, l, l.2, rfl⟩, hR⟩

/-- Count of the `i`-th coset in the disk. -/
noncomputable def cnt (i : Fin n) (R : ℝ) : ℕ := ((Q L v R).filter (fun a => a.1 = i)).card

lemma cnt_eq (i : Fin n) (R : ℝ) :
    cnt L v i R = (((fun l : Plane => v i + l) '' (L : Set Plane)) ∩ closedBall 0 R).ncard := by
  have hset : ((fun l : Plane => v i + l) '' (L : Set Plane)) ∩ closedBall 0 R =
      (eP L v) '' ↑((Q L v R).filter (fun a => a.1 = i)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, mem_closedBall, dist_zero_right, Finset.coe_filter,
      Set.mem_ofPred_eq, mem_Q, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, hR⟩
      exact ⟨(i, ⟨l, hl⟩), ⟨hR, rfl⟩, rfl⟩
    · rintro ⟨⟨j, l⟩, ⟨hR, hj⟩, rfl⟩
      simp only at hj
      subst hj
      exact ⟨⟨l, l.2, rfl⟩, hR⟩
  rw [hset, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  · rfl
  rintro ⟨j, l⟩ hl ⟨k, m⟩ hm h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl hm
  simp only [eP] at h
  obtain rfl : j = i := hl.2
  obtain rfl : k = j := hm.2
  have : (l : Plane) = m := add_left_cancel h
  simp [Subtype.ext this]

lemma card_Q_eq (R : ℝ) : (Q L v R).card = ∑ i, cnt L v i R :=
  Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)

lemma sum_fst (R : ℝ) (φ : Fin n → ℝ) : ∑ a ∈ Q L v R, φ a.1 = ∑ i, (cnt L v i R : ℝ) * φ i := by
  rw [← Finset.sum_fiberwise' (Q L v R) Prod.fst φ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Inner sum of the disk energy, over all indices of the disk (the zero displacement has weight `0`). -/
noncomputable def innerS (α R : ℝ) (a : Fin n × L) : ℝ := ∑ b ∈ Q L v R, gaussG α (eP L v a - eP L v b)

lemma innerS_nonneg (α R : ℝ) (a : Fin n × L) : 0 ≤ innerS L v α R a :=
  Finset.sum_nonneg (fun _ _ => gaussG_nonneg _ _)

/-- Real-valued disk energy. -/
noncomputable def ER (α R : ℝ) : ℝ := ((Q L v R).card : ℝ)⁻¹ * ∑ a ∈ Q L v R, innerS L v α R a

/-- Upstream's disk energy of the periodic carrier is `ofReal` of the real disk energy. -/
lemma diskEnergy_eq (hv : ∀ i j, v i - v j ∈ L → i = j) (α R : ℝ) (hN : (Q L v R).Nonempty) :
    UpDiskEnergy (UpGaussPot α) (ofZLattice L v hv).carrier R = ENNReal.ofReal (ER L v α R) := by
  classical
  have hinj := eP_injective L v hv
  unfold UpDiskEnergy UpDiskCount
  rw [diskPoints_eq L v hv R, Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun a _ b _ h => hinj h)]
  have hin : ∀ a ∈ Q L v R, ∑ y ∈ ((Q L v R).image (eP L v)).erase (eP L v a),
      ENNReal.ofReal (UpGaussPot α (‖eP L v a - y‖ ^ 2)) = ENNReal.ofReal (innerS L v α R a) := by
    intro a _
    rw [innerS, ENNReal.ofReal_sum_of_nonneg (fun b _ => gaussG_nonneg α _),
      ← Finset.image_erase hinj, Finset.sum_image (fun b _ c _ h => hinj h)]
    calc ∑ b ∈ (Q L v R).erase a, ENNReal.ofReal (UpGaussPot α (‖eP L v a - eP L v b‖ ^ 2))
        = ∑ b ∈ (Q L v R).erase a, ENNReal.ofReal (gaussG α (eP L v a - eP L v b)) := by
          refine Finset.sum_congr rfl (fun b hb => ?_)
          have hab : eP L v a - eP L v b ≠ 0 :=
            sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hb) (hinj h).symm)
          simp [gaussG, hab, UpGaussPot]
      _ = ∑ b ∈ Q L v R, ENNReal.ofReal (gaussG α (eP L v a - eP L v b)) :=
          Finset.sum_erase _ (by simp [gaussG])
  rw [Finset.sum_congr rfl hin, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => innerS_nonneg L v α R a), ER,
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN.card_pos), ENNReal.ofReal_natCast]

/-! ### Re-indexing around a point -/

/-- `b ↦ (b.1, a.2 - b.2)`. -/
def swapE (a : Fin n × L) : Fin n × L ≃ Fin n × L where
  toFun b := (b.1, a.2 - b.2)
  invFun b := (b.1, a.2 - b.2)
  left_inv b := by simp
  right_inv b := by simp

lemma eP_sub (a b : Fin n × L) :
    eP L v a - eP L v b = v a.1 - v (swapE L a b).1 + ((swapE L a b).2 : Plane) := by
  simp only [swapE, Equiv.coe_fn_mk, eP, Submodule.coe_sub]
  abel

/-- Gaussian weight of the displacement `v i - v k.1 + k.2`. -/
noncomputable def Kf (α : ℝ) (i : Fin n) (k : Fin n × L) : ℝ := gaussG α (v i - v k.1 + (k.2 : Plane))

/-- The full sum over the coset `i`. -/
noncomputable def Sf (α : ℝ) (i : Fin n) : ℝ := ∑' k, Kf L v α i k

/-- Tail of the coset-`i` sum beyond distance `ρ`. -/
noncomputable def Tf (α : ℝ) (i : Fin n) (ρ : ℝ) : ℝ :=
  ∑' k, if ρ < ‖v i - v k.1 + (k.2 : Plane)‖ then Kf L v α i k else 0

variable {L v}

section Summ

variable {α : ℝ} (hs : Summable fun p : (Fin n × Fin n) × L =>
  Real.exp (-π * α * ‖(v p.1.1 - v p.1.2) + (p.2 : Plane)‖ ^ 2))
include hs

lemma Kf_summable (i : Fin n) : Summable (Kf L v α i) := by
  have hinj : Function.Injective (fun k : Fin n × L => ((i, k.1), k.2)) := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h
    rfl
  refine Summable.of_nonneg_of_le (fun k => gaussG_nonneg _ _) (fun k => ?_) (hs.comp_injective hinj)
  show gaussG α _ ≤ Real.exp _
  unfold gaussG
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma Tf_summand_summable (i : Fin n) (ρ : ℝ) :
    Summable fun k : Fin n × L => if ρ < ‖v i - v k.1 + (k.2 : Plane)‖ then Kf L v α i k else 0 := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (Kf_summable hs i)
  · split_ifs
    · exact gaussG_nonneg _ _
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact gaussG_nonneg _ _

lemma innerS_le (R : ℝ) (a : Fin n × L) : innerS L v α R a ≤ Sf L v α a.1 := by
  have hsum : Summable (fun b => Kf L v α a.1 (swapE L a b)) :=
    (Kf_summable hs a.1).comp_injective (swapE L a).injective
  have h1 : innerS L v α R a = ∑ b ∈ Q L v R, Kf L v α a.1 (swapE L a b) :=
    Finset.sum_congr rfl (fun b _ => by rw [Kf, eP_sub])
  rw [h1, Sf, ← (swapE L a).tsum_eq (Kf L v α a.1)]
  exact hsum.sum_le_tsum _ (fun b _ => gaussG_nonneg _ _)

lemma innerS_ge (R ρ : ℝ) (a : Fin n × L) (ha : ‖eP L v a‖ + ρ ≤ R) :
    Sf L v α a.1 - Tf L v α a.1 ρ ≤ innerS L v α R a := by
  set f : Fin n × L → ℝ := fun b => Kf L v α a.1 (swapE L a b) with hfdef
  set ft : Fin n × L → ℝ := fun b => if ρ < ‖v a.1 - v (swapE L a b).1 + ((swapE L a b).2 : Plane)‖
    then Kf L v α a.1 (swapE L a b) else 0 with hftdef
  have hf : Summable f := (Kf_summable hs a.1).comp_injective (swapE L a).injective
  have hft : Summable ft := (Tf_summand_summable hs a.1 ρ).comp_injective (swapE L a).injective
  have h1 : Sf L v α a.1 = ∑ b ∈ Q L v R, f b + ∑' b : ↑((Q L v R : Set (Fin n × L))ᶜ), f b := by
    rw [hf.sum_add_tsum_compl, Sf, ← (swapE L a).tsum_eq (Kf L v α a.1)]
  have h2 : Tf L v α a.1 ρ = ∑ b ∈ Q L v R, ft b + ∑' b : ↑((Q L v R : Set (Fin n × L))ᶜ), ft b := by
    rw [hft.sum_add_tsum_compl, Tf, ← (swapE L a).tsum_eq
      (fun k : Fin n × L => if ρ < ‖v a.1 - v k.1 + (k.2 : Plane)‖ then Kf L v α a.1 k else 0)]
  have h3 : ∑' b : ↑((Q L v R : Set (Fin n × L))ᶜ), f b = ∑' b : ↑((Q L v R : Set (Fin n × L))ᶜ), ft b := by
    refine tsum_congr (fun b => ?_)
    have hb : (b : Fin n × L) ∉ Q L v R := b.2
    rw [mem_Q] at hb
    push Not at hb
    have hlt : ρ < ‖v a.1 - v (swapE L a b).1 + ((swapE L a b).2 : Plane)‖ := by
      rw [← eP_sub]
      have := norm_sub_norm_le (eP L v b) (eP L v a)
      rw [norm_sub_rev] at this
      linarith
    simp only [hftdef, hfdef, ite_eq_left_iff.2 (fun h => absurd hlt h)]
  have h4 : 0 ≤ ∑ b ∈ Q L v R, ft b := Finset.sum_nonneg (fun b _ => by
    simp only [hftdef]; split_ifs
    · exact gaussG_nonneg _ _
    · exact le_rfl)
  have h5 : innerS L v α R a = ∑ b ∈ Q L v R, f b :=
    Finset.sum_congr rfl (fun b _ => by simp only [hfdef, Kf]; rw [eP_sub])
  linarith

lemma ER_le (R : ℝ) :
    ER L v α R ≤ (∑ i, (cnt L v i R : ℝ) * Sf L v α i) / (∑ i, (cnt L v i R : ℝ)) := by
  rw [ER, div_eq_inv_mul, ← sum_fst, card_Q_eq, Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => innerS_le hs R a))
    (inv_nonneg.2 (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))

lemma ER_ge (R ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∑ i, (cnt L v i (R - ρ) : ℝ) * (Sf L v α i - Tf L v α i ρ)) / (∑ i, (cnt L v i R : ℝ)) ≤
      ER L v α R := by
  rw [ER, div_eq_inv_mul, ← sum_fst, card_Q_eq, Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
  calc ∑ a ∈ Q L v (R - ρ), (Sf L v α a.1 - Tf L v α a.1 ρ)
      ≤ ∑ a ∈ Q L v (R - ρ), innerS L v α R a :=
        Finset.sum_le_sum (fun a ha => innerS_ge hs R ρ a (by rw [mem_Q] at ha; linarith))
    _ ≤ ∑ a ∈ Q L v R, innerS L v α R a :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha => by rw [mem_Q] at ha ⊢; linarith)
          (fun a _ _ => innerS_nonneg L v α R a)

lemma Tf_tendsto (i : Fin n) : Tendsto (fun ρ => Tf L v α i ρ) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun ρ (k : Fin n × L) => if ρ < ‖v i - v k.1 + (k.2 : Plane)‖ then Kf L v α i k else 0)
    (g := fun _ => (0 : ℝ)) (Kf_summable hs i)
    (fun k => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖v i - v k.1 + (k.2 : Plane)‖] with ρ hρ
      rw [ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hρ))])
    (Eventually.of_forall fun ρ k => by
      rw [Real.norm_eq_abs]
      split_ifs
      · exact (abs_of_nonneg (gaussG_nonneg _ _)).le
      · rw [abs_zero]; exact gaussG_nonneg _ _)
  simpa [Tf] using h

end Summ

end Param

/-! ## Limits -/

lemma tendsto_shift {f : ℝ → ℝ} {c : ℝ} (h : Tendsto (fun R => f R / (π * R ^ 2)) atTop (𝓝 c)) (a : ℝ) :
    Tendsto (fun R => f (R + a) / (π * R ^ 2)) atTop (𝓝 c) := by
  have h1 := h.comp (tendsto_atTop_add_const_right atTop a tendsto_id)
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

lemma ratio_tendsto {n : ℕ} (hn : (n : ℝ) ≠ 0) (c d : Fin n → ℝ → ℝ) (w : Fin n → ℝ)
    (hc : ∀ i, Tendsto (fun R => c i R / (π * R ^ 2)) atTop (𝓝 (1 / n)))
    (hd : ∀ i, Tendsto (fun R => d i R / (π * R ^ 2)) atTop (𝓝 (1 / n))) :
    Tendsto (fun R => (∑ i, c i R * w i) / ∑ i, d i R) atTop (𝓝 ((1 / n) * ∑ i, w i)) := by
  have hnum : Tendsto (fun R => ∑ i, c i R / (π * R ^ 2) * w i) atTop (𝓝 (∑ i, 1 / (n : ℝ) * w i)) :=
    tendsto_finsetSum _ (fun i _ => (hc i).mul_const (w i))
  have hden : Tendsto (fun R => ∑ i, d i R / (π * R ^ 2)) atTop (𝓝 (∑ _i : Fin n, 1 / (n : ℝ))) :=
    tendsto_finsetSum _ (fun i _ => hd i)
  have h1 : ∑ _i : Fin n, 1 / (n : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h1] at hden
  have h := hnum.div hden one_ne_zero
  rw [div_one, ← Finset.mul_sum] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hD : π * R ^ 2 ≠ 0 := by positivity
  have e1 : ∑ i, c i R / (π * R ^ 2) * w i = (∑ i, c i R * w i) / (π * R ^ 2) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ i, d i R / (π * R ^ 2) = (∑ i, d i R) / (π * R ^ 2) := (Finset.sum_div _ _ _).symm
  show (∑ i, c i R / (π * R ^ 2) * w i) / (∑ i, d i R / (π * R ^ 2)) = _
  rw [e1, e2, div_div_div_cancel_right₀ hD]

section Main

variable {n : ℕ} (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L] (v : Fin n → Plane)

lemma cnt_tendsto (hcov : ZLattice.covolume L = n) (i : Fin n) :
    Tendsto (fun R => (cnt L v i R : ℝ) / (π * R ^ 2)) atTop (𝓝 (1 / n)) := by
  have h := coset_count_tendsto L (v i)
  rw [hcov] at h
  refine h.congr (fun R => ?_)
  rw [cnt_eq]

/-- **The real disk energy converges** to the normalised coset sum (sandwich with a Gaussian tail). -/
theorem tendsto_ER (hcov : ZLattice.covolume L = n) {α : ℝ}
    (hs : Summable fun p : (Fin n × Fin n) × L =>
      Real.exp (-π * α * ‖(v p.1.1 - v p.1.2) + (p.2 : Plane)‖ ^ 2)) :
    Tendsto (ER L v α) atTop (𝓝 ((1 / (n : ℝ)) * ∑ i, Sf L v α i)) := by
  have hn : (n : ℝ) ≠ 0 := by rw [← hcov]; exact (ZLattice.covolume_pos L volume).ne'
  have hc := cnt_tendsto L v hcov
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have htail : Tendsto (fun ρ => (1 / (n : ℝ)) * ∑ i, (Sf L v α i - Tf L v α i ρ)) atTop
        (𝓝 ((1 / (n : ℝ)) * ∑ i, Sf L v α i)) := by
      have : Tendsto (fun ρ => ∑ i, (Sf L v α i - Tf L v α i ρ)) atTop (𝓝 (∑ i, (Sf L v α i - 0))) :=
        tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.sub (Tf_tendsto hs i))
      simp only [sub_zero] at this
      exact this.const_mul _
    obtain ⟨ρ, hρb, hρ0⟩ := ((htail.eventually (lt_mem_nhds hb)).and (eventually_ge_atTop 0)).exists
    have hlow := ratio_tendsto hn (fun i R => (cnt L v i (R - ρ) : ℝ)) (fun i R => (cnt L v i R : ℝ))
      (fun i => Sf L v α i - Tf L v α i ρ) (fun i => by
        have := tendsto_shift (f := fun R => (cnt L v i R : ℝ)) (hc i) (-ρ)
        simpa only [sub_eq_add_neg] using this) hc
    filter_upwards [hlow.eventually (lt_mem_nhds hρb)] with R hR
    exact lt_of_lt_of_le hR (ER_ge hs R ρ hρ0)
  · have hup := ratio_tendsto hn (fun i R => (cnt L v i R : ℝ)) (fun i R => (cnt L v i R : ℝ))
      (Sf L v α) hc hc
    filter_upwards [hup.eventually (gt_mem_nhds hb)] with R hR
    exact lt_of_le_of_lt (ER_le hs R) hR

/-- The sum over nonzero pair displacements is the sum of the coset sums. -/
lemma tsum_pairIdx_eq {α : ℝ}
    (hs : Summable fun p : (Fin n × Fin n) × L =>
      Real.exp (-π * α * ‖(v p.1.1 - v p.1.2) + (p.2 : Plane)‖ ^ 2)) :
    ∑' p : PairIdx L v, Real.exp (-π * α * (pairDist L v p) ^ 2) = ∑ i, Sf L v α i := by
  set F : (Fin n × Fin n) × L → ℝ := fun p => gaussG α (v p.1.1 - v p.1.2 + (p.2 : Plane)) with hF
  have hFs : Summable F := Summable.of_nonneg_of_le (fun p => gaussG_nonneg _ _) (fun p => by
      simp only [hF, gaussG]
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl) hs
  have step1 : ∑' p : PairIdx L v, Real.exp (-π * α * (pairDist L v p) ^ 2) = ∑' p, F p := by
    have := tsum_subtype {p : (Fin n × Fin n) × L | v p.1.1 - v p.1.2 + (p.2 : Plane) ≠ 0}
      (fun p => Real.exp (-π * α * ‖v p.1.1 - v p.1.2 + (p.2 : Plane)‖ ^ 2))
    refine this.trans (tsum_congr (fun p => ?_))
    by_cases hp : v p.1.1 - v p.1.2 + (p.2 : Plane) = 0
    · simp [hF, gaussG, hp]
    · simp [hF, gaussG, hp]
  let e := Equiv.prodAssoc (Fin n) (Fin n) L
  have step2 : ∑' p, F p = ∑' q, F (e.symm q) := (e.symm.tsum_eq F).symm
  have hG : Summable (fun q => F (e.symm q)) := hFs.comp_injective e.symm.injective
  rw [step1, step2, hG.tsum_prod' (fun i => Kf_summable hs i), tsum_fintype]
  rfl

/-- Bridge, assuming summability of the Gaussian pair weights. -/
theorem upEnergy_gauss_eq_of_summable (hv : ∀ i j, v i - v j ∈ L → i = j)
    (hcov : ZLattice.covolume L = n) {α : ℝ}
    (hs : Summable fun p : (Fin n × Fin n) × L =>
      Real.exp (-π * α * ‖(v p.1.1 - v p.1.2) + (p.2 : Plane)‖ ^ 2)) :
    UpEnergy (UpGaussPot α) (ofZLattice L v hv).carrier =
      ENNReal.ofReal ((1 / (n : ℝ)) * ∑' p : PairIdx L v, Real.exp (-π * α * (pairDist L v p) ^ 2)) := by
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by rw [← hcov]; exact ZLattice.covolume_pos L volume
    exact_mod_cast this
  let a0 : Fin n × L := (⟨0, hn⟩, 0)
  have hev : ∀ᶠ R in atTop, ENNReal.ofReal (ER L v α R) =
      UpDiskEnergy (UpGaussPot α) (ofZLattice L v hv).carrier R := by
    filter_upwards [eventually_ge_atTop ‖v a0.1‖] with R hR
    refine (diskEnergy_eq L v hv α R ⟨a0, ?_⟩).symm
    rw [mem_Q]
    simpa [eP, a0] using hR
  have hlim := (ENNReal.tendsto_ofReal (tendsto_ER L v hcov hs)).congr' hev
  unfold UpEnergy
  rw [hlim.liminf_eq, tsum_pairIdx_eq L v hs]

end Main

/-! ## Summability for every `α > 0` -/

section Summability

variable (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L]

theorem summable_gauss_coset_alpha {α : ℝ} (hα : 0 < α) (c : Plane) :
    Summable fun l : L => Real.exp (-π * α * ‖c + (l : Plane)‖ ^ 2) := by
  have hrank : (-6 : ℝ) < -Module.finrank ℤ L := by
    rw [ZLattice.rank ℝ L]; simp [finrank_euclideanSpace]; norm_num
  have hS := (ZLattice.summable_norm_rpow L (-6) hrank).mul_left
    (384 / π ^ 3 * (Real.sqrt α) ^ (-6 : ℝ))
  refine Summable.of_norm_bounded_eventually hS ?_
  have hfin : {l : L | ‖(l : Plane)‖ ≤ 2 * ‖c‖ + 1}.Finite := lattice_norm_le_finite L _
  filter_upwards [hfin.compl_mem_cofinite] with l hl
  have hl' : 2 * ‖c‖ + 1 < ‖(l : Plane)‖ := by simpa using hl
  have hlpos : 0 < ‖(l : Plane)‖ := by linarith [norm_nonneg c]
  have hge : ‖(l : Plane)‖ / 2 ≤ ‖c + (l : Plane)‖ := by
    have := norm_sub_norm_le (l : Plane) (-c)
    have h2 : ‖(l : Plane) - -c‖ = ‖c + (l : Plane)‖ := by rw [sub_neg_eq_add, add_comm]
    rw [h2, norm_neg] at this
    linarith
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnl : ‖l‖ = ‖(l : Plane)‖ := rfl
  calc Real.exp (-π * α * ‖c + (l : Plane)‖ ^ 2)
      ≤ Real.exp (-π * (Real.sqrt α * ‖(l : Plane)‖) ^ 2 / 4) := by
        apply Real.exp_le_exp.2
        have : (‖(l : Plane)‖ / 2) ^ 2 ≤ ‖c + (l : Plane)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
        rw [mul_pow, hsq]
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left this (mul_nonneg Real.pi_pos.le hα.le)]
    _ ≤ (384 / π ^ 3) * (Real.sqrt α * ‖(l : Plane)‖) ^ (-6 : ℝ) := exp_neg_quarter_le (by positivity)
    _ = _ := by rw [Real.mul_rpow hsa.le (norm_nonneg _), hnl]; ring

theorem summable_gauss_pairs_alpha {α : ℝ} (hα : 0 < α) {n : ℕ} (v : Fin n → Plane) :
    Summable fun p : (Fin n × Fin n) × L =>
      Real.exp (-π * α * ‖(v p.1.1 - v p.1.2) + (p.2 : Plane)‖ ^ 2) := by
  rw [summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)]
  exact ⟨fun x => summable_gauss_coset_alpha L hα (v x.1 - v x.2), Summable.of_finite⟩

end Summability

/-- **G4 bridge.** For a `ℤ`-lattice `L` of covolume `n`, `n` pairwise distinct cosets and every `α > 0`, upstream's
lower energy (`energy`, a `liminf` over disks centred at `0`) of the periodic carrier for the Gaussian potential
equals the normalised coset sum. -/
theorem upEnergy_gauss_eq {n : ℕ} (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ L → i = j) (hcov : ZLattice.covolume L = n)
    {α : ℝ} (hα : 0 < α) :
    UpEnergy (UpGaussPot α) (ofZLattice L v hv).carrier =
      ENNReal.ofReal ((1 / (n : ℝ)) * ∑' p : PairIdx L v, Real.exp (-π * α * (pairDist L v p) ^ 2)) :=
  upEnergy_gauss_eq_of_summable L v hv hcov (summable_gauss_pairs_alpha L hα v)

/-! ## Corollary: equal upstream energies along `α_k → ∞` force the minimum separation of `A` -/

section Corollary

open OAI.AtomicTriangular (triangularPoint A b)

/-- The triangular lattice `A` has covolume `1` (density one). -/
theorem covolume_latticeA : ZLattice.covolume latticeA = 1 := by
  classical
  let OB := EuclideanSpace.basisFun (Fin 2) ℝ
  let bZ : Module.Basis (Fin 2) ℤ latticeA := basisA.restrictScalars ℤ
  rw [ZLattice.covolume_eq_det_mul_measureReal latticeA volume bZ OB.toBasis]
  have hcomp : ((↑) : latticeA → Plane) ∘ bZ = basisA :=
    funext fun i => basisA.restrictScalars_apply ℤ i
  have hvol : volume.real (ZSpan.fundamentalDomain OB.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped OB.toBasis volume),
      OrthonormalBasis.coe_toBasis, measureReal_def, OB.volume_parallelepiped]
    simp
  rw [hcomp, hvol, mul_one, Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, basisA_apply, triangularPoint, OB]
  have hb := b_pos'
  have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  have hs0 : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  rw [abs_of_pos (Real.sqrt_pos.2 hb), abs_of_pos hb, ← mul_assoc, ← mul_inv, ← sq, hsb, inv_mul_cancel₀ hb.ne']

/-- **Corollary (G4 ⇒ rigidity hypothesis).** If a periodic configuration of covolume `n` with `n` distinct cosets has
the same upstream Gaussian energy as `A` along `α_k → ∞` (`α_k ≥ 1`), then its minimum separation is
`triMinDist = √(2/√3)`. -/
theorem periodic_minSep_eq_of_upEnergy {n : ℕ} [NeZero n] (L : Submodule ℤ Plane) [DiscreteTopology L]
    [IsZLattice ℝ L] (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ L → i = j)
    (hcov : ZLattice.covolume L = n) (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (ha1 : ∀ k, 1 ≤ a k)
    (hE : ∀ k, UpEnergy (UpGaussPot (a k)) (ofZLattice L v hv).carrier = UpEnergy (UpGaussPot (a k)) A) :
    ∃ r : ℝ, 0 < r ∧ (∀ p : PairIdx L v, r ≤ pairDist L v p) ∧ (∃ p, pairDist L v p = r) ∧
      r = triMinDist := by
  refine periodic_minSep_eq L v a ha ha1 (fun k => ?_)
  have hpos : 0 < a k := by linarith [ha1 k]
  have hAc : (ofZLattice latticeA zeroV (fun i j _ => Subsingleton.elim i j)).carrier = A :=
    periodicA_carrier
  have h1 := upEnergy_gauss_eq L v hv hcov hpos
  have h2 := upEnergy_gauss_eq latticeA zeroV (fun i j _ => Subsingleton.elim i j)
    (by rw [covolume_latticeA]; norm_num) hpos
  rw [hAc] at h2
  have h := hE k
  rw [h1, h2] at h
  have hnn : ∀ {m : ℕ} (L' : Submodule ℤ Plane) [DiscreteTopology L'] [IsZLattice ℝ L'] (w : Fin m → Plane),
      0 ≤ (1 / (m : ℝ)) * ∑' p : PairIdx L' w, Real.exp (-π * a k * (pairDist L' w p) ^ 2) :=
    fun _ _ _ _ => mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  rw [ENNReal.ofReal_eq_ofReal_iff (hnn L v) (hnn latticeA zeroV)] at h
  rw [h]
  simp

end Corollary

end TriangularPeriodic

#print axioms TriangularPeriodic.upEnergy_gauss_eq
#print axioms TriangularPeriodic.covolume_latticeA
#print axioms TriangularPeriodic.periodic_minSep_eq_of_upEnergy
