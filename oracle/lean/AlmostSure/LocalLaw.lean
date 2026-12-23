module

public import AlmostSure.Shift
import Mathlib.Tactic

/-! # The observations in a block under two densities

If F(x) = f(x+t) on the block, then the observations in the block have the same law under both
densities, up to the shift by t. A state moves with its costs. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g F G : ℝ → ℝ} {a b t l r : ℝ} {n : ℕ} {w : Batch}

/-- The mass of a subset of the block. -/
theorem densLaw_sub (ha : 0 ≤ a) (hb : b ≤ 1) {S : Set ℝ} (hS : MeasurableSet S)
    (h : S ⊆ Ico a b) : densLaw f S = ∫⁻ x in S, ENNReal.ofReal (f x) := by
  rw [densLaw, Measure.restrict_congr_set Ioc_ae_eq_Icc, withDensity_apply _ hS,
    Measure.restrict_restrict hS, inter_eq_self_of_subset_left]
  exact h.trans fun x hx => ⟨ha.trans hx.1, hx.2.le.trans hb⟩

theorem densLaw_shift (ha : 0 ≤ a) (hb : b ≤ 1) (ha' : 0 ≤ a-t) (hb' : b-t ≤ 1)
    (h : ∀ x ∈ Ico a b, F (x-t) = f x) {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ Ico a b) :
    densLaw F ((· + t) ⁻¹' S) = densLaw f S := by
  have hS' : MeasurableSet ((· + t) ⁻¹' S) := measurable_id.add_const t hS
  rw [densLaw_sub ha hb hS hSI, densLaw_sub (a := a-t) (b := b-t) ha' hb' hS' fun x hx => by
    have := hSI hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩]
  rw [← (measurePreserving_add_right volume t).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight t).measurableEmbedding (fun x => ENNReal.ofReal (f x)) S]
  refine setLIntegral_congr_fun hS' fun x hx => ?_
  rw [← h (x+t) (hSI hx), add_sub_cancel_right]

/-- Points outside the block go to one point outside. -/
def toBlock (a b x : ℝ) : ℝ := if x ∈ Ico a b then x else a-1

theorem toBlock_meas (a b : ℝ) : Measurable (toBlock a b) :=
  Measurable.ite measurableSet_Ico measurable_id measurable_const

theorem toBlock_law (hf : Dens f g) (hF : Dens F G) (ha : 0 ≤ a) (hb : b ≤ 1) (ha' : 0 ≤ a-t)
    (hb' : b-t ≤ 1) (h : ∀ x ∈ Ico a b, F (x-t) = f x) :
    (densLaw F).map (fun x => toBlock a b (x+t)) = (densLaw f).map (toBlock a b) := by
  have := hf.prob
  have := hF.prob
  have hm : Measurable fun x => toBlock a b (x+t) :=
    (toBlock_meas a b).comp (measurable_id.add_const t)
  have key {S : Set ℝ} (hS : MeasurableSet S) (h0 : a-1 ∉ S) :
      densLaw F ((fun x => toBlock a b (x+t)) ⁻¹' S) = densLaw f (toBlock a b ⁻¹' S) := by
    have e : toBlock a b ⁻¹' S = S ∩ Ico a b := by
      ext x
      simp only [mem_preimage, toBlock, mem_inter_iff]
      split_ifs with hx <;> simp [hx, h0]
    have e' : (fun x => toBlock a b (x+t)) ⁻¹' S = (· + t) ⁻¹' (S ∩ Ico a b) := by
      rw [← e]; rfl
    rw [e, e']
    exact densLaw_shift ha hb ha' hb' h (hS.inter measurableSet_Ico) inter_subset_right
  ext S hS
  rw [Measure.map_apply hm hS, Measure.map_apply (toBlock_meas a b) hS]
  by_cases h0 : a-1 ∈ S
  · have h1 := key hS.compl (notMem_compl_iff.mpr h0)
    rw [preimage_compl, preimage_compl, prob_compl_eq_one_sub (hm hS),
      prob_compl_eq_one_sub (toBlock_meas a b hS)] at h1
    exact (ENNReal.sub_right_inj ENNReal.one_ne_top prob_le_one prob_le_one).mp h1
  · exact key hS h0

theorem countIn_congr {S S' : Set ℝ} {X Y : Fin n → ℝ} (h : ∀ i, X i ∈ S ↔ Y i ∈ S') :
    countIn S (draw n X) = countIn S' (draw n Y) := by
  simp only [countIn, draw]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : X i ∈ S
  · exact (ite_eq_left hx).trans (ite_eq_left ((h i).mp hx)).symm
  · exact (ite_eq_right hx).trans (ite_eq_right fun h' => hx ((h i).mpr h')).symm

/-- An event of the block does not see the points outside. -/
theorem region_toBlock {S : Set Batch} (hS : MeasurableSet[regionField a b] S) (X : Fin n → ℝ) :
    draw n (fun i => toBlock a b (X i)) ∈ S ↔ draw n X ∈ S := by
  obtain ⟨U, -, rfl⟩ := hS
  have h : (fun S : {S : Set ℝ // MeasurableSet S ∧ S ⊆ Ico a b} =>
      countIn S.1 (draw n fun i => toBlock a b (X i))) = fun S => countIn S.1 (draw n X) := by
    funext S
    refine countIn_congr fun i => ?_
    unfold toBlock
    split_ifs with hx
    · rfl
    · refine ⟨fun h2 => ?_, fun h2 => (hx (S.2.2 h2)).elim⟩
      have := (S.2.2 h2).1
      linarith
  simp only [mem_preimage, h]

/-- **Equal laws.** An event of the block has the same probability under both densities. -/
theorem region_law (hf : Dens f g) (hF : Dens F G) (ha : 0 ≤ a) (hb : b ≤ 1) (ha' : 0 ≤ a-t)
    (hb' : b-t ≤ 1) (h : ∀ x ∈ Ico a b, F (x-t) = f x) {S : Set Batch}
    (hS : MeasurableSet S) (hSr : MeasurableSet[regionField a b] S) :
    (iidLaw (densLaw f) n).real {X | draw n X ∈ S} =
      (iidLaw (densLaw F) n).real {X | draw n (fun i => X i + t) ∈ S} := by
  have := hf.prob
  have := hF.prob
  have hm : Measurable fun x => toBlock a b (x+t) :=
    (toBlock_meas a b).comp (measurable_id.add_const t)
  have := (Measure.isProbabilityMeasure_map_iff (μ := densLaw f)
    (toBlock_meas a b).aemeasurable).mpr hf.prob
  have := (Measure.isProbabilityMeasure_map_iff (μ := densLaw F) hm.aemeasurable).mpr hF.prob
  have hS1 : MeasurableSet {X | draw n X ∈ S} := measurable_draw n hS
  have h1 : (iidLaw (densLaw f) n).map (fun X i => toBlock a b (X i)) =
      (iidLaw (densLaw F) n).map (fun X i => toBlock a b (X i + t)) := by
    unfold iidLaw
    rw [Measure.pi_map_pi fun _ => (toBlock_meas a b).aemeasurable,
      Measure.pi_map_pi (f := fun _ x => toBlock a b (x+t)) fun _ => hm.aemeasurable,
      toBlock_law hf hF ha hb ha' hb' h]
  have h2 : Measurable fun (X : Fin n → ℝ) i => toBlock a b (X i) :=
    Measurable.of_eval fun i => (toBlock_meas a b).comp (measurable_pi_apply i)
  have h3 : Measurable fun (X : Fin n → ℝ) i => toBlock a b (X i + t) :=
    Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  have h4 := DFunLike.congr_fun h1 {X | draw n X ∈ S}
  rw [Measure.map_apply h2 hS1, Measure.map_apply h3 hS1] at h4
  rw [measureReal_def, measureReal_def]
  congr 1
  convert h4 using 2
  · ext X; exact (region_toBlock hSr X).symm
  · ext X; exact (region_toBlock hSr fun i => X i + t).symm

/-! ### States move with the block -/

theorem cnt_shift (X : Fin n → ℝ) (t l r : ℝ) :
    cnt (draw n X) (l-t) (r-t) = cnt (draw n fun i => X i + t) l r :=
  countIn_congr fun i => by simp only [mem_Ico, sub_le_iff_le_add, lt_sub_iff_add_lt]

theorem full_shift (X : Fin n → ℝ) (h : Full (draw n fun i => X i + t) l r) :
    Full (draw n X) (l-t) (r-t) := by
  intro k h1 h2
  rw [cnt_shift] at h2 ⊢
  have := h k h1 h2
  rwa [← cnt_shift, show l + k*((r-l)/cnt (draw n fun i => X i + t) l r) - t =
    l-t + k*((r-t-(l-t))/cnt (draw n fun i => X i + t) l r) by ring] at this

theorem state_shift {L R : Prop} {s : Cells} (X : Fin n → ℝ)
    (h : IsState (draw n fun i => X i + t) a b L R s) :
    IsState (draw n X) (a-t) (b-t) L R (moveCells (· - t) s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp only [moveCells]; linarith, by simp only [moveCells]; linarith,
    by simp only [moveCells]; linarith, fun hL => by simp only [moveCells, h4 hL],
    fun hR => by simp only [moveCells, h5 hR], ⟨?_, ?_, fun x hx => ?_⟩, ?_⟩
  · simp only [moveCells, move, Finset.forall_mem_image]
    intro e he
    have := h6.proper e he
    exact ⟨by linarith, by linarith, by linarith⟩
  · simp only [moveCells, move, Finset.forall_mem_image]
    intro e he d hd
    rcases h6.sep e he d hd with h | h | h
    · exact .inl (by rw [h])
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (by linarith))
  · simp only [moveCells] at hx
    obtain ⟨e, he, h8⟩ := h6.covers (x+t) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨_, Finset.mem_image_of_mem _ he, by simp only; linarith [h8.1],
      by simp only; linarith [h8.2]⟩
  · simp only [moveCells, move, Finset.forall_mem_image]
    exact fun e he => full_shift X (h7 e he)

theorem occ_shift (X : Fin n → ℝ) (t : ℝ) (P : Bins) :
    (occ (draw n X) (move (· - t) P)).card = (occ (draw n fun i => X i + t) P).card := by
  have h : ∀ e ∈ P, cnt (draw n X) (e.1-t) (e.2-t) = cnt (draw n fun i => X i + t) e.1 e.2 :=
    fun e _ => cnt_shift X t _ _
  have h1 : occ (draw n X) (move (· - t) P) = move (· - t) (occ (draw n fun i => X i + t) P) := by
    ext d
    simp only [occ, move, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, h2⟩
      exact ⟨e, ⟨he, h e he ▸ h2⟩, rfl⟩
    · rintro ⟨e, ⟨he, h2⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, (h e he).symm ▸ h2⟩
  rw [h1, move, Finset.card_image_of_injective]
  intro e d hed
  simp only [Prod.mk.injEq, sub_left_inj] at hed
  exact Prod.ext hed.1 hed.2

theorem int_shift {φ ψ : ℝ → ℝ} (h : ∀ x ∈ Ico a b, φ (x-t) = ψ x) (hl : a ≤ l) (hlr : l ≤ r)
    (hr : r ≤ b) : ∫ x in l-t..r-t, φ x = ∫ x in l..r, ψ x := by
  rw [← intervalIntegral.integral_comp_sub_right φ t]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume r] with x hx hx'
  rw [uIoc_of_le hlr] at hx'
  exact h x ⟨hl.trans hx'.1.le, (hx'.2.lt_of_ne hx).trans_le hr⟩

theorem binCost_shift (h : ∀ x ∈ Ico a b, F (x-t) = f x) (X : Fin n → ℝ) (hl : a ≤ l)
    (hlr : l ≤ r) (hr : r ≤ b) : binCost F n (draw n X) (l-t, r-t) =
      binCost f n (draw n fun i => X i + t) (l, r) := by
  simp only [binCost, cnt_shift, sub_sub_sub_cancel_right]
  rw [int_shift (a := a) (b := b) (ψ := fun x => (f x -
    cnt (draw n fun i => X i + t) l r / (n*(r-l)))^2) (fun x hx => by simp only [h x hx]) hl hlr hr]

theorem freeCost_shift (hf : Continuous f) (hF : Continuous F)
    (h : ∀ x ∈ Ico a b, F (x-t) = f x) (n : ℕ) (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
    freeCost F n (l-t) (r-t) = freeCost f n l r := by
  have h1 : prim F (r-t) - prim F (l-t) = prim f r - prim f l := by
    unfold prim
    rw [intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _), intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), int_shift h hl hlr hr]
  simp only [freeCost, h1, sub_sub_sub_cancel_right]
  rw [int_shift (a := a) (b := b) (ψ := fun x => (f x - (prim f r - prim f l)/(r-l))^2)
    (fun x hx => by simp only [h x hx]) hl hlr hr]

theorem stateCost_shift {L R : Prop} {s : Cells} (hf : Continuous f) (hF : Continuous F)
    (h : ∀ x ∈ Ico a b, F (x-t) = f x) (X : Fin n → ℝ)
    (hs : IsState (draw n fun i => X i + t) a b L R s) :
    stateCost F n (draw n X) (a-t) (b-t) (moveCells (· - t) s) =
      stateCost f n (draw n fun i => X i + t) a b s := by
  obtain ⟨h1, h2, h3, -, -, h6, -⟩ := hs
  simp only [stateCost, moveCells, move]
  rw [freeCost_shift hf hF h n le_rfl h1 (h2.trans h3), freeCost_shift hf hF h n (h1.trans h2) h3
    le_rfl, Finset.sum_image]
  · congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    have := h6.proper e he
    exact binCost_shift h X (h1.trans this.1) this.2.1.le (this.2.2.trans h3)
  · intro e _ d _ hed
    simp only [Prod.mk.injEq, sub_left_inj] at hed
    exact Prod.ext hed.1 hed.2

end OracleCount.AlmostSure
