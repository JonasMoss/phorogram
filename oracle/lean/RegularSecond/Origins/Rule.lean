module

public import RegularSecond.Aggregate.PhaseKernel

/-! # A rule that picks the number of bins and one of finitely many origins

`o m p` is the origin with index p for the grids of width 1/m, and `o m 0 = 0`. The rule minimizes the
mixed spline score over the counts in `menu n` and over all origins. `selected` is its loss. The eight
origins p/(8m) of `Phases` are the special case `Phases.edge`. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Origins
open Anchored LineSpline
open Phases (domain anchor residual score_identity)

variable {n q : ℕ} (o : ℕ → Fin (q+1) → ℝ) {f f' : ℝ → ℝ}

/-- The score of the grid of width 1/m and origin o m p. -/
def score (m : ℕ) (X : Fin n → ℝ) (p : Fin (q+1)) : ℝ :=
  ∑ a ∈ lineMultipliers, cvWeight (lineKernels domain a n) X *
    ∫ x, (hist (1 / m) (o m p) X x - linePilot (lineKernels domain a n) X x) ^ 2

/-- The least score with count m. -/
def profile : Score := fun _ m X => Finset.univ.inf' Finset.univ_nonempty (score o m X)

theorem attained (m : ℕ) (X : Fin n → ℝ) :
    (Finset.univ.filter fun p => score o m X p = profile o n m X).Nonempty := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (score o m X)
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, he.symm⟩⟩

/-- The first best origin for count m. -/
def phase (m : ℕ) (X : Fin n → ℝ) : Fin (q+1) := Finset.min' _ (attained o m X)

theorem phase_spec (m : ℕ) (X : Fin n → ℝ) :
    score o m X (phase o m X) = profile o n m X ∧
    ∀ p, score o m X p = profile o n m X → phase o m X ≤ p :=
  ⟨(Finset.mem_filter.mp (Finset.min'_mem _ (attained o m X))).2,
    fun p hp => Finset.min'_le (Finset.univ.filter fun q => score o m X q = profile o n m X) p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)⟩

/-- The count that the rule picks. -/
def pick (X : Fin n → ℝ) := chooseCount (profile o) X

/-- The loss of the grid that the rule picks. -/
def selected (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  loss f (1 / pick o X) (o (pick o X) (phase o (pick o X) X)) X

private theorem positive : 0 < slopeEnergy (fun _ => 1) := by simp [slopeEnergy]

/-- The rule picks a count in the menu. No grid in the search has a smaller score, and a grid with the same
score has at least as many bins. -/
theorem pick_spec : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, pick o X ∈ menu n ∧
    ∀ m ∈ menu n, ∀ p, score o (pick o X) X (phase o (pick o X) X) ≤ score o m X p ∧
      (score o m X p = score o (pick o X) X (phase o (pick o X) X) → pick o X ≤ m) := by
  filter_upwards [count_spec (profile o) positive] with n h X
  obtain ⟨⟨hm, hw⟩, ht⟩ := h X
  refine ⟨hm, fun m hj p => ?_⟩
  rw [(phase_spec o _ _).1]
  have hp : profile o n m X ≤ score o m X p := Finset.inf'_le _ (Finset.mem_univ p)
  exact ⟨(hw m hj).trans hp, fun he => ht m ⟨hj, fun j hq => hp.trans (he.le.trans (hw j hq))⟩⟩

theorem score_measurable (hn : 0 < n) (m : ℕ) (p : Fin (q+1)) :
    Measurable (fun X : Fin n → ℝ => score o m X p) := by
  apply shifted_score_meas (o m p) lineMultipliers (lineKernels domain)
  intro i hi
  obtain ⟨c,hc,h⟩ := lineKernels_valid domain i hi
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  have hd : 0 < gap4 c n := by unfold gap4; positivity
  have ht := (ker_cut P hd (h n hn)).meas P.dom hd
  simpa only [show cut univ (lineKernels domain i n) = lineKernels domain i n by
    ext x y; simp [cut]] using ht

theorem profile_measurable (hn : 0 < n) (m : ℕ) : Measurable (profile o n m) := by
  apply measurable_of_Iic
  intro t
  have he : profile o n m ⁻¹' Iic t =
      ⋃ p : Fin (q+1), {X : Fin n → ℝ | score o m X p ≤ t} := by
    ext X
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h => ⟨phase o m X, (phase_spec o m X).1.le.trans h⟩,
      fun ⟨p,h⟩ => (Finset.inf'_le (score o m X) (Finset.mem_univ p)).trans h⟩
  rw [he]
  exact MeasurableSet.iUnion fun p => measurableSet_le (score_measurable o hn m p) measurable_const

theorem phase_measurable (hn : 0 < n) (m : ℕ) : Measurable (phase (n := n) o m) := by
  apply measurable_to_countable'
  intro p
  have he : phase (n := n) o m ⁻¹' {p} =
      {X | score o m X p = profile o n m X} ∩
      ⋂ r : Fin (q+1), ⋂ (_ : r < p), {X | score o m X r = profile o n m X}ᶜ := by
    ext X
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff]
    obtain ⟨hw,ht⟩ := phase_spec o m X
    constructor
    · rintro rfl
      exact ⟨hw, fun r hr he => (ht r he).not_gt hr⟩
    · rintro ⟨hp,h⟩
      exact le_antisymm (ht p hp) (le_of_not_gt fun hr => h _ hr hw)
  rw [he]
  have hm (r) := measurableSet_eq_fun (score_measurable o hn m r) (profile_measurable o hn m)
  exact (hm p).inter (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => (hm r).compl)

theorem selected_integrable (hf : LineH1 univ f f') :
    ∀ᶠ n : ℕ in atTop, Integrable (selected o f (n := n)) (sampleLaw f n) := by
  have hm : ∀ᶠ n : ℕ in atTop, ∀ m, Measurable (profile o n m) :=
    (eventually_gt_atTop 0).mono fun _ hn => profile_measurable o hn
  filter_upwards [count_meas _ positive hm, pick_spec o, eventually_gt_atTop 0, menu_pos]
    with n h hw hn hp
  have hu : Measurable (fun z : (Fin n → ℝ) × ℕ => phase o z.2 z.1) :=
    measurable_from_prod_countable_left fun m => phase_measurable o hn m
  change Measurable (pick (n := n) o) at h
  have hq := hu.comp (f := fun X : Fin n → ℝ => (X,pick o X)) (measurable_id.prodMk h)
  have w := hf.weak domain
  have := w.isProbability_sample n
  have hl : Measurable (fun z : (Fin n → ℝ) × (ℕ × Fin (q+1)) =>
      loss f (1 / (max 1 z.2.1 : ℕ)) (o z.2.1 z.2.2) z.1) := by
    apply measurable_from_prod_countable_left
    intro j
    exact measurable_loss (a := o j.1 j.2) (h := 1 / (max 1 j.1 : ℕ)) (by positivity) hf.sq n
  have he (X) : max 1 (pick o X) = pick o X := max_eq_right (hp _ (hw X).1)
  have ht := hl.comp (measurable_id.prodMk (h.prodMk hq))
  simp only [Function.comp_def,id_eq,he] at ht
  refine Integrable.of_bound ht.aestronglyMeasurable
    ((∫ x, f x ^ 2) + (n:ℝ) ^ (1/3 : ℝ) * log n) (.of_forall fun X => ?_)
  change ‖loss f (1 / pick o X) (o (pick o X) (phase o (pick o X) X)) X‖ ≤ _
  rw [Real.norm_of_nonneg (loss_nonneg _ _ _ _)]
  have hm0 := hp _ (hw X).1
  apply (loss_le_weak (a := o (pick o X) (phase o (pick o X) X)) (h := 1 / pick o X) w
    (by positivity) hn X).trans
  simpa using add_le_add_right (hw X).1.2 (∫ x, f x ^ 2)

/-- The residual of the score, for the pilot with multiplier a. -/
def errorAt (f : ℝ → ℝ) (a : ℝ) (X : Fin n → ℝ) (m : ℕ) (p : Fin (q+1)) :=
  residual (fun x => linePilot (lineKernels domain a n) X x - f x) (1 / m) (o m p) X

/-- If one grid has the smaller score, then for some pilot its loss is larger by at most the
difference of the residuals. -/
theorem compare_grids (hf : MemLp f 2 volume) (hn : 0 < n) (X : Fin n → ℝ)
    {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (p r : Fin (q+1))
    (hw : score o m X p ≤ score o j X r) :
    ∃ a ∈ lineMultipliers, loss f (1/m) (o m p) X - loss f (1/j) (o j r) X ≤
      errorAt o f a X j r - errorAt o f a X m p := by
  by_contra! h
  apply hw.not_gt
  apply Finset.sum_lt_sum_of_nonempty lineMultipliers_nonempty
  intro a ha
  apply mul_lt_mul_of_pos_left _ (show 0 < cvWeight _ X from exp_pos _)
  obtain ⟨c,hc,hk⟩ := lineKernels_valid domain a ha
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  have K := ker_cut P (by unfold gap4; positivity) (hk n hn)
  rw [show cut univ (lineKernels domain a n) = lineKernels domain a n by
    ext x y; simp [cut]] at K
  have hg := (pilot_spl K X).sq
  rw [score_identity (by positivity) _ hf hg, score_identity (by positivity) _ hf hg]
  have ht := h a ha
  unfold errorAt at ht
  linarith only [ht]

/-- The rule against the rule `anchor`, which only uses origin zero. -/
theorem compare_anchor (h0 : ∀ m, o m 0 = 0) (hf : MemLp f 2 volume) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∃ a ∈ lineMultipliers,
      selected o f X - lossAt f (anchor X) X ≤ errorAt o f a X (anchor X) 0 -
        errorAt o f a X (pick o X) (phase o (pick o X) X) := by
  filter_upwards [pick_spec o, count_spec (empiricalLine lineMultipliers (lineKernels domain)) positive,
    menu_pos, eventually_gt_atTop 0] with n h hw hu hn X
  have hj : anchor X ∈ menu n := (hw X).1.1
  have ht := compare_grids o hf hn X (hu _ (h X).1) (hu _ hj) _ 0 ((h X).2 _ hj 0).1
  simpa only [selected, lossAt, h0] using ht

end OracleCount.RegularSecond.Aggregate.Origins
