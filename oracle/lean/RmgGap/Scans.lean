import RmgGap.Noise
import HistogramAIC.LikelihoodLongTransfer
import HistogramAIC.LikelihoodSharpGrid
import HistogramAIC.LikelihoodOverhead
import HistogramAIC.LikelihoodFitWidth
import Mathlib

/-! # The scans of all fitted bins at once

Outside an event of small probability only few fitted bins have a large deviance or a large
wobble. The bounds hold for all sets of cuts at once. -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace OracleCount.RmgGap
open HistogramAIC.LikelihoodPilot HistogramAIC.LikelihoodPilot.Search
  HistogramAIC.LikelihoodPilot.Search.Mean HistogramAIC.LikelihoodPilot.Search.Mean.Grid
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad.Growth
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

variable {n : ℕ} {W : ℝ}

/-- The number of exceptional bins of one kind that we allow. -/
def few (n : ℕ) := scale n/(log n)^10

/-- From a bound for the mean number of hits to a small exceptional event. -/
theorem event_of_mean {ι : Type} [Fintype ι] {A : ι → Set (Sample n)} {B : ℝ}
    (hs : Sizes n) (hB : ∀ t, t*(iid n).real {X | t ≤ Insert.total A X} ≤ B)
    (h : B*(log n)^14*(scale n)⁻¹ ≤ 1) :
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(log n)^4 ∧
      ∀ X ∉ F, Insert.total A X ≤ few n := by
  have hl : 0 < log n := by linarith [hs.logLarge]
  have hn := hs.pos
  have hd : 0 < scale n := by unfold scale root factor; positivity
  have ht : 0 < few n := by unfold few; positivity
  let S := {X | few n ≤ Insert.total A X}
  refine ⟨toMeasurable (iid n) S, measurableSet_toMeasurable _ _, ?_, fun X hx =>
    (lt_of_not_ge fun hX => hx (subset_toMeasurable _ S hX)).le⟩
  rw [Measure.real_def, measure_toMeasurable]
  change (iid n).real S ≤ _
  refine le_of_mul_le_mul_left ((hB _).trans ?_) ht
  unfold few
  field_simp at h ⊢
  linarith

/-- The level for the wobble of a long bin. -/
def tide (n : ℕ) := (log n)^(3/4:ℝ)

/-- Grid intervals with a large wobble. -/
def rough (n : ℕ) (W : ℝ) (i : LongGrid.Index n W) : Set (Sample n) :=
  {X | LongGrid.right i ≤ 1 ∧ tide n ≤ wobble X (LongGrid.left i) (LongGrid.right i)}

theorem wobble_meas (l r : ℝ) : Measurable fun X : Sample n => wobble X l r := by
  unfold wobble
  refine (Finset.measurable_sum _ fun i _ => ?_).add_const _
  refine Measurable.ite ((measurable_pi_apply i) measurableSet_Ioc) ?_ measurable_const
  unfold density
  fun_prop

theorem rough_meas (i : LongGrid.Index n W) : MeasurableSet (rough n W i) := by
  unfold rough
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (wobble_meas _ _))

theorem level_small : Bound LongGrid.level 0 (1/8) := by
  refine Bound.smaller ((((logPower 1).pow (a := 1/8) (by norm_num)).scale (48*8)).fit
    (by norm_num)) ?_
  filter_upwards [sizes] with n hs
  have hl := hs.logLarge
  have h1 := log_nonneg (show 1 ≤ log n by linarith)
  have h2 := log_le_rpow_div (show 0 ≤ log n by linarith) (show (0:ℝ) < 1/8 by norm_num)
  unfold LongGrid.level
  exact ⟨by positivity, by rw [pow_one]; linarith⟩

theorem log_rpow (a : ℝ) : Bound (fun n => (log n)^a) 0 a := by
  simpa [mon] using monoBound 0 a

theorem log_rpow_inv (a : ℝ) : Bound (fun n => ((log n)^a)⁻¹) 0 (-a) := by
  refine (monoBound 0 (-a)).rewrite ?_
  filter_upwards [Growth.pos] with n hn
  simp [mon, rpow_neg hn.2.le]

theorem radius_rate (hw : 1 ≤ W) : Bound (fun n => Strip.radius n W) (-(1/3)) (1/3) :=
  (Growth.span_rate (Growth.path hw) (by norm_num)).fit (by norm_num)

theorem rough_prob (hw : 1 ≤ W) : ∀ᶠ n : ℕ in atTop, ∀ i : LongGrid.Index n W,
    (iid n).real (rough n W i) ≤ 2*exp (-LongGrid.level n) := by
  have hr := radius_rate hw
  have hv : Bound (fun n : ℕ => ((n:ℝ)*(Strip.radius n W*Strip.radius n W^2)*2*(log n)⁻¹ +
      LongGrid.level n)/(log n)^(1/4:ℝ)) 0 (-(1/8)) := by
    have a : Bound (fun n : ℕ => (n:ℝ)*(Strip.radius n W*Strip.radius n W^2)*2*(log n)⁻¹) 0 (1/8) := by
      have := ((Growth.sample.mul (hr.mul hr.sq)).mul (Growth.const 2)).mul (invLogPower 1)
      simp only [pow_one] at this
      exact this.fit (by norm_num)
    exact ((a.add level_small).div (log_rpow_inv (1/4))).fit (by norm_num)
  filter_upwards [sizes, (hv.vanish (by norm_num)).eventually (ge_mem_nhds zero_lt_one)]
    with n hs h i
  have hl : 0 < log n := by linarith [hs.logLarge]
  have hl1 : 1 ≤ log n := by linarith [hs.logLarge]
  have hp := LongGrid.positive hs
  by_cases hi : LongGrid.right i ≤ 1
  swap
  · have : rough n W i = ∅ := by ext X; simp [rough, hi]
    rw [this, measureReal_empty]; positivity
  have h0 : 0 ≤ LongGrid.left i := by unfold LongGrid.left; positivity
  have h1 : LongGrid.left i ≤ LongGrid.right i := by
    unfold LongGrid.right; linarith [show 0 ≤ (i.2.val:ℝ)*LongGrid.mesh n by positivity]
  have hrad : LongGrid.right i - LongGrid.left i ≤ Strip.radius n W := by
    have h2 : (i.2.val:ℝ) ≤ ⌊Strip.radius n W/LongGrid.mesh n⌋₊ := by
      exact_mod_cast Nat.lt_succ_iff.mp i.2.isLt
    have hj := hs.level.1
    have hR : 0 ≤ Strip.radius n W := by
      have : 0 ≤ scanLevel n := by linarith
      unfold Strip.radius Broad.span error
      positivity
    have h3 := h2.trans (Nat.floor_le (div_nonneg hR hp.le))
    rw [le_div_iff₀ hp] at h3
    unfold LongGrid.right; linarith
  let t := (log n)^(-(1/2):ℝ)
  have ht : 0 < t := rpow_pos_of_pos hl _
  have ht1 : t ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl1 (by norm_num)
  have ht2 : t^2 = (log n)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hl.le, ← rpow_neg_one]; norm_num
  have hts : t*tide n = (log n)^(1/4:ℝ) := by
    unfold tide; rw [← rpow_add hl]; norm_num
  have sub : rough n W i ⊆ {X | tide n ≤ wobble X (LongGrid.left i) (LongGrid.right i)} :=
    fun X hX => hX.2
  refine (measureReal_mono sub).trans ((wobble_tail h0 h1 hi ht.le ?_ _).trans ?_)
  · calc _ ≤ 1*1 := mul_le_mul ht1 (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  rw [hts, ht2]
  rw [div_le_one (rpow_pos_of_pos hl _)] at h
  have h4 : (n:ℝ)*(LongGrid.right i - LongGrid.left i)^3 ≤
      n*(Strip.radius n W*Strip.radius n W^2) := by
    have := pow_le_pow_left₀ (by linarith) hrad 3
    calc _ ≤ (n:ℝ)*Strip.radius n W^3 := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = _ := by ring
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*(log n)⁻¹ by positivity)
  calc _ ≤ exp (-LongGrid.level n) := exp_le_exp.mpr (by linarith)
    _ ≤ _ := by linarith [exp_pos (-LongGrid.level n)]

theorem rough_event (hw : 1 ≤ W) : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(log n)^4 ∧
      ∀ X ∉ F, Insert.total (rough n W) X ≤ few n := by
  have h := (((((LongGrid.node_rate.mul (LongGrid.span_rate hw)).mul LongGrid.decay).mul
    (logPower 14)).mul invScale).vanish (by norm_num))
  filter_upwards [sizes, h.eventually (ge_mem_nhds zero_lt_one), rough_prob hw] with n hs he hp
  refine event_of_mean hs (fun t => ?_) he
  have h := Insert.total_bound (A := rough n W) rough_meas hp t
  simpa only [LongGrid.Index, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h.1.trans h.2

/-- The level for the deviance of a very short bin. -/
def spike (n : ℕ) := Pair.center n + 160*log (log n)

theorem exp_log_pow (a : ℝ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    exp (-(a + (k:ℝ)*log x)) = exp (-a)*(x^k)⁻¹ := by
  rw [neg_add, exp_add, exp_neg ((k:ℝ)*log x), ← log_pow, exp_log (by positivity)]

theorem spike_event : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(log n)^4 ∧
      ∀ X ∉ F, Insert.pairs n univ ⌊size n 31⌋₊ (size n 31) (spike n) X ≤ few n := by
  have h : Bound (fun n : ℕ => 16*root n*((log n)^124*((log n)^160)⁻¹)) (1/3) (-36) := by
    have r : Bound root (1/3) 0 := by
      refine (monoBound (1/3) 0).rewrite (Eventually.of_forall fun n => ?_)
      simp only [mon, root, rpow_zero, mul_one]
    exact ((r.scale 16).mul ((logPower 124).mul (invLogPower 160))).fit (by norm_num)
  have h2 := ((h.mul (logPower 14)).mul invScale).vanish (by norm_num)
  filter_upwards [sizes, h2.eventually (ge_mem_nhds zero_lt_one)] with n hs he
  have hl : 0 < log n := by linarith [hs.logLarge]
  have hl1 : 1 ≤ log n := by linarith [hs.logLarge]
  have hn := hs.pos
  have hM : 1 ≤ size n 31 := one_le_pow₀ hl1
  have hK : (⌊size n 31⌋₊:ℝ) ≤ size n 31 := Nat.floor_le (by linarith)
  refine event_of_mean hs (fun t => ?_) he
  obtain ⟨a, b⟩ := Insert.pairs_bound n (T := univ) MeasurableSet.univ hM hK (spike n) t
  refine a.trans (b.trans ?_)
  have e1 : exp (-spike n) = exp (-Pair.center n)*((log n)^160)⁻¹ := by
    have := exp_log_pow (Pair.center n) hl 160
    rw [← this]; norm_num [spike]
  have e2 := Pair.root_exp (n := n) (by exact_mod_cast hn)
  unfold Insert.cost
  rw [probReal_univ, e1]
  have e3 : size n 31 = (log n)^31 := rfl
  calc _ ≤ (n:ℝ)^2*(1*(2*(2*size n 31/n))*(size n 31*(2*size n 31)^2*
        (exp (-Pair.center n)*((log n)^160)⁻¹))) := by gcongr
    _ = 16*(n*exp (-Pair.center n))*((log n)^124*((log n)^160)⁻¹) := by
        rw [e3]; field_simp; ring
    _ = _ := by rw [e2]

/-- A sample on which the counts of all intervals are close to their means. -/
structure Calm (n : ℕ) (X : Sample n) : Prop where
  regular : Regular X
  scan : ∀ K, Scan X K (scanLevel n)

/-- A sample on which all scans succeed. -/
structure Good (n : ℕ) (W : ℝ) (X : Sample n) : Prop extends Calm n X where
  long : Insert.total (LongGrid.tests n W) X ≤ few n
  rough : Insert.total (rough n W) X ≤ few n
  middle : Insert.total (Sharp.tests n 0 29) X ≤ few n
  short : Insert.pairs n univ ⌊size n 31⌋₊ (size n 31) (spike n) X ≤ few n

theorem good_event (hw : 1 ≤ W) : ∀ᶠ n : ℕ in atTop,
    ∃ E F : Set (Sample n), MeasurableSet E ∧ MeasurableSet F ∧
      (iid n).real E ≤ 1/(n:ℝ)^4 ∧ (iid n).real F ≤ 4/(log n)^4 ∧
      (∀ X ∉ E, Calm n X) ∧
      ∀ X ∉ E, X ∉ F → Good n W X := by
  filter_upwards [sizes, LongGrid.event hw, rough_event hw, Sharp.event (C := 0) (D := 29) le_rfl,
    spike_event] with n hs h1 h2 h3 h4
  obtain ⟨E, hE, pE, gE⟩ := reward_event n (by exact_mod_cast hs.pos)
  obtain ⟨F₁, m1, p1, g1⟩ := h1
  obtain ⟨F₂, m2, p2, g2⟩ := h2
  obtain ⟨F₃, m3, p3, g3⟩ := h3
  obtain ⟨F₄, m4, p4, g4⟩ := h4
  refine ⟨E, F₁ ∪ (F₂ ∪ (F₃ ∪ F₄)), hE, m1.union (m2.union (m3.union m4)), pE, ?_,
    fun X hX => ⟨(gE X hX).1, fun K => ((gE X hX).2 K).1⟩, fun X hX hF => ?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add p1 ((measureReal_union_le _ _).trans
      (add_le_add p2 ((measureReal_union_le _ _).trans (add_le_add p3 p4))))).trans
        (le_of_eq (by ring)))
  · simp only [mem_union, not_or] at hF
    exact ⟨⟨(gE X hX).1, fun K => ((gE X hX).2 K).1⟩, g1 X hF.1, g2 X hF.2.1, g3 X hF.2.2.1,
      g4 X hF.2.2.2⟩

/-- Fitted bins that each contain the key of a hit number at most the number of hits. -/
theorem card_hits [NeZero n] {k : ℕ} {c : HistogramAIC.LikelihoodPilot.Search.Cuts n k} {X : Sample n} (hv : Valid c X)
    {ι : Type} [Fintype ι] (A : ι → Set (Sample n)) (key : ι → ℝ) (s : Finset (Fin (k+1)))
    (h : ∀ i ∈ s, ∃ z, key z ∈ Ioc (left c X i) (right c X i) ∧ X ∈ A z) :
    (s.card:ℝ) ≤ Insert.total A X := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simpa [Insert.total] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      indicator_nonneg (s := A i) (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) X
  have : Nonempty ι := ⟨(h i₀ hi₀).choose⟩
  choose! z hz hA using h
  have e : Insert.total A X = ((Finset.univ.filter fun i => X ∈ A i).card:ℝ) := by
    unfold Insert.total
    simp only [indicator_apply, Finset.sum_boole]
  rw [e]
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn z (fun i hi => ?_) fun i hi j hj hij => ?_)
  · simpa using hA i hi
  · have hx := hz i hi
    have hy := hz j hj
    rw [← hij] at hy
    have h01 : key (z i) ∈ Ioc (0:ℝ) 1 :=
      Ioc_subset_Ioc (Trade.edges hv i).lo (Trade.edges hv i).hi hx
    exact (cover hv _ h01).unique hx hy

end OracleCount.RmgGap
