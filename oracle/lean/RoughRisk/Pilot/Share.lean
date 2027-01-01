module

public import RoughRisk.Pilot.Count
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Few bad intervals of middle length

At a point with a slope, the intervals I that contain it have a line within c|I|³ of f, if they
are short. So the share of the bad intervals among 2^l equal ones goes to 0 as l → ∞. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk
variable {f : ℝ → ℝ} {M c x d : ℝ}

theorem line_int (h : BDens f M) {u : ℝ → ℝ} (hu : Continuous u) (a b : ℝ) :
    IntervalIntegrable (fun x => (u x - f x) ^ 2) volume a b := by
  have h2 : IntervalIntegrable (fun x => f x ^ 2) volume a b := by
    simpa only [sub_zero] using h.sq_int 0 a b
  have h3 := ((((hu.pow 2).intervalIntegrable a b).sub
    (((h.int a b).continuousOn_mul hu.continuousOn).const_mul 2)).add h2)
  convert h3 using 1
  ext x
  simp only [Pi.pow_apply]
  ring

/-- **Short intervals at a point with a slope are good.** -/
theorem good_near (h : BDens f M) (hs : SlopeAt f x d) (hc : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a, x ∈ Ioc a (a + r) → JumpRisk.Good f .leaf a r (c * r ^ 3) := by
  filter_upwards [hs.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with r h1 hr a hx
  have hr : 0 < r := hr
  rw [div_lt_iff₀ (by positivity)] at h1
  refine ⟨f x + d * (a + r/2 - x), d, le_trans ?_ h1.le⟩
  have h2 := line_int h (u := fun y => f x + d * (y - x)) (by fun_prop)
  have h3 : IntervalIntegrable (fun y => (f y - f x - d * (y - x)) ^ 2) volume (x-r) (x+r) := by
    convert h2 (x-r) (x+r) using 2
    ring
  have h4 := intervalIntegral.integral_mono_interval (by linarith [hx.2] : x - r ≤ a)
    (by linarith : a ≤ a + r) (by linarith [hx.1] : a + r ≤ x + r)
    (ae_of_all _ fun y => sq_nonneg (f y - f x - d * (y - x))) h3
  refine le_trans (le_of_eq ?_) h4
  refine intervalIntegral.integral_congr fun y _ => ?_
  ring

/-- **The share of the bad intervals goes to 0.** -/
theorem share_zero (h : BDens f M) (hs : ∀ᵐ x ∂unitVol, ∃ d, SlopeAt f x d) (hc : 0 < c) :
    Tendsto (fun l : ℕ => (cnt f (c * (1 / 2 ^ l) ^ 3) l 0 1 : ℝ) / 2 ^ l) atTop (𝓝 0) := by
  have hf := fun l : ℕ => unit_family f (c * (1 / 2 ^ l) ^ 3) l
  choose S _ h2 h3 h4 using hf
  let A : ℕ → Set ℝ := fun l => ⋃ I ∈ S l, Ioc I.1 I.2
  have hA : ∀ l, MeasurableSet (A l) := fun l =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc
  have hw : Tendsto (fun l : ℕ => (1:ℝ) / 2 ^ l) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
      Eventually.of_forall fun l => by simp only [mem_Ioi]; positivity⟩
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have h5 : Tendsto (fun l => unitVol (A l)) atTop (𝓝 (unitVol ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ .empty hA ?_
    filter_upwards [hs] with x ⟨d, hx⟩
    filter_upwards [hw.eventually (good_near h hx hc)] with l hl
    simp only [mem_empty_iff_false, iff_false, A, mem_iUnion, not_exists]
    intro I hI hxI
    obtain ⟨e1, e2⟩ := h4 l I hI
    rw [e1] at e2
    exact e2 (hl I.1 (by rwa [← e1, add_sub_cancel]))
  rw [measure_empty] at h5
  have h6 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5
  rw [ENNReal.toReal_zero] at h6
  refine h6.congr fun l => ?_
  have hsub : A l ⊆ Ioc 0 1 := iUnion₂_subset fun I hI =>
    Ioc_subset_Ioc ((h2 l).sub I hI).1 ((h2 l).sub I hI).2.2
  rw [← h3 l, len, Function.comp_apply, unitVol, Measure.restrict_apply (hA l),
    inter_eq_self_of_subset_left hsub]
  change volume.real (A l) = _
  rw [measureReal_biUnion_finset (h2 l).disj (fun _ _ => measurableSet_Ioc) (by simp)]
  exact Finset.sum_congr rfl fun I hI => Real.volume_real_Ioc_of_le ((h2 l).sub I hI).2.1.le

/-- **One level.** Levels l with 2^l between k r and K r, for errors r^(-3). -/
theorem level_zero (h : BDens f M) (hs : ∀ᵐ x ∂unitVol, ∃ d, SlopeAt f x d) {k K : ℝ} (hk : 0 < k)
    {r : ℕ → ℝ} (hr : ∀ᶠ m in atTop, 0 < r m) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hkl : ∀ᶠ m in atTop, k * r m ≤ 2 ^ l m) (hlK : ∀ᶠ m in atTop, 2 ^ l m ≤ K * r m) :
    Tendsto (fun m => (cnt f (1 / r m ^ 3) (l m) 0 1 : ℝ) / r m) atTop (𝓝 0) := by
  have h1 := ((share_zero h hs (c := k ^ 3) (by positivity)).comp hl).const_mul K
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (hr.mono fun m hm => by positivity) ?_
  filter_upwards [hr, hkl, hlK] with m hm h2 h3
  have h4 : k ^ 3 * (1 / 2 ^ l m) ^ 3 ≤ 1 / r m ^ 3 := by
    rw [← mul_pow, mul_one_div, ← one_div_pow (r m)]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [div_le_div_iff₀ (by positivity) hm]; linarith
  have h5 : (cnt f (1 / r m ^ 3) (l m) 0 1 : ℝ) ≤ cnt f (k ^ 3 * (1 / 2 ^ l m) ^ 3) (l m) 0 1 :=
    Nat.cast_le.mpr (cnt_anti h4 _ _ _)
  simp only [Function.comp_apply]
  rw [div_le_iff₀ hm, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc _ ≤ (cnt f (k ^ 3 * (1 / 2 ^ l m) ^ 3) (l m) 0 1 : ℝ) * (K * r m) := by gcongr
    _ = _ := by ring

end OracleCount.RoughRisk
