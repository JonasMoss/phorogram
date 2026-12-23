module

public import CountClt.PoissonWindow
public import CountClt.Splits
public import AlmostSure.Regular
public import Count.Energy
import Mathlib.Tactic

/-! # The curve of a marked partition

A marked partition of [a,c) gives a curve in the time G of the law: √n times the integral of the
height minus the density. Its energy on each window is at most n/lo times the squared error there,
where lo is a lower bound of the density. The first observation of each occupied bin is an
up-crossing of this curve (`exists_upSet`). This is the step from Lemma 6 of the note to the
up-crossing bound of a Poisson window. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f G : ℝ → ℝ} {n : ℕ} {w : Batch} {a b c l r x y lo : ℝ} {P : Bins} {σ : ℝ → Bool}

/-! ### Sums over a partition -/

/-- Differences over the bins of a partition telescope. -/
theorem partOn_telescope (φ : ℝ → ℝ) (hP : PartOn a b P) (hab : a ≤ b) :
    ∑ e ∈ P, (φ e.2 - φ e.1) = φ b - φ a := by
  induction hk : P.card using Nat.strong_induction_on generalizing a P with
  | _ k ih =>
    rcases hab.eq_or_lt with rfl | h
    · rw [sub_self, Finset.sum_eq_zero]
      intro e he
      have := hP.proper e he
      linarith
    · obtain ⟨e, he, h1⟩ := hP.covers a ⟨le_rfl, h⟩
      have h2 := hP.proper e he
      have h3 : e.1 = a := le_antisymm h1.1 h2.1
      have h4 : P.filter (fun d => d.2 ≤ e.1) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun d hd h5 => ?_
        have := hP.proper d hd
        linarith
      have h5 : (P.filter fun d => e.2 ≤ d.1).card < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨e, he, ?_⟩)
        linarith
      rw [hP.sum_three he, h4, Finset.sum_empty, ih _ h5 (hP.right_of he) h2.2.2 rfl, h3]
      ring

/-- Number of observations before the knot t, with marks. -/
def markBefore (w : Batch) (σ : ℝ → Bool) (t : ℝ) : ℝ :=
  ∑ i, if (if σ t then w.2 i ≤ t else w.2 i < t) then (1:ℝ) else 0

theorem markCnt_eq (w : Batch) (σ : ℝ → Bool) (hlr : l < r) :
    (markCnt w σ (l,r) : ℝ) = markBefore w σ r - markBefore w σ l := by
  unfold markCnt countIn markBefore markSet
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_ofPred_eq]
  cases σ l <;> cases σ r <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> first | (norm_num; done) | grind

/-! ### The error of the heights -/

/-- Height minus density on [a,c), and zero outside. -/
def markErr (f : ℝ → ℝ) (n : ℕ) (w : Batch) (σ : ℝ → Bool) (P : Bins) (x : ℝ) : ℝ :=
  ∑ e ∈ P, (Ico e.1 e.2).indicator (fun x => markCnt w σ e / (n * (e.2 - e.1)) - f x) x

theorem markErr_sq (hP : PartOn a c P) (x : ℝ) : markErr f n w σ P x ^ 2 =
    ∑ e ∈ P, (Ico e.1 e.2).indicator
      (fun x => (f x - markCnt w σ e / (n * (e.2 - e.1)))^2) x := by
  unfold markErr
  by_cases h : ∃ e ∈ P, x ∈ Ico e.1 e.2
  · obtain ⟨e, he, hx⟩ := h
    have h0 : ∀ d ∈ P, d ≠ e → x ∉ Ico d.1 d.2 := fun d hd hde hxd => by
      rcases (hP.sep d hd e he).resolve_left hde with h | h
      · exact hxd.2.not_ge (h.trans hx.1)
      · exact hx.2.not_ge (h.trans hxd.1)
    rw [Finset.sum_eq_single_of_mem e he fun d hd hde => indicator_of_notMem (h0 d hd hde) _,
      Finset.sum_eq_single_of_mem e he fun d hd hde => indicator_of_notMem (h0 d hd hde) _,
      indicator_of_mem hx, indicator_of_mem hx]
    ring
  · push Not at h
    rw [Finset.sum_eq_zero fun e he => indicator_of_notMem (h e he) _,
      Finset.sum_eq_zero fun e he => indicator_of_notMem (h e he) _]
    simp

private theorem ind_int {φ : ℝ → ℝ} (hφ : Continuous φ) (l r : ℝ) :
    Integrable ((Ico l r).indicator φ) :=
  (hφ.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self).integrable_indicator
    measurableSet_Ico

private theorem ind_eq {φ : ℝ → ℝ} (hlr : l ≤ r) :
    (∫ x, (Ico l r).indicator φ x) = ∫ x in l..r, φ x := by
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le hlr]

theorem markErr_int (hf : Continuous f) : Integrable (markErr f n w σ P) := by
  unfold markErr
  exact integrable_finsetSum _ fun e _ => ind_int (continuous_const.sub hf) _ _

theorem markErr_sq_int (hf : Continuous f) (hP : PartOn a c P) :
    Integrable fun x => markErr f n w σ P x ^ 2 := by
  simp_rw [markErr_sq hP]
  exact integrable_finsetSum _ fun e _ => ind_int ((hf.sub continuous_const).pow 2) _ _

/-- The squared error on any interval is at most the cost. -/
theorem markErr_cost (hf : Continuous f) (hP : PartOn a c P) (hxy : x ≤ y) :
    n * (∫ z in x..y, markErr f n w σ P z ^ 2) ≤ markCost f n w σ P := by
  rw [markCost, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [intervalIntegral.integral_of_le hxy]
  refine (setIntegral_le_integral (markErr_sq_int hf hP)
    (Eventually.of_forall fun _ => sq_nonneg _)).trans (le_of_eq ?_)
  simp_rw [markErr_sq hP]
  rw [integral_finsetSum P (f := fun (e : ℝ × ℝ) x => (Ico e.1 e.2).indicator
    (fun x => (f x - markCnt w σ e / (n * (e.2 - e.1)))^2) x)
    fun e _ => ind_int ((hf.sub continuous_const).pow 2) _ _]
  exact Finset.sum_congr rfl fun e he => ind_eq (hP.proper e he).2.1.le

/-- At a knot the integral of the error is the centred marked count. -/
theorem markErr_knot (hf : Continuous f) (hn : 0 < n) (hP : PartOn a c P) (ha : 0 ≤ a)
    {e : ℝ × ℝ} (he : e ∈ P) : n * (∫ x in (0:ℝ)..e.1, markErr f n w σ P x) =
      markBefore w σ e.1 - markBefore w σ a - n * ∫ x in a..e.1, f x := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpe := hP.proper e he
  have hL := hP.left_of he
  have h1 (d : ℝ × ℝ) (hd : d ∈ P) : n * (∫ x in (0:ℝ)..e.1, (Ico d.1 d.2).indicator
      (fun x => markCnt w σ d / (n * (d.2 - d.1)) - f x) x) =
      if d.2 ≤ e.1 then (markBefore w σ d.2 - markBefore w σ d.1) - n * ∫ x in d.1..d.2, f x
        else 0 := by
    have hpd := hP.proper d hd
    split_ifs with h
    · have h2 : (∫ x in (0:ℝ)..e.1, (Ico d.1 d.2).indicator
          (fun x => markCnt w σ d / (n * (d.2 - d.1)) - f x) x) =
          ∫ x in d.1..d.2, (markCnt w σ d / (n * (d.2 - d.1)) - f x) := by
        rw [intervalIntegral.integral_of_le (ha.trans hpe.1), ← integral_Ico_eq_integral_Ioc,
          setIntegral_indicator measurableSet_Ico,
          inter_eq_self_of_subset_right (Ico_subset_Ico (ha.trans hpd.1) h),
          integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hpd.2.1.le]
      have h3 := (sub_pos.mpr hpd.2.1).ne'
      rw [h2, intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const, ← markCnt_eq w σ hpd.2.1, smul_eq_mul]
      field_simp
    · have h2 : e.1 ≤ d.1 := by
        rcases hP.sep d hd e he with rfl | h4 | h4
        · exact le_rfl
        · exact absurd h4 h
        · exact hpe.2.1.le.trans h4
      rw [intervalIntegral.integral_of_le (ha.trans hpe.1), ← integral_Ico_eq_integral_Ioc,
        setIntegral_indicator measurableSet_Ico, show Ico 0 e.1 ∩ Ico d.1 d.2 = ∅ from ?_]
      · simp
      · ext z; simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false]; constructor
        · rintro ⟨h5, h6⟩; linarith [h5.2, h6.1]
        · exact False.elim
  unfold markErr
  rw [intervalIntegral.integral_finsetSum (s := P) (f := fun (d : ℝ × ℝ) x =>
    (Ico d.1 d.2).indicator (fun x => markCnt w σ d / (n * (d.2 - d.1)) - f x) x) fun d _ =>
    (ind_int (continuous_const.sub hf) _ _).intervalIntegrable, Finset.mul_sum,
    Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_sub_distrib,
    partOn_telescope (markBefore w σ) hL hpe.1, ← Finset.mul_sum,
    hL.sum_integral hpe.1 (hf.intervalIntegrable _ _)]

/-! ### The curve in the time of the law -/

/-- G has slope at least lo on [0,1]. -/
def MinSlope (G : ℝ → ℝ) (lo : ℝ) : Prop :=
  0 < lo ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → lo * (y - x) ≤ G y - G x

theorem MinSlope.lt (h : MinSlope G lo) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : G x < G y := by
  have h1 := h.2 x y hx hxy.le hy
  have h2 := mul_pos h.1 (sub_pos.mpr hxy)
  linarith

theorem MinSlope.inj (h : MinSlope G lo) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : G x = G y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd hxy (h.lt hx.1 h1 hy.2).ne
  · exact h1
  · exact absurd hxy (h.lt hy.1 h1 hx.2).ne'

/-- The integral of g from zero, as a function of the time G. -/
def timeCurve (G g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  open Classical in
  if h : ∃ x ∈ Icc (0:ℝ) 1, G x = t then √n * ∫ x in (0:ℝ)..h.choose, g x else 0

theorem timeCurve_eq {g : ℝ → ℝ} (h : MinSlope G lo) (hx : x ∈ Icc (0:ℝ) 1) :
    timeCurve G g n (G x) = √n * ∫ z in (0:ℝ)..x, g z := by
  have h1 : ∃ y ∈ Icc (0:ℝ) 1, G y = G x := ⟨x, hx, rfl⟩
  rw [timeCurve, dite_eq_left h1, h.inj h1.choose_spec.1 hx h1.choose_spec.2]

/-- The energy of the curve in the time G. -/
theorem timeCurve_energy {g : ℝ → ℝ} (h : MinSlope G lo) (hc : ContinuousOn G (Icc 0 1))
    (hg : Integrable g) (hg2 : Integrable fun x => g x ^ 2) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : HasEnergyOn (timeCurve G g n) (G x) (G y)
      (1/lo * (n * ∫ z in x..y, g z ^ 2)) := by
  have hlo := h.1
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · exact mul_nonneg (by positivity) (mul_nonneg hn
      (intervalIntegral.integral_nonneg_of_forall hxy fun _ => sq_nonneg _))
  intro ι _ s t hst
  have hsub : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx hy
  have hs := intermediate_value_Icc hxy (hc.mono hsub)
  have hp (i : ι) : ∃ p ∈ Icc x y, G p = s i :=
    hs ⟨hst.left i, (hst.lt i).le.trans (hst.right i)⟩
  have hq (i : ι) : ∃ q ∈ Icc x y, G q = t i :=
    hs ⟨(hst.left i).trans (hst.lt i).le, hst.right i⟩
  choose p hp hps using hp
  choose q hq hqt using hq
  have back {u v : ℝ} (hu : u ∈ Icc x y) (hv : v ∈ Icc x y) (huv : G u ≤ G v) : u ≤ v := by
    by_contra h1
    exact huv.not_gt (h.lt (hsub hv).1 (not_le.mp h1) (hsub hu).2)
  have hlt (i : ι) : p i < q i := by
    refine (back (hp i) (hq i) (by rw [hps, hqt]; exact (hst.lt i).le)).lt_of_ne fun h1 => ?_
    have h2 := hst.lt i
    rw [← hps, ← hqt, h1] at h2
    exact lt_irrefl _ h2
  have hpq : DisjointIntervals x y p q := ⟨fun i => (hp i).1, hlt, fun i => (hq i).2,
    fun i j hij => (hst.sep hij).imp (fun h1 => back (hq i) (hp j) (by rw [hps, hqt]; exact h1))
      fun h1 => back (hq j) (hp i) (by rw [hps, hqt]; exact h1)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hpq.sum_integral_le hxy hg2.intervalIntegrable fun _ => sq_nonneg _) hn)
    (by positivity : 0 ≤ 1/lo))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := integral_cauchy (hlt i) hg.intervalIntegrable hg2.intervalIntegrable
  have h2 := h.2 _ _ (hsub (hp i)).1 (hlt i).le (hsub (hq i)).2
  have h3 := h.lt (hsub (hp i)).1 (hlt i) (hsub (hq i)).2
  have h4 : (∫ z in (0:ℝ)..q i, g z) - ∫ z in (0:ℝ)..p i, g z = ∫ z in p i..q i, g z :=
    intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable
  have h5 : 0 ≤ ∫ z in p i..q i, g z ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (hlt i).le fun _ => sq_nonneg _
  rw [← hps, ← hqt, timeCurve_eq h (hsub (hp i)), timeCurve_eq h (hsub (hq i)), ← mul_sub, h4,
    mul_pow, Real.sq_sqrt hn, div_le_iff₀ (sub_pos.mpr h3)]
  have h6 : (q i - p i) * (∫ z in p i..q i, g z ^ 2) ≤
      1/lo * (G (q i) - G (p i)) * ∫ z in p i..q i, g z ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ h5
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hlo, mul_comm]; exact h2
  calc (n:ℝ) * (∫ z in p i..q i, g z)^2 ≤
      n * (1/lo * (G (q i) - G (p i)) * ∫ z in p i..q i, g z ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h6) hn
    _ = _ := by ring

/-! ### First observations -/

theorem markSet_ge (hx : x ∈ markSet σ l r) : l ≤ x := by
  have := hx.1
  split_ifs at this
  · exact this.le
  · exact this

theorem markSet_le (hx : x ∈ markSet σ l r) : x ≤ r := by
  have := hx.2
  split_ifs at this
  · exact this
  · exact this.le

/-- The first observation of an occupied bin. -/
theorem exists_first {e : ℝ × ℝ} (he : e ∈ markOcc w σ P) :
    ∃ t, (∃ i, w.2 i = t) ∧ t ∈ markSet σ e.1 e.2 ∧
      ∀ i, w.2 i ∈ markSet σ e.1 e.2 → t ≤ w.2 i := by
  classical
  have h := (Finset.mem_filter.mp he).2
  have h1 : (Finset.univ.filter fun i => w.2 i ∈ markSet σ e.1 e.2).Nonempty := by
    rw [← Finset.card_pos]
    unfold markCnt countIn at h
    rwa [Finset.card_filter]
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image _ w.2 h1
  exact ⟨w.2 i, ⟨i, rfl⟩, (Finset.mem_filter.mp hi).2, fun j hj => hm j (by simp [hj])⟩

theorem markSet_iff (hx : x ≤ r) (hσ : x < r ∨ σ r) :
    x ∈ markSet σ l r ↔ ¬ if σ l then x ≤ l else x < l := by
  have : if σ r then x ≤ r else x < r := by
    split_ifs with h
    · exact hx
    · exact hσ.resolve_right h
  constructor
  · intro h; have := h.1; split_ifs at * <;> simpa using this
  · intro h; refine ⟨?_, this⟩; split_ifs at * <;> simpa using h

/-- **The up-crossings of a marked partition.** The function g is any drift whose integral at the
left knots is the centred marked count in the time G. Then the first observations of the occupied
bins are up-crossings of the curve of g. -/
theorem exists_upSet_of {g : ℝ → ℝ} (h : MinSlope G lo) (hP : PartOn a c P) (hσc : σ c = false)
    (ha : 0 ≤ a) (hc : c ≤ 1) (hg : ∀ e ∈ P, n * (∫ x in (0:ℝ)..e.1, g x) =
      markBefore w σ e.1 - markBefore w σ a - n * (G e.1 - G a)) :
    ∃ s : Finset ℝ, ∃ k : ℝ → ℝ, ∃ C : ℝ, s.card = (markOcc w σ P).card ∧
      (∀ t ∈ s, t ∈ Ico a c) ∧ (∀ t ∈ s, k t ∈ Icc (0:ℝ) 1) ∧
      ∀ u, UpSet G n C w (timeCurve G g n) u s k := by
  classical
  have hO {e : ℝ × ℝ} (he : e ∈ markOcc w σ P) : e ∈ P := (Finset.mem_filter.mp he).1
  choose! φ h1 h2 h3 using fun (e : ℝ × ℝ) (he : e ∈ markOcc w σ P) => exists_first he
  -- later bins have later observations
  have key {e d : ℝ × ℝ} (he : e ∈ markOcc w σ P) (hd : d ∈ markOcc w σ P) (hed : e.2 ≤ d.1) :
      φ e < φ d := by
    have h4 := h2 e he
    have h5 := h2 d hd
    have h6 := markSet_le h4
    have h7 := markSet_ge h5
    refine (h6.trans (hed.trans h7)).lt_of_ne fun h8 => ?_
    have h9 : e.2 = d.1 := le_antisymm hed (by linarith)
    have h10 : φ e = d.1 := by linarith
    have h11 := h4.2
    have h12 := h5.1
    rw [← h8, h10] at h12
    rw [h10, h9] at h11
    split_ifs at h11 h12 <;> exact lt_irrefl _ (by assumption)
  have hinj : InjOn φ (markOcc w σ P) := fun e he d hd hed => by
    rcases hP.sep e (hO he) d (hO hd) with h4 | h4 | h4
    · exact h4
    · exact absurd hed (key he hd h4).ne
    · exact absurd hed (key hd he h4).ne'
  have hback : ∀ t ∈ (markOcc w σ P).image φ, ∃ e, e ∈ markOcc w σ P ∧ φ e = t :=
    fun t ht => by
      obtain ⟨e, he, h4⟩ := Finset.mem_image.mp ht
      exact ⟨e, he, h4⟩
  choose! β hβ hφ using hback
  have hac {e : ℝ × ℝ} (he : e ∈ markOcc w σ P) := hP.proper e (hO he)
  refine ⟨(markOcc w σ P).image φ, fun t => (β t).1, n * G a - markBefore w σ a,
    Finset.card_image_of_injOn hinj, fun t ht => ?_, fun t ht => ?_, fun u => ?_⟩
  · have h4 := h2 _ (hβ t ht)
    have h5 := hac (hβ t ht)
    rw [hφ t ht] at h4
    refine ⟨h5.1.trans (markSet_ge h4), (h5.2.2.lt_or_eq).elim
      (fun h6 => (markSet_le h4).trans_lt h6) fun h6 => ?_⟩
    have h7 := h4.2
    rw [h6, hσc] at h7
    simpa using h7
  · have h5 := hac (hβ t ht)
    exact ⟨ha.trans h5.1, by linarith⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht y hy hty => ?_, fun t ht i hi => ?_,
    fun t ht _ => ?_⟩
  · have := h1 _ (hβ t ht); rwa [hφ t ht] at this
  · have := markSet_ge (h2 _ (hβ t ht)); rwa [hφ t ht] at this
  · have h4 := h2 _ (hβ t ht)
    rw [hφ t ht] at h4
    rcases hP.sep _ (hO (hβ t ht)) _ (hO (hβ y hy)) with h5 | h5 | h5
    · rw [← hφ t ht, ← hφ y hy, h5] at hty; exact absurd hty (lt_irrefl _)
    · exact (markSet_le h4).trans h5
    · have := key (hβ y hy) (hβ t ht) h5
      rw [hφ t ht, hφ y hy] at this; exact absurd hty this.not_gt
  all_goals
    have h4 := h2 _ (hβ t ht)
    have h5 := h3 _ (hβ t ht)
    have h6 := hac (hβ t ht)
    rw [hφ t ht] at h4 h5
    have h7 := markSet_le h4
    have h8 (j : Fin w.1) (hj : w.2 j < t) :
        if σ (β t).1 then w.2 j ≤ (β t).1 else w.2 j < (β t).1 := by
      by_contra h9
      exact hj.not_ge (h5 j ((markSet_iff (hj.le.trans h7) (.inl (hj.trans_le h7))).mpr h9))
  · have h9 := h8 i hi
    split_ifs at h9
    · exact h9
    · exact h9.le
  · have h9 : OracleCount.before w t = markBefore w σ (β t).1 := by
      unfold OracleCount.before markBefore
      refine Finset.sum_congr rfl fun j _ => if_congr ⟨h8 j, fun h10 => ?_⟩ rfl rfl
      have h11 := h4.1
      split_ifs at h10 h11
      · exact h10.trans_lt h11
      · exact h10.trans_le h11
    have h10 := hg _ (hO (hβ t ht))
    rw [timeCurve_eq h ⟨ha.trans h6.1, by linarith⟩, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg n), h10, h9]
    ring

/-- The case of the error of the heights, for the time of the density itself. The energy of this
curve is at most 1/lo times the cost, window by window. -/
theorem exists_upSet (hf : Continuous f) (hn : 0 < n) (h : MinSlope G lo)
    (hG : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → G y - G x = ∫ z in x..y, f z)
    (hP : PartOn a c P) (hσc : σ c = false) (ha : 0 ≤ a) (hc : c ≤ 1) :
    ∃ s : Finset ℝ, ∃ k : ℝ → ℝ, ∃ C : ℝ, s.card = (markOcc w σ P).card ∧
      (∀ t ∈ s, t ∈ Ico a c) ∧ (∀ t ∈ s, k t ∈ Icc (0:ℝ) 1) ∧
      ∀ u, UpSet G n C w (timeCurve G (markErr f n w σ P) n) u s k :=
  exists_upSet_of h hP hσc ha hc fun e he => by
    have h1 := hP.proper e he
    rw [markErr_knot hf hn hP ha he, hG _ _ ha h1.1 (by linarith)]

end OracleCount.CLT
