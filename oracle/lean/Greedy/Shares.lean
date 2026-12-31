import Greedy.StuckSample
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Without noise, greedy children have nearly equal shares

Theorem 2, first part, of oracle/entries/greedy.md, and Theorem 1(a) of
oracle/notes/greedy-one-bin.md. The best noiseless cut of a bin lies close to the middle and
leaves nearly one half of the integral of |f'|^(2/3) on each side.
-/

open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace GreedyShares

/-- Squared error of the best constant on [a,c], which is the mean of f. -/
def bias (f : ℝ → ℝ) (a c : ℝ) : ℝ := ∫ x in a..c, ((∫ y in a..c, f y)/(c-a) - f x)^2

/-- The cut u of the bin [a,c] is at least as good as every other cut. There is no noise: each
piece gets the true mean of f as its height. -/
def BestCut (f : ℝ → ℝ) (a c u : ℝ) : Prop :=
  u ∈ Ioo a c ∧ ∀ v ∈ Ioo a c, bias f a u + bias f u c ≤ bias f a v + bias f v c

/-- The part of the integral of |f'|^(2/3) over [a,c] that lies left of u. Here g is f'. -/
def share (g : ℝ → ℝ) (a u c : ℝ) : ℝ :=
  (∫ x in a..u, |g x| ^ (2/3:ℝ)) / ∫ x in a..c, |g x| ^ (2/3:ℝ)

variable {f g : ℝ → ℝ} {a c u K α β : ℝ}

theorem bias_eq (hac : a < c) (hf : ContinuousOn f (Icc a c)) :
    bias f a c = (∫ x in a..c, f x ^ 2) - (∫ x in a..c, f x)^2/(c-a) := by
  rw [← uIcc_of_le hac.le] at hf
  have h := (sub_pos.mpr hac).ne'
  rw [bias, GreedyStuck.bin_eq hf.intervalIntegrable (hf.pow 2).intervalIntegrable]
  field_simp
  ring

/-- What a cut must make large. -/
def score (f : ℝ → ℝ) (a c v : ℝ) : ℝ :=
  (∫ x in a..v, f x)^2/(v-a) + (∫ x in v..c, f x)^2/(c-v)

theorem cut_eq (hf : ContinuousOn f (Icc a c)) {v : ℝ} (hv : v ∈ Ioo a c) :
    bias f a v + bias f v c = (∫ x in a..c, f x ^ 2) - score f a c v := by
  have h1 := hf.mono (Icc_subset_Icc le_rfl hv.2.le)
  have h2 := hf.mono (Icc_subset_Icc hv.1.le le_rfl)
  rw [bias_eq hv.1 h1, bias_eq hv.2 h2]
  rw [← uIcc_of_le hv.1.le] at h1
  rw [← uIcc_of_le hv.2.le] at h2
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h1.pow 2).intervalIntegrable (h2.pow 2).intervalIntegrable
  simp only [Pi.pow_apply] at h
  rw [← h, score]
  ring

theorem BestCut.score_max (h : BestCut f a c u) (hf : ContinuousOn f (Icc a c)) {v : ℝ}
    (hv : v ∈ Ioo a c) : score f a c v ≤ score f a c u := by
  have := h.2 v hv
  rw [cut_eq hf hv, cut_eq hf h.1] at this
  linarith

/-- At the best cut, f is the average of the two means, unless the means agree. -/
theorem BestCut.first_order (h : BestCut f a c u) (hf : ContinuousOn f (Icc a c))
    (hne : (∫ x in a..u, f x)/(u-a) ≠ (∫ x in u..c, f x)/(c-u)) :
    2 * f u = (∫ x in a..u, f x)/(u-a) + (∫ x in u..c, f x)/(c-u) := by
  obtain ⟨⟨hau, huc⟩, _⟩ := id h
  have e1 := (sub_pos.mpr hau).ne'
  have e2 := (sub_pos.mpr huc).ne'
  have hn : Icc a c ∈ 𝓝 u := Icc_mem_nhds hau huc
  have hcont := hf.continuousAt hn
  have hm : StronglyMeasurableAtFilter f (𝓝 u) :=
    (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u ⟨hau, huc⟩
  have i1 : IntervalIntegrable f volume a u :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hau.le]; exact hf.mono (Icc_subset_Icc le_rfl huc.le))
  have i2 : IntervalIntegrable f volume u c :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le huc.le]; exact hf.mono (Icc_subset_Icc hau.le le_rfl))
  have d1 := intervalIntegral.integral_hasDerivAt_right i1 hm hcont
  have d2 := intervalIntegral.integral_hasDerivAt_left i2 hm hcont
  have D := ((d1.pow 2).div ((hasDerivAt_id u).sub_const a) e1).add
    ((d2.pow 2).div ((hasDerivAt_id u).const_sub c) e2)
  have hmax : IsLocalMax (score f a c) u := by
    filter_upwards [Ioo_mem_nhds hau huc] with v hv using h.score_max hf hv
  have hz := hmax.hasDerivAt_eq_zero D
  set S := ∫ x in a..u, f x
  set R := ∫ x in u..c, f x
  have hz' : (S/(u-a) - R/(c-u)) * (2*f u - (S/(u-a) + R/(c-u))) = 0 := by
    rw [← hz]
    simp only [id, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring
  rcases mul_eq_zero.mp hz' with h' | h'
  · exact absurd (sub_eq_zero.mp h') hne
  · linarith

/-- The mean of f on a piece, if f is a line up to e. -/
theorem mean_near {z y b e s t : ℝ} (hst : s < t) (hf : ContinuousOn f (Icc s t))
    (h : ∀ x ∈ Icc s t, |f x - (y + b*(x-z))| ≤ e) :
    |(∫ x in s..t, f x)/(t-s) - (y + b*((s+t)/2-z))| ≤ e := by
  have hp := sub_pos.mpr hst
  rw [← uIcc_of_le hst.le] at hf
  have hl : ∫ x in s..t, (y + b*(x-z)) = (t-s)*(y + b*((s+t)/2-z)) := by
    have : (fun x => y + b*(x-z)) = fun x => (y-b*z) + b*x := by ext x; ring
    rw [this, intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  have hi : IntervalIntegrable (fun x => y + b*(x-z)) volume s t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun x => f x - (y + b*(x-z))) (C := e) fun x hx => by
      rw [uIoc_of_le hst.le] at hx
      exact h x ⟨hx.1.le, hx.2⟩
  rw [intervalIntegral.integral_sub hf.intervalIntegrable hi, hl, Real.norm_eq_abs,
    abs_of_pos hp] at hb
  rw [show (∫ x in s..t, f x)/(t-s) - (y + b*((s+t)/2-z)) =
    ((∫ x in s..t, f x) - (t-s)*(y + b*((s+t)/2-z)))/(t-s) by field_simp, abs_div, abs_of_pos hp,
    div_le_iff₀ hp]
  exact hb

/-- The best cut is close to the middle. -/
theorem cut_near_middle (hα : 0 < α) (hβ : 0 < β) (hK : 0 ≤ K)
    (hd : ∀ x ∈ Icc a c, HasDerivWithinAt f (g x) (Icc a c) x)
    (hg : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, |g x - g y| ≤ K*|x-y|^α)
    (hb : ∀ x ∈ Icc a c, β ≤ |g x|) (h : BestCut f a c u) :
    |u - (a+c)/2| ≤ 4*(K*(c-a)^α/β)*(c-a) := by
  obtain ⟨hau, huc⟩ := h.1
  have hw : 0 < c-a := by linarith
  set z := (a+c)/2 with hz
  have hzm : z ∈ Icc a c := by constructor <;> rw [hz] <;> linarith
  set η := K*(c-a)^α/β with hη
  have hη0 : 0 ≤ η := by positivity
  have hP : K*(c-a)^α = η*β := by rw [hη]; field_simp
  have half : |u-z| ≤ (c-a)/2 := abs_le.mpr (by constructor <;> rw [hz] <;> linarith)
  rcases le_or_gt (1/8) η with hbig | hsmall
  · nlinarith
  have hf : ContinuousOn f (Icc a c) := fun x hx => (hd x hx).continuousWithinAt
  have hbz := hb z hzm
  have near (x) (hx : x ∈ Icc a c) : |g x - g z| ≤ η*β := by
    rw [← hP]
    refine (hg x hx z hzm).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact Real.rpow_le_rpow (abs_nonneg _)
      (abs_le.mpr (by constructor <;> linarith [hx.1, hx.2, hzm.1, hzm.2])) hα.le
  let e := η*β*(c-a)
  have taylor (x) (hx : x ∈ Icc a c) : |f x - (f z + g z*(x-z))| ≤ e := by
    have := (convex_Icc a c).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => f x - g z*x) (f' := fun x => g x - g z) (C := η*β)
      (fun x hx => ((hd x hx).sub ((hasDerivWithinAt_id x _).const_mul (g z))).congr_deriv (by simp))
      near hzm hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [show f x - (f z + g z*(x-z)) = f x - g z*x - (f z - g z*z) by ring]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact abs_le.mpr (by constructor <;> linarith [hx.1, hx.2, hzm.1, hzm.2])
  have m1 := mean_near hau (hf.mono (Icc_subset_Icc le_rfl huc.le))
    fun x hx => taylor x ⟨hx.1, hx.2.trans huc.le⟩
  have m2 := mean_near huc (hf.mono (Icc_subset_Icc hau.le le_rfl))
    fun x hx => taylor x ⟨hau.le.trans hx.1, hx.2⟩
  have m3 := taylor u ⟨hau.le, huc.le⟩
  have he : e*8 < |g z| * (c-a) := by
    have : η*β*8 < |g z| := by nlinarith
    calc e*8 = η*β*8*(c-a) := by unfold e; ring
      _ < _ := by gcongr
  have hne : (∫ x in a..u, f x)/(u-a) ≠ (∫ x in u..c, f x)/(c-u) := by
    intro hE
    rw [hE] at m1
    have h1 : |g z*((c-a)/2)| ≤ 2*e := by
      have := abs_sub_le (f z + g z*((u+c)/2-z)) ((∫ x in u..c, f x)/(c-u)) (f z + g z*((a+u)/2-z))
      rw [abs_sub_comm] at m2
      rw [show g z*((c-a)/2) = (f z + g z*((u+c)/2-z)) - (f z + g z*((a+u)/2-z)) by ring]
      linarith
    rw [abs_mul, abs_of_pos (show 0 < (c-a)/2 by linarith)] at h1
    have : 0 ≤ e := by unfold e; positivity
    linarith
  have fo := h.first_order hf hne
  have key : |g z*(u-z)| ≤ 4*e := by
    have ez : g z*((a+u)/2-z) + g z*((u+c)/2-z) = g z*(u-z) := by rw [hz]; ring
    rw [abs_le] at m1 m2 m3 ⊢
    constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]
  rw [abs_mul] at key
  have h1 : β*|u-z| ≤ 4*e := (mul_le_mul_of_nonneg_right hbz (abs_nonneg _)).trans key
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) hβ
  unfold e; ring

theorem holder_continuous {S : Set ℝ} (hα : 0 < α)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ K*|x-y|^α) : ContinuousOn g S := by
  intro x hx
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun y => K*|y-x|^α) (𝓝[S] x) (𝓝 0) := by
    have : ContinuousAt (fun y => K*|y-x|^α) x :=
      (((continuous_id.sub continuous_const).abs.rpow_const fun _ => Or.inr hα.le).const_mul
        K).continuousAt
    have h2 := this.tendsto
    simp only [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hg y hy x hx

theorem rpow_near {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hs' : s ≤ 1) : |t^s - 1| ≤ |t-1| := by
  rcases le_total 1 t with h | h
  · have h1 := Real.one_le_rpow h hs
    have h2 := Real.rpow_le_rpow_of_exponent_le h hs'
    rw [Real.rpow_one] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have h1 := Real.rpow_le_one ht.le h hs
    have h2 := Real.rpow_le_rpow_of_exponent_ge ht h hs'
    rw [Real.rpow_one] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

theorem share_unit (hg : ContinuousOn g (Icc a c)) (hu : u ∈ Icc a c) :
    |share g a u c - 1/2| ≤ 1/2 := by
  have hG : ContinuousOn (fun x => |g x|^(2/3:ℝ)) (Icc a c) :=
    hg.abs.rpow_const fun _ _ => Or.inr (by norm_num)
  have i1 : IntervalIntegrable (fun x => |g x|^(2/3:ℝ)) volume a u :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hu.1]; exact hG.mono (Icc_subset_Icc le_rfl hu.2))
  have i2 : IntervalIntegrable (fun x => |g x|^(2/3:ℝ)) volume u c :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hu.2]; exact hG.mono (Icc_subset_Icc hu.1 le_rfl))
  have p1 : 0 ≤ ∫ x in a..u, |g x|^(2/3:ℝ) :=
    intervalIntegral.integral_nonneg hu.1 fun x _ => by positivity
  have p2 : 0 ≤ ∫ x in u..c, |g x|^(2/3:ℝ) :=
    intervalIntegral.integral_nonneg hu.2 fun x _ => by positivity
  have h1 : share g a u c ≤ 1 := by
    unfold share
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have h0 : 0 ≤ share g a u c := by
    unfold share
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    positivity
  exact abs_le.mpr (by constructor <;> linarith)

/-- **Nearly equal shares, with a constant.** The slope g = f' is Hölder continuous with exponent
α and constant K on the bin, and |f'| ≥ β there. Then the share left of the best cut differs from
one half by at most 9 (K/β) times the width to the power α. -/
theorem share_near_half (hα : 0 < α) (hβ : 0 < β) (hK : 0 ≤ K)
    (hd : ∀ x ∈ Icc a c, HasDerivWithinAt f (g x) (Icc a c) x)
    (hg : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, |g x - g y| ≤ K*|x-y|^α)
    (hb : ∀ x ∈ Icc a c, β ≤ |g x|) (h : BestCut f a c u) :
    |share g a u c - 1/2| ≤ 9*(K*(c-a)^α/β) := by
  obtain ⟨hau, huc⟩ := h.1
  have hmid := cut_near_middle hα hβ hK hd hg hb h
  have hw : 0 < c-a := by linarith
  set z := (a+c)/2 with hz
  have hzm : z ∈ Icc a c := by constructor <;> rw [hz] <;> linarith
  set η := K*(c-a)^α/β with hη
  have hη0 : 0 ≤ η := by positivity
  have hP : K*(c-a)^α = η*β := by rw [hη]; field_simp
  have hcont := holder_continuous hα hg
  rcases le_or_gt (1/8) η with hbig | hsmall
  · exact (share_unit hcont ⟨hau.le, huc.le⟩).trans (by linarith)
  have hbz := hb z hzm
  have hbz0 : 0 < |g z| := hβ.trans_le hbz
  set G := fun x => |g x|^(2/3:ℝ) with hGdef
  set B := G z
  have hB : 0 < B := Real.rpow_pos_of_pos hbz0 _
  have near (x) (hx : x ∈ Icc a c) : |G x - B| ≤ η*B := by
    have h1 : |g x - g z| ≤ η*β := by
      rw [← hP]
      refine (hg x hx z hzm).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact Real.rpow_le_rpow (abs_nonneg _)
        (abs_le.mpr (by constructor <;> linarith [hx.1, hx.2, hzm.1, hzm.2])) hα.le
    have hgx : 0 < |g x| := hβ.trans_le (hb x hx)
    have h2 := rpow_near (div_pos hgx hbz0) (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)
    rw [Real.div_rpow hgx.le hbz0.le] at h2
    have h3 : |(|g x|/|g z|) - 1| ≤ η := by
      rw [div_sub_one hbz0.ne', abs_div, abs_abs, div_le_iff₀ hbz0]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (h1.trans (by gcongr))
    have h4 : |G x/B - 1| ≤ η := h2.trans h3
    rwa [div_sub_one hB.ne', abs_div, abs_of_pos hB, div_le_iff₀ hB] at h4
  have hGc : ContinuousOn G (Icc a c) := hcont.abs.rpow_const fun _ _ => Or.inr (by norm_num)
  have piece {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ c) :
      IntervalIntegrable G volume s t ∧ |(∫ x in s..t, G x) - (t-s)*B| ≤ η*B*(t-s) := by
    have hi : IntervalIntegrable G volume s t := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hst]; exact hGc.mono (Icc_subset_Icc hs ht))
    refine ⟨hi, ?_⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (f := fun x => G x - B) (C := η*B) fun x hx => by
        rw [uIoc_of_le hst] at hx
        exact near x ⟨hs.trans hx.1.le, hx.2.trans ht⟩
    rwa [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at this
  obtain ⟨i1, b1⟩ := piece le_rfl hau.le huc.le
  obtain ⟨i2, b2⟩ := piece hau.le huc.le le_rfl
  rw [abs_le] at b1 b2 hmid
  set P := ∫ x in a..u, G x
  set Q := ∫ x in u..c, G x
  have hsum : (∫ x in a..c, G x) = P + Q :=
    (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
  have hPQ : (c-a)*B*(1-η) ≤ P+Q := by linarith [b1.1, b2.1]
  have hpos : 0 < P+Q := lt_of_lt_of_le (by have : 0 < 1-η := by linarith
                                            positivity) hPQ
  have hdiff : |P-Q| ≤ 9*η*((c-a)*B) := by
    have h1 : |(u-z)*B| ≤ 4*η*(c-a)*B := by
      rw [abs_mul, abs_of_pos hB]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hmid) hB.le
    rw [abs_le] at h1 ⊢
    have e1 : (u-a)*B - (c-u)*B = 2*((u-z)*B) := by rw [hz]; ring
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, h1.1, h1.2]
  change |P / (∫ x in a..c, G x) - 1/2| ≤ _
  rw [hsum, show P/(P+Q) - 1/2 = (P-Q)/(2*(P+Q)) by field_simp; ring, abs_div,
    abs_of_pos (show 0 < 2*(P+Q) by linarith), div_le_iff₀ (by linarith)]
  refine hdiff.trans ?_
  have : (c-a)*B ≤ 2*(P+Q) := by
    have h2 : 0 < (c-a)*B := by positivity
    nlinarith
  calc _ ≤ 9*η*(2*(P+Q)) := by gcongr
    _ = _ := by ring

/-- A continuous function has a best cut on every bin. -/
theorem exists_bestCut (hac : a < c) (hf : ContinuousOn f (Icc a c)) : ∃ u, BestCut f a c u := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hac.le⟩)
  have hii {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) : IntervalIntegrable f volume s t :=
    (hf.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have ha : a ∈ Icc a c := ⟨le_rfl, hac.le⟩
  have hc : c ∈ Icc a c := ⟨hac.le, le_rfl⟩
  have bound {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) : |∫ x in s..t, f x| ≤ M*|t-s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hM x (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hx))
  have prim : ContinuousOn (fun v => ∫ x in a..v, f x) (Icc a c) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (hf.integrableOn_Icc.mono_set (uIcc_of_le hac.le).subset)
    rwa [uIcc_of_le hac.le] at this
  have prim' : ContinuousOn (fun v => ∫ x in v..c, f x) (Icc a c) := by
    refine (continuousOn_const (c := ∫ x in a..c, f x) |>.sub prim).congr fun v hv => ?_
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hii ha hv) (hii hv hc))
  have quot {F : ℝ → ℝ} {p : ℝ} (hF : ContinuousOn F (Icc a c))
      (hb : ∀ v ∈ Icc a c, |F v| ≤ M*|v-p|) :
      ContinuousOn (fun v => F v^2/|v-p|) (Icc a c) := by
    intro v hv
    by_cases h : v = p
    · subst h
      have e0 : F v^2/|v-v| = 0 := by simp
      change Tendsto _ _ (𝓝 (F v^2/|v-v|))
      rw [e0]
      have h0 : Tendsto (fun y => M^2*|y-v|) (𝓝[Icc a c] v) (𝓝 0) := by
        have : Continuous fun y => M^2*|y-v| := by fun_prop
        have h2 := this.tendsto v
        simp only [sub_self, abs_zero, mul_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h0
      filter_upwards [self_mem_nhdsWithin] with y hy
      refine div_le_of_le_mul₀ (abs_nonneg _) (by positivity) ?_
      have := pow_le_pow_left₀ (abs_nonneg _) (hb y hy) 2
      rw [sq_abs] at this
      exact this.trans_eq (by ring)
    · exact ((hF v hv).pow 2).div (by fun_prop) (abs_pos.mpr (sub_ne_zero.mpr h)).ne'
  let S (v : ℝ) := (∫ x in a..v, f x)^2/|v-a| + (∫ x in v..c, f x)^2/|v-c|
  have hS : ContinuousOn S (Icc a c) :=
    (quot prim fun v hv => bound ha hv).add
      (quot prim' fun v hv => (bound hv hc).trans_eq (by rw [abs_sub_comm]))
  have eS (v) (hv : v ∈ Ioo a c) : S v = score f a c v := by
    simp only [S, score]
    rw [abs_of_pos (sub_pos.mpr hv.1), abs_sub_comm v c, abs_of_pos (sub_pos.mpr hv.2)]
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩ hS
  -- a maximum at an end is matched by every inner point
  have ends (v) (hv : v ∈ Ioo a c) : (∫ x in a..c, f x)^2/(c-a) ≤ S v := by
    rw [eS v hv, score, ← intervalIntegral.integral_add_adjacent_intervals
      (hii ha ⟨hv.1.le, hv.2.le⟩) (hii ⟨hv.1.le, hv.2.le⟩ hc)]
    have p1 := sub_pos.mpr hv.1
    have p2 := sub_pos.mpr hv.2
    have p3 := sub_pos.mpr hac
    generalize (∫ x in a..v, f x) = P
    generalize (∫ x in v..c, f x) = Q
    rw [div_add_div _ _ p1.ne' p2.ne', div_le_div_iff₀ p3 (mul_pos p1 p2)]
    nlinarith [sq_nonneg (P*(c-v) - Q*(v-a))]
  have hin : ∃ u ∈ Ioo a c, ∀ v ∈ Ioo a c, S v ≤ S u := by
    by_cases h : u ∈ Ioo a c
    · exact ⟨u, h, fun v hv => hmax (Ioo_subset_Icc_self hv)⟩
    · have hmid : (a+c)/2 ∈ Ioo a c := by constructor <;> linarith
      refine ⟨_, hmid, fun v hv => (hmax (Ioo_subset_Icc_self hv)).trans (le_trans ?_ (ends _ hmid))⟩
      have : u = a ∨ u = c := by
        by_contra! h'
        exact h ⟨lt_of_le_of_ne hu.1 (Ne.symm h'.1), lt_of_le_of_ne hu.2 h'.2⟩
      rcases this with rfl | rfl
      · simp [S, abs_sub_comm u c, abs_of_pos (sub_pos.mpr hac)]
      · simp [S, abs_of_pos (sub_pos.mpr hac)]
  obtain ⟨w, hw, hwm⟩ := hin
  refine ⟨w, hw, fun v hv => ?_⟩
  rw [cut_eq hf hw, cut_eq hf hv, ← eS w hw, ← eS v hv]
  linarith [hwm v hv]

/-- **Greedy children have nearly equal shares** (Theorem 2, first part, of
oracle/entries/greedy.md). Let f' be Hölder continuous with exponent α and not zero on the bin
[A,D]. There is one constant C for all bins [a,c] inside [A,D]: every best noiseless cut u of
[a,c] is within C w^(1+α) of the middle, and leaves shares 1/2 ± C w^α, where w = c - a. -/
theorem equal_shares {A D : ℝ} (hα : 0 < α)
    (hd : ∀ x ∈ Icc A D, HasDerivWithinAt f (g x) (Icc A D) x)
    (hg : ∀ x ∈ Icc A D, ∀ y ∈ Icc A D, |g x - g y| ≤ K*|x-y|^α)
    (h0 : ∀ x ∈ Icc A D, g x ≠ 0) :
    ∃ C : ℝ, ∀ a c u, A ≤ a → a < c → c ≤ D → BestCut f a c u →
      |u - (a+c)/2| ≤ C*(c-a)^(1+α) ∧ |share g a u c - 1/2| ≤ C*(c-a)^α := by
  rcases lt_or_ge D A with hDA | hAD
  · exact ⟨0, fun a c u h1 h2 h3 => by linarith⟩
  have hK' : ∀ x ∈ Icc A D, ∀ y ∈ Icc A D, |g x - g y| ≤ |K| * |x-y|^α := fun x hx y hy =>
    (hg x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have hcont := holder_continuous hα hg
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨A, le_rfl, hAD⟩ hcont.abs
  have hβ : 0 < |g p| := abs_pos.mpr (h0 p hp)
  refine ⟨9*(|K|/|g p|), fun a c u ha hac hc hu => ?_⟩
  have hs : Icc a c ⊆ Icc A D := Icc_subset_Icc ha hc
  have hd' : ∀ x ∈ Icc a c, HasDerivWithinAt f (g x) (Icc a c) x := fun x hx =>
    (hd x (hs hx)).mono hs
  have hg' : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, |g x - g y| ≤ |K| * |x-y|^α := fun x hx y hy =>
    hK' x (hs hx) y (hs hy)
  have hb' : ∀ x ∈ Icc a c, |g p| ≤ |g x| := fun x hx => hmin (hs hx)
  have hw : 0 < c-a := sub_pos.mpr hac
  constructor
  · refine (cut_near_middle hα hβ (abs_nonneg K) hd' hg' hb' hu).trans ?_
    rw [Real.rpow_add hw, Real.rpow_one]
    have : 0 ≤ |K| * (c-a)^α/|g p| * (c-a) := by positivity
    calc _ ≤ 9*(|K| * (c-a)^α/|g p| * (c-a)) := by linarith
      _ = _ := by ring
  · exact (share_near_half hα hβ (abs_nonneg K) hd' hg' hb' hu).trans_eq (by ring)

end GreedyShares
