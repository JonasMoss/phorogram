import Greedy.RatePotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# One good cut in every bin, for densities with finitely many regular pieces

A piece is regular if f' has one sign on it, and its values anywhere in a bin inside the piece are at
most K times its values in the middle third of the bin. If [0,1] is a union of finitely many regular
pieces, then in every bin, long or short, one noiseless cut takes a fixed share of the bias.

Proof. Let H be the primitive of f minus its mean. The bias is the integral of -H f'. Near the end of a
bin H is small if no cut is good. So a piece that reaches the end of the bin adds little, and the bias of f
on the piece alone is enough to pay for it. The other pieces lie inside the bin, and their widths are
fixed numbers. This replaces the three types of bins in the paper proof, and tips need no special care.
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyStuck

variable {f : ℝ → ℝ} {a c e e' K L : ℝ}

/-- f' has one sign on (e,e'), and in every bin inside its values are at most K times its values in
the middle third. -/
def Regular (f : ℝ → ℝ) (K e e' : ℝ) : Prop :=
  ∃ s : ℝ, s^2 = 1 ∧ (∀ x ∈ Ioo e e', 0 ≤ s * deriv f x) ∧
    ∀ p q, e ≤ p → p < q → q ≤ e' → ∀ y ∈ Ioo p q, ∀ x ∈ Ioo (p + (q-p)/3) (q - (q-p)/3),
      s * deriv f y ≤ K * (s * deriv f x)

variable (hf : Continuous f) (hL : ∀ x y, |f x - f y| ≤ L * |x - y|)

include hL in
theorem ac_of_lip (a c : ℝ) : AbsolutelyContinuousOnInterval f a c := by
  have hL0 : 0 ≤ L := by
    have := (abs_nonneg _).trans (hL 0 1); simpa using this
  have : LipschitzWith L.toNNReal f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]; exact hL x y
  exact this.lipschitzOnWith.absolutelyContinuousOnInterval

theorem tilt_ends (h : a < c) : tilt f a c a = 0 ∧ tilt f a c c = 0 := by
  have := (sub_pos.mpr h).ne'
  simp [tilt, div_self this]

include hf in
theorem tilt_deriv (a c u : ℝ) : HasDerivAt (tilt f a c) (f u - avg f a c) u := by
  have h1 : HasDerivAt (fun u => ∫ x in a..u, f x) (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h2 : HasDerivAt (fun u => (u-a)/(c-a) * ∫ x in a..c, f x)
      (1/(c-a) * ∫ x in a..c, f x) u := (((hasDerivAt_id' u).sub_const a).div_const _).mul_const _
  have h3 := h1.sub h2
  have e : f u - avg f a c = f u - 1/(c-a) * ∫ x in a..c, f x := by rw [avg]; ring
  rw [e]
  exact h3

include hf hL in
/-- Integration by parts. -/
theorem bias_parts (h : a < c) : bias f a c = -∫ x in a..c, tilt f a c x * deriv f x := by
  have hg : AbsolutelyContinuousOnInterval (fun x => f x - avg f a c) a c :=
    (ac_of_lip (f := fun x => f x - avg f a c) (L := L) (fun x y => by simpa using hL x y) a c)
  have hd : deriv (tilt f a c) = fun u => f u - avg f a c := funext fun u => (tilt_deriv hf a c u).deriv
  have ht : AbsolutelyContinuousOnInterval (tilt f a c) a c := by
    have : ContDiff ℝ 1 (tilt f a c) := contDiff_one_iff_deriv.mpr
      ⟨fun u => (tilt_deriv hf a c u).differentiableAt, by rw [hd]; fun_prop⟩
    exact this.contDiffOn.absolutelyContinuousOnInterval
  have := ht.integral_mul_deriv_eq_deriv_mul hg
  rw [(tilt_ends h).1, (tilt_ends h).2, hd] at this
  simp only [deriv_sub_const] at this
  rw [this, bias]
  simp only [zero_mul, sub_zero, zero_sub, neg_neg]
  exact intervalIntegral.integral_congr fun x _ => by ring

include hf in
/-- The mean is the best constant. -/
theorem bias_le_sq (h : a < c) (v : ℝ) : bias f a c ≤ ∫ x in a..c, (v - f x)^2 := by
  have := (sub_pos.mpr h)
  rw [bias_eq hf h, bin_eq (hf.intervalIntegrable _ _) ((hf.pow 2).intervalIntegrable _ _)]
  generalize (∫ x in a..c, f x) = I
  have h1 : v^2*(c-a) - 2*v*I + I^2/(c-a) = (v*(c-a) - I)^2/(c-a) := by field_simp; ring
  have h2 : 0 ≤ (v*(c-a) - I)^2/(c-a) := by positivity
  linarith

include hf hL in
/-- On a bin inside a regular piece the total variation is controlled by the bias. -/
theorem Regular.osc_le {p q s : ℝ} (hs : s^2 = 1) (h0 : ∀ x ∈ Ioo e e', 0 ≤ s * deriv f x)
    (h : ∀ p q, e ≤ p → p < q → q ≤ e' → ∀ y ∈ Ioo p q, ∀ x ∈ Ioo (p + (q-p)/3) (q - (q-p)/3),
      s * deriv f y ≤ K * (s * deriv f x)) (hp : e ≤ p) (hpq : p < q) (hq : q ≤ e') :
    (q-p) * (∫ x in p..q, s * deriv f x)^2 ≤ 108*K^2 * bias f p q := by
  set w := (q-p)/3 with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  have hqp : q - p = 3*w := by rw [hw]; ring
  have hi (u v : ℝ) : IntervalIntegrable (fun x => s * deriv f x) volume u v :=
    (ac_of_lip hL u v).intervalIntegrable_deriv.const_mul s
  have hftc (u v : ℝ) : ∫ x in u..v, s * deriv f x = s * f v - s * f u := by
    rw [intervalIntegral.integral_const_mul, (ac_of_lip hL u v).integral_deriv_eq_sub]; ring
  set I := ∫ x in (p+w)..(q-w), s * deriv f x with hI
  -- the variation is at most 3K times the variation over the middle third
  have h1 : ∀ y ∈ Ioo p q, w * (s * deriv f y) ≤ K * I := by
    intro y hy
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := p+w) (b := q-w)
      (by linarith) (f := fun _ => s * deriv f y) (g := fun x => K * (s * deriv f x))
      intervalIntegrable_const ((hi _ _).const_mul K) fun x hx => h p q hp hpq hq y hy x hx
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at this
    have e : q - w - (p+w) = w := by linarith
    rwa [e] at this
  have h2 : w * ∫ x in p..q, s * deriv f x ≤ 3*w*(K*I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hpq.le ((hi _ _).const_mul w)
      (intervalIntegrable_const (c := K*I)) h1).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hqp]
  have h3 : ∫ x in p..q, s * deriv f x ≤ 3*(K*I) := le_of_mul_le_mul_left (by linarith) hw0
  have hpos (u v : ℝ) (hu : p ≤ u) (huv : u ≤ v) (hv : v ≤ q) : 0 ≤ ∫ x in u..v, s * deriv f x := by
    refine (intervalIntegral.integral_zero (a := u) (b := v)).symm.trans_le
      (intervalIntegral.integral_mono_on_of_le_Ioo huv intervalIntegrable_const (hi _ _) fun x hx =>
        h0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hmono (u v : ℝ) (hu : p ≤ u) (huv : u ≤ v) (hv : v ≤ q) : s * f u ≤ s * f v := by
    have := hpos u v hu huv hv; rw [hftc] at this; linarith
  have hI0 : 0 ≤ I := hpos _ _ (by linarith) (by linarith) (by linarith)
  -- on one outer third f is at distance I/2 from its mean
  have hint (u v : ℝ) : IntervalIntegrable (fun x => (avg f p q - f x)^2) volume u v :=
    ((continuous_const.sub hf).pow 2).intervalIntegrable _ _
  have hthird (u : ℝ) (hu : p ≤ u) (hu' : u+w ≤ q)
      (hd : ∀ x ∈ Icc u (u+w), (I/2)^2 ≤ (avg f p q - f x)^2) : w*(I/2)^2 ≤ bias f p q := by
    have k1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : u ≤ u+w)
      intervalIntegrable_const (hint _ _) hd
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at k1
    exact k1.trans (intervalIntegral.integral_mono_interval hu (by linarith) hu'
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hint _ _))
  have hsq (x : ℝ) : (avg f p q - f x)^2 = (s * avg f p q - s * f x)^2 := by
    rw [← mul_sub, mul_pow, hs, one_mul]
  have hIv : I = s * f (q-w) - s * f (p+w) := hftc _ _
  have h4 : w*(I/2)^2 ≤ bias f p q := by
    rcases le_total ((s * f (q-w) + s * f (p+w))/2) (s * avg f p q) with hv | hv
    · refine hthird p le_rfl (by linarith) fun x hx => ?_
      have := hmono x (p+w) hx.1 hx.2 (by linarith)
      rw [hsq]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · refine hthird (q-w) (by linarith) (by linarith) fun x hx => ?_
      have := hmono (q-w) x (by linarith) hx.1 (by linarith [hx.2])
      rw [hsq, ← neg_sub, neg_sq]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h5 : (∫ x in p..q, s * deriv f x)^2 ≤ (3*(K*I))^2 :=
    pow_le_pow_left₀ (hpos _ _ le_rfl hpq.le le_rfl) h3 2
  rw [hqp]
  calc _ ≤ 3*w*(3*(K*I))^2 := by gcongr
    _ = 108*K^2*(w*(I/2)^2) := by ring
    _ ≤ _ := by gcongr

/-- [0,1] is cut into m regular pieces of width at least μ. -/
structure Pieces (f : ℝ → ℝ) (K μ : ℝ) (m : ℕ) (e : ℕ → ℝ) : Prop where
  first : e 0 = 0
  last : e m = 1
  wide : ∀ i < m, μ ≤ e (i+1) - e i
  regular : ∀ i < m, Regular f K (e i) (e (i+1))

include hf hL in
/-- In every bin one noiseless cut takes a fixed share of the bias. -/
theorem Pieces.oneCut {μ : ℝ} {m : ℕ} {e : ℕ → ℝ} (h : Pieces f K μ m e) (hK : 0 < K) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hm : 0 < m) : OneCut f (μ/(108*K^2*(m+1)^2)) := by
  intro a c h0 hac h1
  by_contra! hno
  set κ := μ/(108*K^2*(m+1)^2) with hκ
  have hκ0 : 0 < κ := by positivity
  set D := bias f a c with hD
  have hD0 : 0 ≤ D := bias_nonneg hac.le
  have hDpos : 0 < D := by
    obtain ⟨h2, h3⟩ : a < (a+c)/2 ∧ (a+c)/2 < c := ⟨by linarith, by linarith⟩
    have := (drop_nonneg (f := f) h2 h3).trans_lt (hno _ h2 h3)
    exact pos_of_mul_pos_right this hκ0.le
  -- H is small near the ends
  have hH (u : ℝ) (hu : a < u) (hu' : u < c) :
      tilt f a c u ^ 2 ≤ κ*D*(u-a) ∧ tilt f a c u ^ 2 ≤ κ*D*(c-u) := by
    have h2 := (hno u hu hu').le
    have hw := sub_pos.mpr hac
    have k1 := sub_pos.mpr hu
    have k2 := sub_pos.mpr hu'
    rw [drop, fac, div_mul_eq_mul_div, div_le_iff₀ (mul_pos k1 k2)] at h2
    have hk : 0 ≤ κ*D := by positivity
    constructor <;> refine le_of_mul_le_mul_left ?_ hw
    · refine h2.trans ?_
      nlinarith [mul_nonneg hk (mul_nonneg k1.le k1.le)]
    · refine h2.trans ?_
      nlinarith [mul_nonneg hk (mul_nonneg k2.le k2.le)]
  set R := D/(m+1) with hR
  have hR0 : 0 ≤ R := by positivity
  let t (i : ℕ) := clamp a c (e i)
  have hF (u v : ℝ) : IntervalIntegrable (fun x => -(tilt f a c x * deriv f x)) volume u v := by
    have hc : Continuous (tilt f a c) :=
      continuous_iff_continuousAt.mpr fun u => (tilt_deriv hf a c u).continuousAt
    exact ((ac_of_lip hL u v).intervalIntegrable_deriv.continuousOn_mul hc.continuousOn).neg
  -- one piece
  have key (i : ℕ) (hi : i < m) : ∫ x in t i..t (i+1), -(tilt f a c x * deriv f x) ≤ R := by
    have hwide := h.wide i hi
    have hle : t i ≤ t (i+1) := clamp_mono a c (by linarith)
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same]; exact hR0
    have hta : a ≤ t i := le_max_left _ _
    have htc : t (i+1) ≤ c := max_le hac.le (min_le_left _ _)
    have h3 : e i ≤ t i := by
      by_contra! hc
      have h4 : t i = max a (min c (e i)) := rfl
      have h5 : min c (e i) < e i := (le_max_right _ _).trans_lt (h4 ▸ hc)
      have h6 : c < e i := by
        by_contra! h7; rw [min_eq_right h7] at h5; exact h5.false
      have h7 : t i = c := by rw [h4, min_eq_left h6.le, max_eq_right hac.le]
      linarith
    have h4 : t (i+1) ≤ e (i+1) := by
      by_contra! hc
      have h4 : t (i+1) = max a (min c (e (i+1))) := rfl
      rcases max_choice a (min c (e (i+1))) with h5 | h5
      · rw [h4, h5] at hlt; linarith
      · rw [h4, h5] at hc; exact hc.not_ge (min_le_right _ _)
    set p := t i
    set q := t (i+1)
    have hw : 0 < q - p := sub_pos.mpr hlt
    -- H^2 is at most κ D (q-p)/μ on the piece
    have h5 : ∀ x ∈ Ioo p q, tilt f a c x ^ 2 ≤ κ*D*(q-p)/μ := by
      intro x hx
      obtain ⟨k1, k2⟩ := hH x (hta.trans_lt hx.1) (hx.2.trans_le htc)
      have hk : 0 ≤ κ*D := by positivity
      have k3 : κ*D*(q-p) ≤ κ*D*(q-p)/μ := by
        rw [le_div_iff₀ hμ]; exact mul_le_of_le_one_right (by positivity) hμ1
      by_cases hpa : p = a
      · refine k1.trans (le_trans ?_ k3)
        exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) hk
      by_cases hqc : q = c
      · refine k2.trans (le_trans ?_ k3)
        exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) hk
      -- the piece lies inside the bin
      have k4 : p ≤ e i := by
        have h6 : p = max a (min c (e i)) := rfl
        rcases max_choice a (min c (e i)) with h7 | h7
        · exact absurd (h6.trans h7) hpa
        · rw [h6, h7]; exact min_le_right _ _
      have k5 : e (i+1) ≤ q := by
        have h6 : q = max a (min c (e (i+1))) := rfl
        rcases le_total c (e (i+1)) with h7 | h7
        · exact absurd (by rw [h6, min_eq_left h7, max_eq_right hac.le]) hqc
        · rw [h6, min_eq_right h7]; exact le_max_right _ _
      have k6 : 1 ≤ (q-p)/μ := (one_le_div hμ).mpr (by linarith)
      refine k1.trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) hk
    obtain ⟨s, hs, hs0, hsK⟩ := h.regular i hi
    have h6 := Regular.osc_le hf hL hs hs0 hsK h3 hlt h4
    set V := ∫ x in p..q, s * deriv f x with hV
    set Q := √(κ*D*(q-p)/μ) with hQ
    have hi' : IntervalIntegrable (fun x => s * deriv f x) volume p q :=
      (ac_of_lip hL p q).intervalIntegrable_deriv.const_mul s
    have h7 : ∫ x in p..q, -(tilt f a c x * deriv f x) ≤ Q * V := by
      rw [hV, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on_of_le_Ioo hlt.le (hF _ _) (hi'.const_mul Q) ?_
      intro x hx
      have k1 := hs0 x ⟨h3.trans_lt hx.1, hx.2.trans_le h4⟩
      have k2 : |tilt f a c x| ≤ Q := Real.abs_le_sqrt (h5 x hx)
      have k3 : |s| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hs]; norm_num
      calc _ ≤ |tilt f a c x * deriv f x| := neg_le_abs _
        _ = |tilt f a c x| * (s * deriv f x) := by
          rw [abs_mul, ← abs_of_nonneg k1, abs_mul, k3, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right k2 k1
    refine h7.trans (abs_le_of_sq_le_sq' ?_ hR0).2
    have h8 : bias f p q ≤ D := (bias_le_sq hf hlt (avg f a c)).trans
      (intervalIntegral.integral_mono_interval hta hlt.le htc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (((continuous_const.sub hf).pow 2).intervalIntegrable _ _))
    calc (Q*V)^2 = κ*D/μ * ((q-p)*V^2) := by rw [mul_pow, hQ, Real.sq_sqrt (by positivity)]; ring
      _ ≤ κ*D/μ * (108*K^2*D) := mul_le_mul_of_nonneg_left (h6.trans (by gcongr)) (by positivity)
      _ = R^2 := by rw [hκ, hR]; field_simp
  have hsum : D = ∑ i ∈ Finset.range m, ∫ x in t i..t (i+1), -(tilt f a c x * deriv f x) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => hF _ _, hD, bias_parts hf hL hac,
      intervalIntegral.integral_neg]
    have e1 : t 0 = a := by
      change max a (min c (e 0)) = a
      rw [h.first, min_eq_right (h0.trans hac.le), max_eq_left h0]
    have e2 : t m = c := by
      change max a (min c (e m)) = c
      rw [h.last, min_eq_left h1, max_eq_right hac.le]
    rw [e1, e2]
  have hle : D ≤ m * R := by
    refine hsum.trans_le ((Finset.sum_le_card_nsmul _ _ R fun i hi => key i (Finset.mem_range.mp hi)).trans_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]
  have : (m:ℝ) * R < D := by
    rw [hR, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

end GreedyStuck
