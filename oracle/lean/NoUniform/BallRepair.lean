module

public import NoUniform.Repair
import Mathlib.Tactic

/-! # The change of a partition in one window of an interval

The same as in `Repair`, but the density has the right shape on an interval [lo,hi] only, and the
count errors are controlled there only. So the partition must have two knots that keep the bins at
the window inside [lo,hi]. One more knot costs little, if it is not close to an old one. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open SharpCount

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {P : Bins} {x l b y K lo hi : ℝ} {s : Bool}

/-- The density f has a bump with sign s at x on a linear piece over [lo,hi], and the count errors
of the sample in [lo,hi] around x are small. K is the value of the linear part at x. -/
structure Site (lo hi : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (x l b y K : ℝ) (s : Bool) : Prop where
  cont : Continuous f
  l0 : 0 < l
  b0 : 0 < b
  y32 : 32 ≤ y
  x0 : lo ≤ x
  x1 : x + 5*l ≤ hi
  shape : ∀ t, x - l/4 ≤ t → t ≤ x + 9/4*l → lo ≤ t →
    f t = K + b*(t-x) + (if s then 1 else -1)*(y^3*b*l*bump ((t-x)/l))
  second : ∀ p q, lo ≤ p → p ≤ q → q ≤ hi →
    |prim f q - 2*prim f ((p+q)/2) + prim f p - b*(q-p)^2/4| ≤ 4*y^3*(b*l^2)
  tube : ∀ t, lo ≤ t → t ≤ hi → t ≤ x ∨ x + 2*l ≤ t ∨ s = true →
    |(leftCDF X t - prim f t) - (leftCDF X x - prim f x)| ≤
      b*l^2*((y^3 + 2*y^2*(|t-x|/l))/200)

/-- Count errors between two points outside the bump. -/
theorem Site.err (W : Site lo hi f X x l b y K s) {u v r : ℝ} (hu : lo ≤ u)
    (huv : u ≤ v) (hv : v ≤ hi)
    (h1 : u ≤ x ∨ x + 2*l ≤ u ∨ s = true) (h2 : v ≤ x ∨ x + 2*l ≤ v ∨ s = true)
    (r1 : |u-x| ≤ r*l) (r2 : |v-x| ≤ r*l) :
    |massErr f X u v| ≤ b*l^2*((2*y^3 + 4*y^2*r)/200) := by
  have hl := W.l0
  have hb := W.b0
  have e : massErr f X u v = ((leftCDF X v - prim f v) - (leftCDF X x - prim f x)) -
      ((leftCDF X u - prim f u) - (leftCDF X x - prim f x)) := by
    rw [massErr, sampleMass_eq X huv]; ring
  have a1 := W.tube u hu (huv.trans hv) h1
  have a2 := W.tube v (hu.trans huv) hv h2
  have b1 : |u-x|/l ≤ r := (div_le_iff₀ hl).mpr r1
  have b2 : |v-x|/l ≤ r := (div_le_iff₀ hl).mpr r2
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add a2 a1).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left b1 (sq_nonneg y)
  have := mul_le_mul_of_nonneg_left b2 (sq_nonneg y)
  linarith

theorem Site.left (W : Site lo hi f X x l b y K s) {a : ℝ} (h0 : lo ≤ a) (c : ℝ) :
    lossOf f X (leftBins y l x a) ≤
      (∫ t in a..leftEnd l x a, (f t - c)^2) + y^6/40*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hx := W.x1
  unfold leftEnd leftBins
  split_ifs with h
  · simp only [lossOf, Finset.sum_empty, intervalIntegral.integral_same, zero_add]; positivity
  · push Not at h
    refine piece_loss W.cont hl hb hy (by linarith)
      (W.second _ _ h0 (by linarith) (by linarith)) (fun u v hu huv hv => ?_) c
    have e : ((x - l/8 - a)/l + 9/4)*l = x - l/8 - a + 9/4*l := by field_simp
    refine W.err (h0.trans hu) huv (by linarith) (.inl (by linarith)) (.inl (by linarith)) ?_ ?_
    · rw [e, abs_le]; constructor <;> linarith
    · rw [e, abs_le]; constructor <;> linarith

theorem Site.right (W : Site lo hi f X x l b y K s) {e : ℝ} (h1 : e ≤ hi) (c : ℝ) :
    lossOf f X (rightBins y l x e) ≤
      (∫ t in rightEnd l x e..e, (f t - c)^2) + y^6/40*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hx := W.x0
  unfold rightEnd rightBins
  split_ifs with h
  · simp only [lossOf, Finset.sum_empty, intervalIntegral.integral_same, zero_add]; positivity
  · push Not at h
    refine piece_loss W.cont hl hb hy (by linarith)
      (W.second _ _ (by linarith) (by linarith) h1) (fun u v hu huv hv => ?_) c
    have e' : ((e - (x + 17/8*l))/l + 9/4)*l = e - (x + 17/8*l) + 9/4*l := by field_simp
    refine W.err (by linarith) huv (by linarith) (.inr (.inl (by linarith)))
      (.inr (.inl (by linarith))) ?_ ?_
    · rw [e', abs_le]; constructor <;> linarith
    · rw [e', abs_le]; constructor <;> linarith

/-- **The new bins in the window** follow the bump if its sign is +, and ignore it otherwise. -/
theorem Site.mid (W : Site lo hi f X x l b y K s) {u v : ℝ} (hu0 : lo ≤ u)
    (hu1 : x - l/4 ≤ u) (hu2 : u ≤ x) (hv1 : x + 2*l ≤ v) (hv2 : v ≤ x + 9/4*l) :
    lossOf f X (midBins l x u v s) ≤ (if s then 17/20 else 51/20)*y^6*(b^2*l^3) := by
  have hl := W.l0
  have hb := W.b0
  have hy := W.y32
  have hy0 : 0 < y := by linarith
  have hx1 := W.x1
  have hy6 : 32^6 ≤ y^6 := pow_le_pow_left₀ (by norm_num) hy 6
  have hU : 0 < b^2*l^3 := by positivity
  let p := (u-x)/l
  let q := (v-x)/l
  have ep : x + p*l = u := by simp only [p]; field_simp; ring
  have eq : x + q*l = v := by simp only [q]; field_simp; ring
  have hp1 : -(1/4) ≤ p := by simp only [p]; rw [le_div_iff₀ hl]; linarith
  have hp2 : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
  have hq1 : 2 ≤ q := by simp only [q]; rw [le_div_iff₀ hl]; linarith
  have hq2 : q ≤ 9/4 := by simp only [q]; rw [div_le_iff₀ hl]; linarith
  have hchg {r t : ℝ} (hr : u ≤ r) (hrt : r + l ≤ t) (ht : t ≤ v)
      (h1 : r ≤ x ∨ x + 2*l ≤ r ∨ s = true) (h2 : t ≤ x ∨ x + 2*l ≤ t ∨ s = true) :
      massErr f X r t ^ 2/(t-r) ≤ y^6/6400*(b^2*l^3) := by
    have a := W.err (hu0.trans hr) (show r ≤ t by linarith) (show t ≤ hi by linarith) h1 h2
      (r := 9/4) (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    have a1 : |massErr f X r t| ≤ b*l^2*(y^3/80) := by
      refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := mul_le_mul_of_nonneg_right hy (sq_nonneg y)
      have := pow_pos hy0 3
      linarith
    have a2 : massErr f X r t ^ 2 ≤ (b*l^2*(y^3/80))^2 :=
      sq_le_sq' (abs_le.mp a1).1 (abs_le.mp a1).2
    rw [div_le_iff₀ (by linarith)]
    have a3 := mul_le_mul_of_nonneg_left (show l ≤ t - r by linarith)
      (show 0 ≤ y^6/6400*(b^2*l^3) by positivity)
    refine a2.trans (le_trans (le_of_eq ?_) a3)
    ring
  unfold midBins
  cases hs : s with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [loss_bin]
    refine (one_bin W.cont X (by linarith) K).trans ?_
    have h1 := hchg le_rfl (show u + l ≤ v by linarith) le_rfl (.inl hu2) (.inr (.inl hv1))
    have h2 := local_sq (x := x) (y := y) (b := b) (g := fun r => -bump r) W.cont (by fun_prop) hl
      hp1 (show p ≤ q by linarith) hq2 (c := K) fun t ht => by
        rw [ep, eq] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (hu0.trans ht.1), hs]
        simp only [Bool.false_eq_true, ite_false]; ring
    rw [ep, eq] at h2
    simp only [neg_sq] at h2
    rw [int_bump_out hp2 hq1] at h2
    have h4 : 21/20*y^6*(12/5) + 126*(q-p) + y^6/6400 ≤ 51/20*y^6 := by linarith
    have := mul_le_mul_of_nonneg_right h4 hU.le
    linarith
  | true =>
    simp only [ite_true]
    have hlx : u < x + l := by linarith
    have hlv : x + l < v := by linarith
    have e0 : lossOf f X {(u,x+l), (x+l,v)} =
        binLossOf f X u (x+l) + binLossOf f X (x+l) v := by
      rw [lossOf, Finset.sum_pair]
      intro h'; have := congrArg Prod.fst h'; simp only at this; linarith
    rw [e0]
    have h1 := hchg le_rfl (show u + l ≤ x + l by linarith) hlv.le (.inl hu2) (.inr (.inr hs))
    have h2 := hchg hlx.le (show x + l + l ≤ v by linarith) le_rfl (.inr (.inr hs))
      (.inr (.inl hv1))
    have h3 := one_bin W.cont X hlx (K + 4/5*(y^3*b*l))
    have h4 := one_bin W.cont X hlv (K - 4/5*(y^3*b*l))
    have h5 := local_sq (x := x) (y := y) (b := b) (g := fun r => bump r - 4/5) W.cont
      (by fun_prop) hl hp1 (show p ≤ 1 by linarith) (by norm_num)
      (c := K + 4/5*(y^3*b*l)) fun t ht => by
        rw [ep, one_mul] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (hu0.trans ht.1), hs]
        simp only [ite_true]; ring
    have h6 := local_sq (x := x) (y := y) (b := b) (g := fun r => bump r + 4/5) W.cont
      (by fun_prop) hl (by norm_num) (show 1 ≤ q by linarith) hq2
      (c := K - 4/5*(y^3*b*l)) fun t ht => by
        rw [eq, one_mul] at ht
        rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1]), hs]
        simp only [ite_true]; ring
    rw [ep, one_mul] at h5
    rw [eq, one_mul] at h6
    have h7 := int_left hp1 hp2
    have h8 := int_right hq1 hq2
    have h9 : (21/20*y^6*(∫ r in p..1, (bump r - 4/5)^2) + 126*(1-p)) +
        (21/20*y^6*(∫ r in (1:ℝ)..q, (bump r + 4/5)^2) + 126*(q-1)) + y^6/6400 + y^6/6400 ≤
        17/20*y^6 := by
      have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 21/20*y^6 by positivity)
      have := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 21/20*y^6 by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right h9 hU.le
    linarith

/-- **The new bins between two knots.** The old histogram is any function that is constant on the
left and on the right of the bump. -/
theorem Site.new (W : Site lo hi f X x l b y K s) {a e : ℝ} (ha : lo ≤ a)
    (hax : a ≤ x) (he : x + 2*l ≤ e) (he1 : e ≤ hi) {H : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h1 : ∀ t ∈ Ico a x, H t = c₁)
    (h2 : ∀ t ∈ Ico (x+2*l) e, H t = c₂)
    (hi : IntervalIntegrable (fun t => (H t - f t)^2) volume a e)
    (hbad : (if s then 3/2 else 3)*y^6*(b^2*l^3) ≤ ∫ t in x..(x+2*l), (H t - f t)^2) :
    lossOf f X (newBins y l x a e s) ≤ (∫ t in a..e, (H t - f t)^2) - y^6/5*(b^2*l^3) := by
  have hl := W.l0
  have hU : 0 < b^2*l^3 := by have := W.b0; positivity
  have hy : 0 < y := by linarith [W.y32]
  obtain ⟨a1, a2, a3, a4⟩ := left_patch (y := y) hl hax
  obtain ⟨b1, b2, b3, b4⟩ := right_patch (y := y) hl he
  have m2 := W.mid (ha.trans a3) a1 a2 b1 b2
  have f1 := W.left ha c₁
  have f2 := W.right he1 c₂
  have m1 := mid_patch hl a2 b1 s
  set u := leftEnd l x a
  set v := rightEnd l x e
  have huv : u ≤ v := by linarith
  rw [newBins, (a4.append m1 a3 huv).lossOf_append b4, a4.lossOf_append m1]
  have hsub {r t : ℝ} (hr : a ≤ r) (hrt : r ≤ t) (ht : t ≤ e) :
      IntervalIntegrable (fun t => (H t - f t)^2) volume r t := hi.mono_set (by
    rw [uIcc_of_le hrt, uIcc_of_le (hr.trans (hrt.trans ht))]; exact Icc_subset_Icc hr ht)
  have heq {r t c : ℝ} (hrt : r ≤ t) (h : ∀ z ∈ Ico r t, H z = c) :
      ∫ z in r..t, (f z - c)^2 = ∫ z in r..t, (H z - f z)^2 := by
    rw [intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hrt,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
    simp only [h z hz]; ring
  rw [heq a3 fun z hz => h1 z ⟨hz.1, hz.2.trans_le a2⟩] at f1
  rw [heq b3 fun z hz => h2 z ⟨b1.trans hz.1, hz.2⟩] at f2
  have g1 := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl a3 (huv.trans b3))
    (hsub a3 huv b3)
  have g2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub le_rfl (a3.trans huv) b3) (hsub (a3.trans huv) b3 le_rfl)
  have g3 := intervalIntegral.integral_mono_interval a2 (show x ≤ x + 2*l by linarith) b1
    (Eventually.of_forall fun t => sq_nonneg (H t - f t)) (hsub a3 huv b3)
  have g4 : (if s then 17/20 else 51/20)*y^6*(b^2*l^3) + y^6/4*(b^2*l^3) ≤
      (if s then 3/2 else 3)*y^6*(b^2*l^3) := by
    have : 0 < y^6*(b^2*l^3) := by positivity
    cases s <;> simp <;> linarith
  linarith

/-! ### Knots that stay -/

theorem swap_knot {p q z : ℝ} {C : Bins} (h : OracleCount.IsKnot P z)
    (hp : Patch (fun _ => True) p q C) (hz : z ≤ p ∨ q ≤ z) :
    OracleCount.IsKnot (swap P p q C) z := by
  intro e he hlt
  simp only [swap, insideBins, Finset.mem_union, Finset.mem_filter] at he
  rcases he with (he | he) | he
  · exact h e he.1 hlt
  · have := hp.proper e he
    rcases hz with hz | hz <;> linarith
  · exact h e he.1 hlt

/-- A partition of [0,1] with knots at z₁ and z₂. -/
def Kept (z₁ z₂ : ℝ) (P : Bins) : Prop :=
  FreePartition P ∧ OracleCount.IsKnot P z₁ ∧ OracleCount.IsKnot P z₂

/-- **One window.** Let P be any partition with knots on both sides of the window, in [lo,hi]. For
one of the two signs s there is a new partition with these knots that is better by a fixed amount
for every density that has the sign s at x and for which the sample has small count errors around
x. -/
theorem repair_on (hl : 0 < l) (hb : 0 < b) (hy : 0 < y) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) {z₁ z₂ : ℝ}
    (hz₁ : lo ≤ z₁) (hx0 : z₁ ≤ x) (hx1 : x + 5*l ≤ z₂) (hz₂ : z₂ ≤ hi) (K : ℝ)
    (X : Fin n → ℝ) (hP : Kept z₁ z₂ P) : ∃ s, ∃ Q, Kept z₁ z₂ Q ∧
      ∀ f, Site lo hi f X x l b y K s → lossOf f X Q ≤ lossOf f X P - y^6/5*(b^2*l^3) := by
  obtain ⟨hP, kz₁, kz₂⟩ := hP
  obtain ⟨d, hd, hdx⟩ := hP.covers x ⟨by linarith, by linarith⟩
  obtain ⟨d', hd', hdx'⟩ := hP.covers (x+2*l) ⟨by linarith, by linarith⟩
  obtain ⟨k1, -, -⟩ := bin_knots hP hd
  obtain ⟨-, k3, -⟩ := bin_knots hP hd'
  have he := hdx'.2.le
  have he1 := (hP.proper _ hd').2.2
  have hsub : uIcc x (x+2*l) ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hG0 := (hP.histogram_integrable X).mono_set hsub
  have hG1 := ((hP.integrate X (fun c t => (c - (K + b*(t-x)))^2) fun _ => by fun_prop).1).mono_set
    hsub
  obtain ⟨s, hs⟩ := far (y := y) hl hb hy
    (hG0.sub (Continuous.intervalIntegrable (u := fun t => K + b*(t-x)) (by fun_prop) _ _)) hG1
  have ha0 := (hP.proper _ hd).1
  have hae : d.1 < d'.2 := by linarith [hdx.1]
  have hzd : z₁ ≤ d.1 := by by_contra! h; linarith [kz₁ d hd h, hdx.2]
  have hzd' : d'.2 ≤ z₂ := kz₂ d' hd' (by linarith [hdx'.1])
  have np := new_patch (y := y) hl hdx.1 he s
  obtain ⟨r1, r2⟩ := swap_free (n := n) hP ha0 hae.le he1 k1 k3 np
  refine ⟨s, _, ⟨r1, swap_knot kz₁ np (.inl hzd), swap_knot kz₂ np (.inr hzd')⟩, fun f W => ?_⟩
  have key := W.new (hz₁.trans hzd) hdx.1 he (hzd'.trans hz₂) (H := histogram X P)
    (fun t ht => hP.histogram_eq X hd ⟨ht.1, ht.2.trans hdx.2⟩)
    (fun t ht => hP.histogram_eq X hd' ⟨hdx'.1.trans ht.1, ht.2⟩)
    (SharpRisk.hist_err_int W.cont X hP ha0 hae.le he1) (hs.trans_eq (by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      rw [W.shape t (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])]
      ring))
  rw [r2, hP.inside_lossOf W.cont X ha0 hae he1 k1 k3]
  linarith

/-- **One more knot** in a given interval. S bounds the squares of all count errors. -/
theorem add_knot (X : Fin n → ℝ) (hP : FreePartition P) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : ∃ z ∈ Icc u v, ∃ Q, FreePartition Q ∧ OracleCount.IsKnot Q z ∧
      (∀ z', OracleCount.IsKnot P z' → OracleCount.IsKnot Q z') ∧ ∀ f, Continuous f → ∀ S,
        (∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → massErr f X p q ^ 2 ≤ S) →
          lossOf f X Q ≤ lossOf f X P + 4*S/(v-u) := by
  have hw : 0 < v - u := sub_pos.mpr huv
  have keep (f : ℝ → ℝ) (S : ℝ) (h : ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → massErr f X p q ^ 2 ≤ S) :
      lossOf f X P ≤ lossOf f X P + 4*S/(v-u) := by
    have := (sq_nonneg _).trans (h 0 1 le_rfl zero_le_one le_rfl)
    have : 0 ≤ 4*S/(v-u) := by positivity
    linarith
  obtain ⟨d, hd, hdx⟩ := hP.covers ((u+v)/2) ⟨by linarith, by linarith⟩
  obtain ⟨k1, k2, k3⟩ := bin_knots hP hd
  obtain ⟨d0, d1, d2⟩ := hP.proper _ hd
  rcases le_or_gt u d.1 with h | h
  · exact ⟨d.1, ⟨h, by linarith [hdx.1]⟩, P, hP, k1, fun _ h => h, fun f _ S => keep f S⟩
  rcases le_or_gt d.2 v with h' | h'
  · exact ⟨d.2, ⟨by linarith [hdx.2], h'⟩, P, hP, k2, fun _ h => h, fun f _ S => keep f S⟩
  set m := (u+v)/2 with hm
  have a1 : d.1 < m := by linarith
  have a2 : m < d.2 := by linarith
  obtain ⟨sp, -⟩ := split_patch (f := fun _ => 0) (X := X) a1 a2
  obtain ⟨r1, r2⟩ := swap_free (n := n) hP d0 d1.le d2 k1 k2 sp
  have hbins {e : ℝ × ℝ} (he : e ∈ swap P d.1 d.2 ({(d.1,m)} ∪ {(m,d.2)})) :
      e ∈ P ∨ e = (d.1,m) ∨ e = (m,d.2) := by
    simp only [swap, insideBins, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at he
    tauto
  refine ⟨m, ⟨by linarith, by linarith⟩, _, r1, fun e he hlt => ?_, fun z hz e he hlt => ?_,
    fun f hf S hS => ?_⟩
  · rcases hbins he with h1 | rfl | rfl
    · rcases hP.sep e h1 d hd with rfl | h2 | h2
      · exfalso
        simp only [swap, insideBins, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          Prod.ext_iff] at he
        rcases he with ((h | h | h) | h) <;>
          first | linarith [h.2.1, h.2.2] | linarith [h.2]
      · linarith
      · linarith
    · exact le_rfl
    · exact (lt_irrefl _ hlt).elim
  · rcases hbins he with h1 | rfl | rfl
    · exact hz e h1 hlt
    · exact a2.le.trans (hz d hd hlt)
    · exact hz d hd (a1.trans hlt)
  · rw [r2 f X, k3, (split_patch (f := f) (X := X) a1 a2).2]
    have e1 := one_bin hf X a1 (sampleHeight X d.1 d.2)
    have e2 := one_bin hf X a2 (sampleHeight X d.1 d.2)
    have hi (p q : ℝ) : IntervalIntegrable (fun t => (f t - sampleHeight X d.1 d.2)^2) volume p q :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have e3 := intervalIntegral.integral_add_adjacent_intervals (hi d.1 m) (hi m d.2)
    have e4 : lossOf f X {d} = ∫ t in d.1..d.2, (f t - sampleHeight X d.1 d.2)^2 := by
      simp [lossOf, binLossOf]
    have hS0 := (sq_nonneg _).trans (hS 0 1 le_rfl zero_le_one le_rfl)
    have q1 (p q : ℝ) (h0 : 0 ≤ p) (h1 : (v-u)/2 ≤ q - p) (h2 : q ≤ 1) :
        massErr f X p q ^ 2/(q-p) ≤ 2*S/(v-u) := by
      rw [div_le_div_iff₀ (by linarith) hw]
      have := mul_le_mul_of_nonneg_right (hS p q h0 (by linarith) h2) hw.le
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*S by linarith)
      linarith
    have q2 := q1 d.1 m d0 (by linarith) (by linarith)
    have q3 := q1 m d.2 (by linarith) (by linarith) d2
    have e5 : 4*S/(v-u) = 2*S/(v-u) + 2*S/(v-u) := by ring
    linarith

end OracleCount.NoUniform
