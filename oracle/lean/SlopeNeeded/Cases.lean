module

public import SlopeNeeded.Window
import Mathlib.Tactic

/-! # What a partition can do in a good window

`window_cases`: either a long bin covers a quiet stretch of the window, and a cut of it is a gain for
f that is proportional to its length, or the partition can be improved inside the window, for f or
for S, by a fixed multiple of 1/n. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule PilotFine

variable {f g s : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}
  {a σ lo hi H L h κ ϑ d μ A A' T p y t θ c w q : ℝ} {M : ℕ} {O : Set ℝ}

/-- The primitive of a slope. -/
def primit (s : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z in (0:ℝ)..x, s z

theorem primit_cont (hs : ∀ a b, IntervalIntegrable s volume a b) : Continuous (primit s) :=
  intervalIntegral.continuous_primitive hs 0

/-- The distance of the slopes to a and t. -/
def slopeDev (g s : ℝ → ℝ) (a t x : ℝ) : ℝ := |g x - a| + |s x - t|

theorem slopeDev_int (hD : Dens f g) (hs : ∀ a b, IntervalIntegrable s volume a b) (a t u v : ℝ) :
    IntervalIntegrable (slopeDev g s a t) volume u v :=
  (hD.dev_int a u v).add ((hs u v).sub intervalIntegrable_const).abs

/-- Every stretch of length 2L of the window has a point outside O. -/
def Meets (f : ℝ → ℝ) (A A' T L d p : ℝ) (O : Set ℝ) : Prop :=
  ∀ q, p ≤ q → q+2*L ≤ p+d → ∃ x ∈ Icc A A', T*prim f x ∈ Icc q (q+2*L) ∧ x ∉ O

/-- Bins that meet the window stay in [A,A']. -/
def Inside (f : ℝ → ℝ) (A A' T d p : ℝ) (B : Bins) : Prop :=
  ∀ e ∈ B, ∀ x ∈ Icc A A', T*prim f x ∈ Icc p (p+d) → x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ A'

/-- A bin that covers a stretch of length 2L of the window, with a cut. -/
def LongBin (f : ℝ → ℝ) (X : Fin n → ℝ) (A A' hi T L d p : ℝ) (e : ℝ × ℝ) : Prop :=
  A ≤ e.1 ∧ e.2 ≤ A' ∧ (∃ q, p ≤ q ∧ q+2*L ≤ p+d ∧ T*prim f e.1 ≤ q ∧ q+2*L ≤ T*prim f e.2) ∧
    ∃ x, e.1 < x ∧ x < e.2 ∧ 8*hi^2*(T*(e.2-e.1)) ≤
      n*(binLossOf f X e.1 e.2 - binLossOf f X e.1 x - binLossOf f X x e.2)

theorem bin_knots (hB : FreePartition B) {e : ℝ × ℝ} (he : e ∈ B) :
    OracleCount.IsKnot B e.1 ∧ OracleCount.IsKnot B e.2 := by
  have hlr := (hB.proper _ he).2.1
  constructor <;> intro e' he' hlt <;> rcases hB.sep _ he' _ he with h' | h' | h'
  · rw [h'] at hlt; exact (lt_irrefl _ hlt).elim
  · exact h'
  · exact (hlt.not_ge (hlr.le.trans h')).elim
  · rw [h']
  · exact h'.trans hlr.le
  · exact (hlt.not_ge h').elim

/-- A quiet stretch has a knot, or it is covered by a long bin. -/
theorem core_knot (hD : Dens f g) (sp : Spot f lo hi A A') (Z : Size a σ lo hi H L h κ ϑ d μ M)
    (P : Place f A A' hi L h d T p y) (Q : Quiet f X A A' σ hi H L h κ d T p y c M) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hs : ∀ a b, IntervalIntegrable s volume a b)
    (hO : Flat (slopeDev g s a t) A A' ϑ O) (hm : Meets f A A' T L d p O)
    (hB : FreePartition B) (hin : Inside f A A' T d p B) (h1 : p ≤ q) (h2 : q+2*L ≤ p+d) :
    (∃ e ∈ B, LongBin f X A A' hi T L d p e) ∨
      ∃ x ∈ Icc A A', OracleCount.IsKnot B x ∧ q < T*prim f x ∧ T*prim f x < q+2*L := by
  have hL := Z.wide.one
  have hPl := P.left
  have hPr := P.right
  have hm' {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q+L) hD.cont sp.lt.le
    ⟨by linarith, by linarith⟩
  have hxA : x < A' := hx.2.lt_of_ne fun e => by rw [e] at hxt; linarith
  obtain ⟨e, he, hex⟩ := hB.covers x ⟨sp.left.trans hx.1, hxA.trans_le sp.right⟩
  obtain ⟨e1, e2⟩ := hin e he x hx ⟨by linarith, by linarith⟩ hex
  have hlt := (hB.proper e he).2.1
  obtain ⟨k1, k2⟩ := bin_knots hB he
  have t1 := hm' hex.1
  have t2 := hm' hex.2.le
  by_cases c1 : q < T*prim f e.1
  · exact .inr ⟨e.1, ⟨e1, hlt.le.trans e2⟩, k1, c1, by linarith⟩
  by_cases c2 : T*prim f e.2 < q+2*L
  · exact .inr ⟨e.2, ⟨e1.trans hlt.le, e2⟩, k2, by linarith, c2⟩
  push Not at c1 c2
  refine .inl ⟨e, he, e1, e2, ⟨q, h1, h2, c1, c2⟩, ?_⟩
  obtain ⟨z, hz, hzt, hzO⟩ := hm q h1 h2
  have hze : e.1 ≤ z ∧ z ≤ e.2 := by
    have hhi := sp.hi_pos
    have hpos (x) (hx : x ∈ Icc A A') : 0 < f x := sp.fpos hx
    constructor <;> by_contra! hc
    · have := mul_lt_mul_of_pos_left (hD.prim_lt hc (.inl (hpos z hz))) hT
      have h3 : T*prim f z = q := le_antisymm (by linarith) hzt.1
      linarith
    · have := mul_lt_mul_of_pos_left (hD.prim_lt hc (.inr (hpos z hz))) hT
      linarith [hzt.2]
  have hsl : NearSlope g a e.1 e.2 := by
    have h3 := hO z hzO e.1 e.2 e1 hze.1 hze.2 e2
    have h4 : (∫ x in e.1..e.2, |g x - a|) ≤ ∫ x in e.1..e.2, slopeDev g s a t x :=
      intervalIntegral.integral_mono_on hlt.le (hD.dev_int _ _ _) (slopeDev_int hD hs a t _ _)
        fun x _ => le_add_of_nonneg_right (abs_nonneg _)
    exact (h4.trans h3).trans (mul_le_mul_of_nonneg_right Z.ϑa (by linarith))
  exact long_gain hD sp Z.wide hT hn e1 hlt e2 c1 c2 hsl (Q.grow q (by linarith) (by linarith))

/-- The gain in a window. -/
def winGain (σ h : ℝ) (M : ℕ) : ℝ := σ^2*(2*M*h)^3/200

theorem Size.gain_pos (Z : Size a σ lo hi H L h κ ϑ d μ M) : 0 < winGain σ h M := by
  have h1 := Z.h0; have h2 := Z.M1
  have h3 := sq_pos_of_ne_zero Z.σ0
  have : (0:ℝ) < M := by exact_mod_cast h2
  unfold winGain; positivity

/-- A replacement between two knots of the window. -/
structure Change (f S : ℝ → ℝ) (X : Fin n → ℝ) (A A' T d p w G : ℝ) (B : Bins) (u v : ℝ)
    (C : Bins) : Prop where
  left : A ≤ u
  le : u ≤ v
  right : v ≤ A'
  knots : OracleCount.IsKnot B u ∧ OracleCount.IsKnot B v
  time : p ≤ T*prim f u ∧ T*prim f v ≤ p+d
  patch : Patch (fun _ => True) u v C
  short : ∀ e ∈ C, e.2 - e.1 ≤ w
  gain : G ≤ n*(lossOf f X (insideBins B u v) - lossOf f X C) ∨
    G ≤ n*(lossOf S X (insideBins B u v) - lossOf S X C)

/-- **The cases in a good window.** -/
theorem window_cases (hD : Dens f g) (sp : Spot f lo hi A A') (Z : Size a σ lo hi H L h κ ϑ d μ M)
    (P : Place f A A' hi L h d T p y) (Q : Quiet f X A A' σ hi H L h κ d T p y c M) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hs : ∀ a b, IntervalIntegrable s volume a b)
    (hO : Flat (slopeDev g s a t) A A' ϑ O) (hm : Meets f A A' T L d p O)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hσ : θ*(t-a) = σ)
    (hB : FreePartition B) (hin : Inside f A A' T d p B) (hw : 2*(h/T) ≤ w) :
    (∃ e ∈ B, LongBin f X A A' hi T L d p e) ∨
      ∃ u v C, Change f (primit s) X A A' T d p w (winGain σ h M) B u v C := by
  have hh := Z.h0
  have hL := Z.wide.one
  have hlo := sp.pos
  have hhi := sp.hi_pos
  have hhh := mul_pos hhi hh
  have hh1 : hi*h ≤ hi := mul_le_of_le_one_right hhi.le Z.h1
  have hM : (1:ℝ) ≤ M := by exact_mod_cast Z.M1
  have hℓ : 0 < 2*(M:ℝ)*h := by positivity
  have hyt := P.time
  have hdd := Z.hd
  have hinner := P.inner hD sp Z hT hℓ.le le_rfl
  have hμ0 : lo*μ = 2*L+hi := by rw [Z.hμ]; field_simp
  -- the two outer stretches
  rcases core_knot hD sp Z P Q hT hn hs hO hm hB hin (q := p) le_rfl
    (by linarith [mul_pos hhi hℓ]) with h0 | ⟨u, hu, ku, u1, u2⟩
  · exact .inl h0
  rcases core_knot hD sp Z P Q hT hn hs hO hm hB hin (q := T*prim f (y+2*M*h/T)+hi*h)
    (by
      have := mul_le_mul_of_nonneg_left (hD.mono (show y ≤ y+2*M*h/T by
        linarith [div_nonneg hℓ.le hT.le])) hT.le
      linarith) (by linarith) with h0 | ⟨v, hv, kv, v1, v2⟩
  · exact .inl h0
  right
  have eN : y+2*M*(h/T) = y+2*M*h/T := by ring
  set z := y+2*M*h/T with hz
  have hyz : y ≤ z := by linarith [div_nonneg hℓ.le hT.le]
  -- positions of the knots
  have lt_of {x x' : ℝ} (hx : T*prim f x < T*prim f x') : x < x' := lt_of_not_ge fun hc =>
    hx.not_ge (mul_le_mul_of_nonneg_left (hD.mono hc) hT.le)
  have huy : u < y := lt_of (by linarith)
  have hzv : z < v := lt_of (by linarith)
  have tu := sp.time hD.cont hT.le hu.1 huy.le P.mem.2
  have tv := sp.time hD.cont hT.le hinner.1.1 hzv.le hv.2
  have tz := sp.time hD.cont hT.le P.mem.1 hyz hinner.1.2
  have cu1 : h ≤ T*(y-u) := le_of_mul_le_mul_left (show hi*h ≤ hi*(T*(y-u)) by linarith) hhi
  have cu2 : T*(y-u) ≤ μ := le_of_mul_le_mul_left (show lo*(T*(y-u)) ≤ lo*μ by linarith) hlo
  have cv1 : h ≤ T*(v-z) := le_of_mul_le_mul_left (show hi*h ≤ hi*(T*(v-z)) by linarith) hhi
  have cv2 : T*(v-z) ≤ μ := le_of_mul_le_mul_left (show lo*(T*(v-z)) ≤ lo*μ by linarith) hlo
  have dv {b x : ℝ} : b ≤ T*x ↔ b/T ≤ x := by rw [div_le_iff₀ hT, mul_comm]
  have dv' {b x : ℝ} : T*x ≤ b ↔ x ≤ b/T := by rw [le_div_iff₀ hT, mul_comm]
  have huv : u ≤ v := by linarith
  -- the slopes are nearly constant on [u,v]
  set e := ϑ*(d/lo)/T with he
  have hψ : (∫ x in u..v, slopeDev g s a t x) ≤ e := by
    have hTz : T*(z-y) = 2*M*h := by rw [hz]; field_simp; ring
    have hbig : 4*L ≤ lo*(2*M*h) := by
      have := mul_le_mul_of_nonneg_left Z.μℓ hlo.le
      rw [mul_div_assoc', hμ0] at this
      linarith
    rw [hTz] at tz
    obtain ⟨x, hx, hxt, hxO⟩ := hm (p+2*L) (by linarith) (by linarith [mul_pos hhi hℓ])
    have hux : u < x := lt_of (by linarith [hxt.1])
    have hxv : x < v := lt_of (by linarith [hxt.2])
    refine (hO x hxO u v hu.1 hux.le hxv.le hv.2).trans ?_
    have t3 := (sp.time hD.cont hT.le hu.1 huv hv.2).1
    have h5 : v - u ≤ d/lo/T := by
      rw [← dv', le_div_iff₀ hlo]; linarith
    refine (mul_le_mul_of_nonneg_left h5 Z.ϑ0.le).trans_eq ?_
    rw [he]; ring
  have hψ' (x x' : ℝ) (hx : x ∈ Icc u v) (hx' : x' ∈ Icc u v) :
      |∫ z in x'..x, slopeDev g s a t z| ≤ e := by
    have aux (x x' : ℝ) (hx : u ≤ x') (hxx : x' ≤ x) (hx' : x ≤ v) :
        |∫ z in x'..x, slopeDev g s a t z| ≤ e := by
      have h0 (z : ℝ) : 0 ≤ slopeDev g s a t z := by unfold slopeDev; positivity
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hxx h0)]
      exact (intervalIntegral.integral_mono_interval hx hxx hx'
        (Filter.Eventually.of_forall h0) (slopeDev_int hD hs a t _ _)).trans hψ
    rcases le_total x' x with h1 | h1
    · exact aux x x' hx'.1 h1 hx.2
    · rw [intervalIntegral.integral_symm, abs_neg]; exact aux x' x hx.1 h1 hx'.2
  have hdev (F : ℝ → ℝ) (b : ℝ) (hF : ∀ a b, IntervalIntegrable F volume a b)
      (hb : ∀ x, |F x - b| ≤ slopeDev g s a t x) (x x' : ℝ) (hx : x ∈ Icc u v) (hx' : x' ∈ Icc u v) :
      |(∫ z in x'..x, F z) - b*(x-x')| ≤ e := by
    have e1 : (∫ z in x'..x, F z) - b*(x-x') = ∫ z in x'..x, (F z - b) := by
      rw [intervalIntegral.integral_sub (hF _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [e1, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le (g := slopeDev g s a t)
      (Filter.Eventually.of_forall fun x => hb x) (slopeDev_int hD hs a t _ _)).trans ?_
    exact hψ' x x' hx hx'
  -- the difference to the mixture
  let m := y+M*(h/T)
  have hm1 : m ∈ Icc u v := by
    have h1 : 0 ≤ (M:ℝ)*(h/T) := by positivity
    have h2 : m = (y+z)/2 := by simp only [m]; rw [← eN]; ring
    rw [h2]; constructor <;> linarith
  let D (x : ℝ) := θ*∫ z in m..x, (s z - g z)
  have hsg (a b : ℝ) : IntervalIntegrable (fun z => s z - g z) volume a b := (hs a b).sub (hD.int a b)
  have hDc : Continuous D := continuous_const.mul (intervalIntegral.continuous_primitive hsg m)
  have hmix : (fun x => f x + D x) =
      mix f (primit s) θ (θ*(f m - primit s m)) := by
    funext x
    have e1 : (∫ z in m..x, (s z - g z)) = (primit s x - primit s m) - (f x - f m) := by
      rw [intervalIntegral.integral_sub (hs _ _) (hD.int _ _), ← hD.ftc, primit, primit,
        intervalIntegral.integral_interval_sub_left (hs _ _) (hs _ _)]
    simp only [D, mix, e1]; ring
  have W : Win f D X a σ (h/T) (μ/T) e (κ/T^2) c y u v M := by
    refine ⟨hD.cont, hDc, by positivity, Z.M1, by linarith [dv.mp cu1], by linarith [dv'.mp cu2],
      by rw [eN]; linarith [dv.mp cv1], by rw [eN]; linarith [dv'.mp cv2],
      fun x hx x' hx' => ?_, fun x hx => ?_, fun x hx hxy => ?_, Q.even, Q.odd⟩
    · rw [hD.ftc x' x]
      exact hdev g a hD.int (fun x => le_add_of_nonneg_right (abs_nonneg _)) x x' hx hx'
    · have h1 := hdev (fun z => s z - g z) (t-a) hsg (fun x => by
        rw [show s x - g x - (t-a) = (s x - t) - (g x - a) by ring, slopeDev, add_comm]
        exact abs_sub _ _) x m hx hm1
      have h2 : D x - σ*(x-m) = θ*((∫ z in m..x, (s z - g z)) - (t-a)*(x-m)) := by
        rw [← hσ]; ring
      change |D x - σ*(x-m)| ≤ e
      rw [h2, abs_mul, abs_of_pos hθ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans h1
    · have h1 := mul_le_mul_of_nonneg_left (hD.mono hx.1) hT.le
      have h2 := mul_le_mul_of_nonneg_left (hD.mono hx.2) hT.le
      exact Q.flat x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩ ⟨by linarith, by linarith⟩ hxy
  have hu0 : 0 ≤ u := sp.left.trans hu.1
  have hv1 : v ≤ 1 := hv.2.trans sp.right
  have hBi := hB.inside_patch hu0 hv1 ku kv
  obtain ⟨C, hC, hCs, hg⟩ := W.gain Z.σ0 (by
    have h1 := div_le_div_of_nonneg_right Z.small hT.le
    refine le_trans (le_of_eq ?_) (h1.trans_eq ?_)
    · rw [he]; field_simp
    · ring) (by
    have h1 := div_le_div_of_nonneg_right Z.μℓ hT.le
    exact h1.trans_eq (by ring)) hBi
  have eG : (n:ℝ)*(σ^2*(2*M*(h/T))^3/200) = winGain σ h M := by
    rw [hn, winGain]; field_simp
  refine ⟨u, v, C, ⟨hu.1, huv, hv.2, ⟨ku, kv⟩, ⟨u1.le, by linarith⟩, hC,
    fun b hb => (hCs b hb).trans hw, ?_⟩⟩
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [← eG]
  rcases hg with hg | hg
  · exact .inl (mul_le_mul_of_nonneg_left hg hn0)
  rw [hmix, affine_gain hD.cont (primit_cont hs) X huv hBi hC] at hg
  by_contra! hc
  obtain ⟨c1, c2⟩ := hc
  have hnp : (0:ℝ) < n := by rw [hn]; positivity
  have c1' := lt_of_mul_lt_mul_left c1 hn0
  have c2' := lt_of_mul_lt_mul_left c2 hn0
  have c3 := mul_le_mul_of_nonneg_left c1'.le (sub_nonneg.mpr hθ1)
  have c4 := mul_lt_mul_of_pos_left c2' hθ
  linarith

end OracleCount.SlopeNeeded
