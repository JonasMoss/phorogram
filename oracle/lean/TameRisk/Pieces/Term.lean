module

public import TameRisk.Pieces.Cheap

/-! # One term of the roughness, for a monotone function

Let g = f², u = 1 + g and G = u^(-κ). If g^s is integrable with s > 2 and 2/3 < p < s/(s+1), take
κ = (s(1-p) - p)/p > 0. If G moves by at most D on (l,r), then the term of (l,r] in the roughness of order p is at most
D/κ + ∫ u^s over (l,r]. Both parts add up over disjoint intervals, since G is bounded. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Pieces
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk SquareRisk SquareRisk.Facts

variable {f G : ℝ → ℝ} {a b d D κ l p r s u : ℝ}

/-- The distance from u to d^(-1/κ), in terms of u^(-κ). -/
theorem gap (hκ : 0 < κ) (hu : 1 ≤ u) (hd : 0 < d) (h : u ^ (-κ) ≤ d) (hD : d ≤ u ^ (-κ) + D) :
    (u - d ^ (-1/κ)) ^ 2 ≤ (D/κ * u ^ (1+κ)) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hc : 0 < d ^ (-1/κ) := Real.rpow_pos_of_pos hd _
  have h1 : 1 ≤ u ^ κ * d := by
    have := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hu0 κ).le
    rwa [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero] at this
  have h2 : u ^ κ * d ≤ 1 + u ^ κ * D := by
    have := mul_le_mul_of_nonneg_left hD (Real.rpow_pos_of_pos hu0 κ).le
    rwa [mul_add, ← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero] at this
  have hpos : 0 < u ^ κ * d := by linarith
  have h3 : Real.log (u / d ^ (-1/κ)) = Real.log (u ^ κ * d) / κ := by
    rw [Real.log_div hu0.ne' hc.ne', Real.log_mul (Real.rpow_pos_of_pos hu0 κ).ne' hd.ne',
      Real.log_rpow hd, Real.log_rpow hu0]
    field_simp; ring
  have h4 : d ^ (-1/κ) ≤ u := by
    have : 0 ≤ Real.log (u / d ^ (-1/κ)) := by rw [h3]; exact div_nonneg (Real.log_nonneg h1) hκ.le
    exact (one_le_div hc).mp ((Real.log_nonneg_iff (by positivity)).mp this)
  have h5 := Real.one_sub_inv_le_log_of_pos (show 0 < u / d ^ (-1/κ) by positivity)
  have h6 : Real.log (u ^ κ * d) ≤ u ^ κ * D := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  rw [h3, inv_div] at h5
  have h7 : 1 - d ^ (-1/κ) / u ≤ u ^ κ * D / κ := h5.trans (by gcongr)
  refine pow_le_pow_left₀ (by linarith) ?_ 2
  calc u - d ^ (-1/κ) = u * (1 - d ^ (-1/κ) / u) := by field_simp
    _ ≤ u * (u ^ κ * D / κ) := by gcongr
    _ = _ := by rw [Real.rpow_add hu0, Real.rpow_one]; ring

/-- The exponent κ. -/
def kap (p s : ℝ) : ℝ := (s*(1-p) - p)/p

/-- (1+f²)^s on the unit interval. -/
def top (f : ℝ → ℝ) (s x : ℝ) : ℝ := (1 + sq f x) ^ s

/-- One term of the roughness of f². -/
theorem term (h : QDens f) (hi : IntervalIntegrable (top f s) volume l r) (hp : 2/3 < p) (hp1 : p < 1)
    (hκ : 0 < kap p s) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hd : 0 < d) (hD : 0 ≤ D)
    (hG : ∀ x ∈ Ioo l r, (1 + sq f x) ^ (-kap p s) ≤ d ∧ d ≤ (1 + sq f x) ^ (-kap p s) + D) :
    (bias (sq f) l r / (r-l)) ^ (p/2) * (r-l) ^ (1-p) ≤ D / kap p s + ∫ x in l..r, top f s x := by
  have hp0 : 0 < p := by linarith
  set κ := kap p s with hκe
  set N := ∫ x in l..r, top f s x
  set θ := 2*(1-p)/p
  have hL : 0 < r - l := sub_pos.mpr hlr
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hp0.le
  have hθ1 : θ ≤ 1 := (div_le_one hp0).mpr (by linarith)
  have hu (x : ℝ) : 1 ≤ 1 + sq f x := le_add_of_nonneg_right (sq_nonneg' f x)
  have hs : 0 < s := by
    have : 0 < s*(1-p) - p := by simpa [κ, kap, hp0] using hκ
    nlinarith
  have hN : r - l ≤ N := by
    have := intervalIntegral.integral_mono_on hlr.le (intervalIntegrable_const (c := (1:ℝ))) hi
      fun x _ => Real.one_le_rpow (hu x) hs.le
    simpa using this
  have hN0 : 0 < N := hL.trans_le hN
  set m := N/(r-l)
  have hm : 0 < m := by positivity
  set c := d ^ (-1/κ) - 1
  have hpt (x) (hx : x ∈ Ioo l r) :
      (sq f x - c)^2 ≤ (D/κ)^2 * m^(θ-1) * (θ * top f s x + (1-θ)*m) := by
    have h1 := gap hκ (hu x) hd (hG x hx).1 (hG x hx).2
    have hu0 : 0 < 1 + sq f x := by linarith [hu x]
    have h2 := Real.geom_mean_le_arith_mean2_weighted hθ0 (sub_nonneg.mpr hθ1)
      (Real.rpow_nonneg hu0.le s) hm.le (by ring)
    have e1 : ((1 + sq f x) ^ (1+κ)) ^ 2 = ((1 + sq f x) ^ s) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_mul hu0.le]
      congr 1
      simp only [κ, kap, θ]; push_cast; field_simp; ring
    have e2 : m^(θ-1) * m^(1-θ) = 1 := by rw [← Real.rpow_add hm]; simp
    calc (sq f x - c)^2 = (1 + sq f x - d ^ (-1/κ))^2 := by simp only [c]; ring
      _ ≤ (D/κ)^2 * ((1 + sq f x) ^ s) ^ θ := by rw [← e1, ← mul_pow]; exact h1
      _ = (D/κ)^2 * m^(θ-1) * (((1 + sq f x) ^ s) ^ θ * m^(1-θ)) := by
        linear_combination (-(D/κ)^2 * ((1 + sq f x) ^ s) ^ θ) * e2
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hb : bias (sq f) l r ≤ (D/κ)^2 * m^θ * (r-l) := by
    have hc := (nice_cut h).two
    rw [← bias_congr (sq_eqOn (cut_eqOn f)) hl hlr.le hr]
    have hi' : IntervalIntegrable (fun x => (D/κ)^2 * m^(θ-1) * (θ * top f s x + (1-θ)*m))
      volume l r := ((hi.const_mul θ).add intervalIntegrable_const).const_mul _
    refine (hc.bias_le hlr c).trans ((intervalIntegral.integral_mono_on_of_le_Ioo hlr.le
      (hc.sq_int c l r) hi' fun x hx => ?_).trans_eq ?_)
    · rw [sq_eqOn (cut_eqOn f) ⟨hl.trans_lt hx.1, hx.2.le.trans hr⟩]; exact hpt x hx
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi.const_mul θ)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, Real.rpow_sub_one hm.ne']
      have e : N = m * (r-l) := by simp only [m]; field_simp
      change (D/κ)^2 * (m^θ/m) * (θ * N + _) = _
      rw [e]; field_simp; ring
  have hDκ : 0 ≤ D/κ := div_nonneg hD hκ.le
  calc (bias (sq f) l r / (r-l)) ^ (p/2) * (r-l) ^ (1-p)
      ≤ ((D/κ)^2 * m^θ) ^ (p/2) * (r-l) ^ (1-p) := by
        gcongr
        · exact div_nonneg (bias_nonneg hlr.le) hL.le
        · rwa [div_le_iff₀ hL]
    _ = (D/κ)^p * N^(1-p) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hDκ,
          ← Real.rpow_mul hm.le, mul_assoc]
        have e1 : ((2:ℕ):ℝ) * (p/2) = p := by push_cast; ring
        have e2 : θ * (p/2) = 1-p := by simp only [θ]; field_simp
        rw [e1, e2, ← Real.mul_rpow hm.le hL.le]
        congr 2; simp only [m]; field_simp
    _ ≤ p * (D/κ) + (1-p) * N :=
        Real.geom_mean_le_arith_mean2_weighted hp0.le (by linarith) hDκ hN0.le (by ring)
    _ ≤ D/κ + N := by nlinarith

/-- A monotone G between 0 and 1 on (a,b): one function w measures how much it moves. -/
theorem weight (h0 : ∀ x, 0 < G x) (h1 : ∀ x, G x ≤ 1) (hG : Mono G (Ioo a b)) :
    ∃ w : ℝ → ℝ, Monotone w ∧ ∀ l r, a ≤ l → l < r → r ≤ b →
      ∃ d, 0 < d ∧ ∀ x ∈ Ioo l r, G x ≤ d ∧ d ≤ G x + (w r - w l) := by
  classical
  have key (H : ℝ → ℝ) (H0 : ∀ x, 0 ≤ H x) (H1 : ∀ x, H x ≤ 1) (hH : MonotoneOn H (Ioo a b)) :
      Monotone fun x => if x ≤ a then 0 else if x < b then H x else 1 := by
    intro x y hxy
    dsimp only
    split_ifs <;> first
      | exact le_rfl
      | exact H0 _
      | exact H1 _
      | exact zero_le_one
      | (exfalso; linarith)
      | exact hH ⟨not_le.mp ‹_›, ‹_›⟩ ⟨not_le.mp ‹_›, ‹_›⟩ hxy
  rcases hG with h | h
  · refine ⟨_, key G (fun x => (h0 x).le) h1 h, fun l r hal hlr hrb => ?_⟩
    have hr : ¬ r ≤ a := not_le.mpr (hal.trans_lt hlr)
    refine ⟨if r < b then G r else 1, by split_ifs; exacts [h0 r, one_pos], fun x hx => ?_⟩
    have hx' : x ∈ Ioo a b := ⟨hal.trans_lt hx.1, hx.2.trans_le hrb⟩
    simp only [ite_eq_right hr, ite_eq_left (hlr.trans_le hrb)]
    constructor
    · split_ifs with c
      exacts [h hx' ⟨not_le.mp hr, c⟩ hx.2.le, h1 x]
    · have : (if l ≤ a then 0 else G l) ≤ G x := by
        split_ifs with c
        exacts [(h0 x).le, h ⟨not_le.mp c, hlr.trans_le hrb⟩ hx' hx.1.le]
      linarith
  · refine ⟨_, key (fun x => 1 - G x) (fun x => by linarith [h1 x]) (fun x => by linarith [h0 x])
      fun x hx y hy hxy => by linarith [h hx hy hxy], fun l r hal hlr hrb => ?_⟩
    have hr : ¬ r ≤ a := not_le.mpr (hal.trans_lt hlr)
    refine ⟨if l ≤ a then 1 else G l, by split_ifs; exacts [one_pos, h0 l], fun x hx => ?_⟩
    have hx' : x ∈ Ioo a b := ⟨hal.trans_lt hx.1, hx.2.trans_le hrb⟩
    simp only [ite_eq_right hr, ite_eq_left (hlr.trans_le hrb)]
    constructor
    · split_ifs with c
      exacts [h1 x, h ⟨not_le.mp c, hlr.trans_le hrb⟩ hx' hx.1.le]
    · have : 1 - G x ≤ if r < b then 1 - G r else 1 := by
        split_ifs with c
        exacts [by linarith [h hx' ⟨not_le.mp hr, c⟩ hx.2.le], by linarith [h0 x]]
      split_ifs at this ⊢ <;> linarith

end OracleCount.TameRisk.Pieces
