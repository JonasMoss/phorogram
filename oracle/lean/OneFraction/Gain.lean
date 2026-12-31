import OneFraction.Couple
import AllowedBins.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The gain of one cut

A bin of width h is cut at the share p. The heights of the histogram are u and v on the two sides and
z before the cut. U, V and Z are the mean densities. The gain of the score is the squared standardized
number of observations on the left, up to a factor, plus the bias that the cut removes. -/
open Real
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins

/-- The entropy function is close to a square near 1. -/
theorem entropy_near {x ω : ℝ} (h : |x-1| ≤ ω) (hω : ω ≤ 1/2) :
    |x*log x - x + 1 - (x-1)^2/2| ≤ 4*ω*(x-1)^2 := by
  set y := 1 - x
  have hy : |y| ≤ ω := by rw [abs_sub_comm]; exact h
  have hy1 : |y| < 1 := by linarith
  have a := abs_log_sub_add_sum_range_le hy1 2
  have e1 : ∑ i ∈ Finset.range 2, y^(i+1)/((i:ℝ)+1) = y + y^2/2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have e2 : 1 - y = x := by simp only [y]; ring
  rw [e1, e2] at a
  have b : |y|^(2+1)/(1-|y|) ≤ 2*ω*y^2 := by
    rw [div_le_iff₀ (by linarith), pow_succ, sq_abs]
    nlinarith [mul_nonneg (sq_nonneg y) (abs_nonneg y), mul_nonneg (sq_nonneg y) (show 0 ≤ ω-|y| by linarith),
      mul_nonneg (sq_nonneg y) (show 0 ≤ ω by linarith [abs_nonneg y]),
      mul_nonneg (mul_nonneg (sq_nonneg y) (show 0 ≤ ω by linarith [abs_nonneg y])) (show 0 ≤ 1/2-|y| by linarith)]
  have c := a.trans b
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 3/2 := by linarith
  have e3 : x*log x - x + 1 - (x-1)^2/2 = x*(y + y^2/2 + log x) + y^3/2 := by simp only [y]; ring
  rw [e3, show (x-1)^2 = y^2 by simp only [y]; ring]
  refine (abs_add_le _ _).trans ?_
  have d1 : |x*(y + y^2/2 + log x)| ≤ 3/2*(2*ω*y^2) := by
    rw [abs_mul, abs_of_nonneg x0]
    exact mul_le_mul x1 c (abs_nonneg _) (by norm_num)
  have d2 : |y^3/2| ≤ ω*y^2/2 := by
    rw [abs_div, abs_two, pow_succ, abs_mul, abs_of_nonneg (sq_nonneg y)]
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg y)]
  have : 0 ≤ ω*y^2 := mul_nonneg (by linarith [abs_nonneg y]) (sq_nonneg y)
  linarith

/-- The gain per unit of width. -/
def rise : Score → ℝ → ℝ → ℝ → ℝ
  | .squares, p, u, v => p*(1-p)*(u-v)^2
  | .likelihood, p, u, v => 2*(p*u*log u + (1-p)*v*log v - (p*u+(1-p)*v)*log (p*u+(1-p)*v))

/-- The factor between the gain and the squared standardized number. -/
def size : Score → ℝ → ℝ
  | .squares, c => c
  | .likelihood, _ => 1

/-- The inverse height for likelihood. -/
def inv : Score → ℝ → ℝ
  | .squares, _ => 1
  | .likelihood, z => 1/z

theorem rise_near (s : Score) {p u v ω z : ℝ} (hz : z = p*u+(1-p)*v) (z0 : 0 < z) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (hu : |u-z| ≤ ω*z) (hv : |v-z| ≤ ω*z) (hω : ω ≤ 1/2) (hω0 : 0 ≤ ω) :
    |rise s p u v - inv s z*(p*(1-p)*(u-v)^2)| ≤ 8*ω*(inv s z*(p*(1-p)*(u-v)^2)) := by
  have q0 := sub_nonneg.2 p1
  cases s with
  | squares =>
    simp only [rise, inv, one_mul, sub_self, abs_zero]
    positivity
  | likelihood =>
    have scale (x : ℝ) (h : |x-z| ≤ ω*z) : |x/z-1| ≤ ω := by
      rw [show x/z-1 = (x-z)/z by field_simp, abs_div, abs_of_pos z0, div_le_iff₀ z0]; exact h
    have a := entropy_near (scale u hu) hω
    have b := entropy_near (scale v hv) hω
    have pos (x : ℝ) (h : |x-z| ≤ ω*z) : 0 < x := by nlinarith [(abs_le.1 h).1]
    have lu : log (u/z) = log u - log z := log_div (pos u hu).ne' z0.ne'
    have lv : log (v/z) = log v - log z := log_div (pos v hv).ne' z0.ne'
    rw [lu] at a
    rw [lv] at b
    have e : rise .likelihood p u v - inv .likelihood z*(p*(1-p)*(u-v)^2) =
        2*z*(p*(u/z*(log u-log z) - u/z + 1 - (u/z-1)^2/2) + (1-p)*(v/z*(log v-log z) - v/z + 1 - (v/z-1)^2/2)) := by
      simp only [rise, inv, ← hz]
      have : p*(1-p)*(u-v)^2 = p*(u-z)^2+(1-p)*(v-z)^2 := by rw [hz]; ring
      rw [this]
      have k : z*log z = p*u*log z + (1-p)*v*log z := by rw [hz]; ring
      field_simp
      linear_combination (2*z)*(-k) + 2*z*(-hz)
    have e2 : 1/z*(p*(1-p)*(u-v)^2) = z*(p*(u/z-1)^2 + (1-p)*(v/z-1)^2) := by
      have : p*(1-p)*(u-v)^2 = p*(u-z)^2+(1-p)*(v-z)^2 := by rw [hz]; ring
      rw [this]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2*z)]
    simp only [inv, e2]
    have f1 := abs_add_le (p*(u/z*(log u-log z) - u/z + 1 - (u/z-1)^2/2)) ((1-p)*(v/z*(log v-log z) - v/z + 1 - (v/z-1)^2/2))
    rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg q0] at f1
    have f2 := f1.trans (add_le_add (mul_le_mul_of_nonneg_left a p0) (mul_le_mul_of_nonneg_left b q0))
    refine (mul_le_mul_of_nonneg_left f2 (by positivity)).trans (le_of_eq (by ring))

/-- All heights near one another. -/
structure Close (s : Score) (p u v U V z Z m ω : ℝ) : Prop where
  hz : z = p*u+(1-p)*v
  z0 : m/2 ≤ z
  hu : |u-z| ≤ ω*z
  hv : |v-z| ≤ ω*z
  hzZ : |z-Z| ≤ ω*Z
  hU : |U-Z| ≤ ω*Z
  hV : |V-Z| ≤ ω*Z
  Z0 : 0 < Z

/-- The constant in front of the bias. -/
def biasC (m ω : ℝ) : ℝ := (1+8*ω)*(1+1/ω)*(1+ω)^2*(1+2/m)

set_option maxHeartbeats 1000000 in
theorem gain_bounds (s : Score) {p u v U V z Z m ω Q s2 : ℝ} (h : Close s p u v U V z Z m ω) (hm : 0 < m)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (hω0 : 0 < ω) (hω : ω ≤ 1/8) (hQ : 0 ≤ Q) (hs2 : 0 ≤ s2)
    (hs : Q*(p*(1-p))*((u-v) - z/Z*(U-V))^2 = s2*(z*(U*V/Z^2))) :
    (∀ M, U ≤ M → Q*rise s p u v ≤ (1+8*ω)*(1+ω)^3*size s M*s2 + biasC m ω*(Q*(p*(1-p)*(U-V)^2))) ∧
    ∀ c, 0 ≤ c → c ≤ U → (1-8*ω)*(1-ω)^3*size s c*s2 - biasC m ω*(Q*(p*(1-p)*(U-V)^2)) ≤ Q*rise s p u v := by
  have z0 : 0 < z := by linarith [h.z0]
  have Z0 := h.Z0
  have q0 := sub_nonneg.2 p1
  have n := abs_le.1 (rise_near s h.hz z0 p0 p1 h.hu h.hv (by linarith) hω0.le)
  set P := p*(1-p)
  have P0 : 0 ≤ P := mul_nonneg p0 q0
  set i := inv s z
  have i0 : 0 ≤ i := by simp only [i]; cases s <;> simp only [inv] <;> positivity
  have i1 : i ≤ 1+2/m := by
    simp only [i]; cases s <;> simp only [inv]
    · have : 0 ≤ 2/m := by positivity
      linarith
    · have : 1/z ≤ 2/m := by rw [div_le_div_iff₀ z0 hm]; linarith [h.z0]
      linarith
  set a := (u-v) - z/Z*(U-V)
  set b := z/Z*(U-V)
  have hab : u-v = a+b := by simp only [a, b]; ring
  have rz : z/Z ≤ 1+ω := by rw [div_le_iff₀ Z0]; linarith [(abs_le.1 h.hzZ).2]
  have rz' : 1-ω ≤ z/Z := by rw [le_div_iff₀ Z0]; linarith [(abs_le.1 h.hzZ).1]
  have rU : U/Z ≤ 1+ω := by rw [div_le_iff₀ Z0]; linarith [(abs_le.1 h.hU).2]
  have rU' : 1-ω ≤ U/Z := by rw [le_div_iff₀ Z0]; linarith [(abs_le.1 h.hU).1]
  have rV : V/Z ≤ 1+ω := by rw [div_le_iff₀ Z0]; linarith [(abs_le.1 h.hV).2]
  have rV' : 1-ω ≤ V/Z := by rw [le_div_iff₀ Z0]; linarith [(abs_le.1 h.hV).1]
  have w1 : 0 ≤ 1-ω := by linarith
  have vZ : 0 ≤ V/Z := w1.trans rV'
  have zZ : 0 ≤ z/Z := w1.trans rz'
  have U0 : 0 ≤ U := by have := mul_le_mul_of_nonneg_right rU' Z0.le; rw [div_mul_cancel₀ _ Z0.ne'] at this; nlinarith
  -- the bias part
  have hb : Q*P*(i*b^2) ≤ (1+ω)^2*(1+2/m)*(Q*(P*(U-V)^2)) := by
    have k : (z/Z)^2 ≤ (1+ω)^2 := pow_le_pow_left₀ (by positivity) rz 2
    have : i*(z/Z)^2 ≤ (1+2/m)*(1+ω)^2 := mul_le_mul i1 k (by positivity) (by positivity)
    calc _ = (i*(z/Z)^2)*(Q*(P*(U-V)^2)) := by simp only [b]; ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))
  have hb0 : 0 ≤ Q*P*(i*b^2) := by positivity
  set BB := Q*(P*(U-V)^2)
  have BB0 : 0 ≤ BB := by positivity
  -- the noise part
  have ha : Q*P*(i*a^2) = s2*(i*(z*(U*V/Z^2))) := by linear_combination i*hs
  have up (M : ℝ) (hM : U ≤ M) : i*(z*(U*V/Z^2)) ≤ (1+ω)^2*size s M := by
    simp only [i]; cases s with
    | squares =>
      simp only [inv, size, one_mul]
      calc _ = (z/Z)*(V/Z)*U := by field_simp
        _ ≤ (1+ω)*(1+ω)*M := by gcongr
        _ = _ := by ring
    | likelihood =>
      simp only [inv, size, mul_one]
      calc _ = (U/Z)*(V/Z) := by field_simp
        _ ≤ (1+ω)*(1+ω) := by gcongr
        _ = _ := by ring
  have low (c : ℝ) (c0 : 0 ≤ c) (hc : c ≤ U) : (1-ω)^2*size s c ≤ i*(z*(U*V/Z^2)) := by
    simp only [i]; cases s with
    | squares =>
      simp only [inv, size, one_mul]
      calc _ = (1-ω)*(1-ω)*c := by ring
        _ ≤ (z/Z)*(V/Z)*U := by gcongr
        _ = _ := by field_simp
    | likelihood =>
      simp only [inv, size, mul_one]
      calc _ = (1-ω)*(1-ω) := by ring
        _ ≤ (U/Z)*(V/Z) := by gcongr
        _ = _ := by field_simp
  have s0 : 0 ≤ Q*P*(i*(u-v)^2) := by positivity
  constructor
  · intro M hM
    have sq : (u-v)^2 ≤ (1+ω)*a^2 + (1+1/ω)*b^2 := by
      have : (1+ω)*a^2 + (1+1/ω)*b^2 - (a+b)^2 = (ω*a-b)^2/ω := by field_simp; ring
      have : 0 ≤ (ω*a-b)^2/ω := by positivity
      rw [hab]; linarith
    have r1 : Q*rise s p u v ≤ (1+8*ω)*(Q*P*(i*(u-v)^2)) := by
      have := mul_le_mul_of_nonneg_left n.2 hQ; linarith
    have r2 : Q*P*(i*(u-v)^2) ≤ (1+ω)*(Q*P*(i*a^2)) + (1+1/ω)*(Q*P*(i*b^2)) := by
      have := mul_le_mul_of_nonneg_left sq (show 0 ≤ Q*P*i by positivity); linarith
    have r3 : Q*P*(i*a^2) ≤ (1+ω)^2*size s M*s2 := by
      rw [ha]; have := mul_le_mul_of_nonneg_left (up M hM) hs2; linarith
    have r4 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+1/ω by positivity)
    have r5 := mul_le_mul_of_nonneg_left r3 (show 0 ≤ 1+ω by positivity)
    refine r1.trans ((mul_le_mul_of_nonneg_left (r2.trans (add_le_add r5 r4)) (by positivity)).trans (le_of_eq ?_))
    simp only [biasC]; ring
  · intro c c0 hc
    have sq : (1-ω)*a^2 - 1/ω*b^2 ≤ (u-v)^2 := by
      have : (a+b)^2 - ((1-ω)*a^2 - 1/ω*b^2) = (ω*a+b)^2/ω + b^2 := by field_simp; ring
      have : 0 ≤ (ω*a+b)^2/ω + b^2 := by positivity
      rw [hab]; linarith
    have r1 : (1-8*ω)*(Q*P*(i*(u-v)^2)) ≤ Q*rise s p u v := by
      have := mul_le_mul_of_nonneg_left n.1 hQ; linarith
    have r2 : (1-ω)*(Q*P*(i*a^2)) - 1/ω*(Q*P*(i*b^2)) ≤ Q*P*(i*(u-v)^2) := by
      have := mul_le_mul_of_nonneg_left sq (show 0 ≤ Q*P*i by positivity); linarith
    have r3 : (1-ω)^2*size s c*s2 ≤ Q*P*(i*a^2) := by
      rw [ha]; have := mul_le_mul_of_nonneg_left (low c c0 hc) hs2; linarith
    have r4 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1/ω by positivity)
    have r5 := mul_le_mul_of_nonneg_left r3 w1
    have r6 : (1-ω)*((1-ω)^2*size s c*s2) - 1/ω*((1+ω)^2*(1+2/m)*BB) ≤ Q*P*(i*(u-v)^2) := by linarith
    have r7 := (mul_le_mul_of_nonneg_left r6 (show 0 ≤ 1-8*ω by linarith)).trans r1
    refine le_trans ?_ r7
    have X0 : 0 ≤ (1+ω)^2*(1+2/m)*BB := by positivity
    have k : (1-8*ω)*(1/ω) ≤ (1+8*ω)*(1+1/ω) := by
      have : 0 < 1/ω := by positivity
      nlinarith
    have k2 := mul_le_mul_of_nonneg_right k X0
    have e1 : biasC m ω*BB = (1+8*ω)*(1+1/ω)*((1+ω)^2*(1+2/m)*BB) := by simp only [biasC]; ring
    have e2 : (1-8*ω)*((1-ω)*((1-ω)^2*size s c*s2) - 1/ω*((1+ω)^2*(1+2/m)*BB)) =
      (1-8*ω)*(1-ω)^3*size s c*s2 - (1-8*ω)*(1/ω)*((1+ω)^2*(1+2/m)*BB) := by ring
    rw [e1, e2]
    exact sub_le_sub_left k2 _
end OracleCount.OneFraction
