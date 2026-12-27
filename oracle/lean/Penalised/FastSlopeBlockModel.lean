module
public import Penalised.FastWienerPhysical
public import Penalised.FastWienerCriterion
import Mathlib.Tactic

/-! Identities for frozen heights and the signed Brownian cost. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockModel
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost
open scoped Classical

variable {b u r h L l t : ℝ} {e : Bin}

/-- b has the sign of the derivative. In physical coordinates it is r f' / √6. -/
structure Scale (b u r h L : ℝ) : Prop where
  height : 0 < u
  length : 0 < r
  width : 0 < h
  level : 0 < L
  balance : r*b^2 = u

def coord (y h r x : ℝ) := y+h*r*x
def trend (b x : ℝ) := b*√6*x
def shift (L : ℝ) (W : Path) (e : Bin) :=
  (W e.2-W e.1)/√L/(e.2-e.1)
def target (b L : ℝ) (W : Path) (e : Bin) :=
  b*(√6*((e.1+e.2)/2) + shift L W e)
def potential (L : ℝ) (W : Path) (x : ℝ) :=
  2*L*x^3 + 2*√6*√L*(x * W x - ∫ y in (0:ℝ)..x, W y)
def gain (L : ℝ) (W : Path) (e : Bin) :=
  potential L W e.2 - potential L W e.1 -
    (L*cubic e - √L*xterm W e - Local.noise W e)
def riskTerm (L : ℝ) (W : Path) (e : Bin) := cubic e + Local.noise W e/L

theorem Scale.mono (s : Scale b u r h L) (y : ℝ) : StrictMono (coord y h r) :=
  fun _ _ h' => add_lt_add_right (mul_lt_mul_of_pos_left h' (mul_pos s.width s.length)) _

theorem length_eq (y h r l t : ℝ) : coord y h r t - coord y h r l = h*r*(t-l) := by
  unfold coord
  ring

theorem square (hL : 0 < L) (he : e.1 < e.2) (W : Path) :
    L*(e.2-e.1)*shift L W e ^ 2 = Local.noise W e := by
  have := sub_pos.mpr he
  rw [shift,div_pow,div_pow,sq_sqrt hL.le,Local.noise]
  field_simp

theorem Scale.gain_eq (s : Scale b u r h L) (he : e.1 < e.2) (W : Path) :
    L*r*(e.2-e.1)/u * target b L W e ^ 2 = gain L W e := by
  have hu := s.height
  have hL := s.level
  have hw := sub_pos.mpr he
  have h₁ : L*(e.2-e.1)*shift L W e = √L*(W e.2-W e.1) := by
    rw [shift]
    field_simp
    rw [sq_sqrt hL.le,mul_comm]
  have h₂ := square hL he W
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (W.continuous.intervalIntegrable (0:ℝ) e.1) (W.continuous.intervalIntegrable e.1 e.2)
  rw [target,mul_pow,show ∀ x : ℝ, L*r*(e.2-e.1)/u * (b^2*x) =
    L*(e.2-e.1)*x by intro x; field_simp; rw [← s.balance]]
  simp only [gain,potential,xterm,cubic,Local.cross,← ha]
  linear_combination (√6*(e.1+e.2))*h₁ + h₂ +
    (L*(e.2-e.1)*((e.1+e.2)/2)^2)*(sq_sqrt (show (0:ℝ) ≤ 6 by norm_num))

theorem quadratic (a d l t : ℝ) :
    (∫ x in l..t, (a*x-d)^2) =
      (t-l)*((a*((l+t)/2)-d)^2 + a^2*(t-l)^2/12) := by
  let P (x : ℝ) := a^2*x^3/3-a*d*x^2+d^2*x
  have hv (x : ℝ) : HasDerivAt P ((a*x-d)^2) x := by
    have hh := hasDerivAt_id' x
    convert ((((hh.pow 3).const_mul (a^2)).div_const 3).sub
      ((hh.pow 2).const_mul (a*d))).add (hh.const_mul (d^2)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hv x)
    ((show Continuous fun x => (a*x-d)^2 by fun_prop).intervalIntegrable l t)]
  unfold P
  ring

theorem Scale.risk_eq (s : Scale b u r h L) (he : e.1 < e.2) (W : Path) :
    r/u * (∫ x in e.1..e.2, (trend b x-target b L W e)^2) = riskTerm L W e := by
  have hu := s.height
  have hL := s.level
  unfold trend
  rw [quadratic,target,show b*√6*((e.1+e.2)/2)-b*(√6*((e.1+e.2)/2) + shift L W e) =
    -b*shift L W e by ring,mul_pow,mul_pow,sq_sqrt (by norm_num),neg_sq,riskTerm,cubic,
    ← square hL he W]
  field_simp
  rw [← s.balance]
  ring

end OracleCount.Penalised.Extreme.Fast.SlopeBlockModel
