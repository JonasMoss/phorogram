module

public import HaarRisk.Potential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory ProbabilityTheory
noncomputable section
namespace OracleCount.HaarRisk
open Information

set_option maxHeartbeats 1500000

private theorem gamma_shift : Real.Gamma (127/6) =
    (15873007435437477980505511601565625 / 3656158440062976) * Real.Gamma (7/6) := by
  rw [show (127/6:ℝ) = 121/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (121/6:ℝ) = 115/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (115/6:ℝ) = 109/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (109/6:ℝ) = 103/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (103/6:ℝ) = 97/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (97/6:ℝ) = 91/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (91/6:ℝ) = 85/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (85/6:ℝ) = 79/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (79/6:ℝ) = 73/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (73/6:ℝ) = 67/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (67/6:ℝ) = 61/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (61/6:ℝ) = 55/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (55/6:ℝ) = 49/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (49/6:ℝ) = 43/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (43/6:ℝ) = 37/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (37/6:ℝ) = 31/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (31/6:ℝ) = 25/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (25/6:ℝ) = 19/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (19/6:ℝ) = 13/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (13/6:ℝ) = 7/6+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  ring

private theorem gamma_lower : (0.619:ℝ) < (Real.Gamma (7/6))^6 := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s:=20)
    (t:=127/6) (a:=1/7) (b:=6/7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (1/7:ℝ)*20+6/7*(127/6) = 21 by norm_num] at h
  have hh := pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by norm_num)).le h 7
  rw [mul_pow, ← Real.rpow_mul_natCast (Real.Gamma_pos_of_pos (by norm_num)).le,
    ← Real.rpow_mul_natCast (Real.Gamma_pos_of_pos (by norm_num)).le,
    show (1/7:ℝ)*(↑(7:ℕ):ℝ) = 1 by norm_num,
    show (6/7:ℝ)*(↑(7:ℕ):ℝ) = (↑(6:ℕ):ℝ) by norm_num, Real.rpow_one, Real.rpow_natCast,
    show (21:ℝ) = ↑(20:ℕ)+1 by norm_num, Real.Gamma_nat_eq_factorial,
    show (20:ℝ) = ↑(19:ℕ)+1 by norm_num, Real.Gamma_nat_eq_factorial,
    gamma_shift, mul_pow] at hh
  norm_num [Nat.factorial] at hh
  linarith only [hh]

public theorem haarK_pow : haarK^6 * Real.pi^3 = (3/2)^6*(2/3)^2 * (Real.Gamma (7/6))^6 := by
  rw [haarK,integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ z : ℝ, gaussianPDFReal 0 1 z • |z| ^ (4/3:ℝ) =
      (√(2 * Real.pi))⁻¹ * (|z| ^ (4/3:ℝ) * Real.exp (-(1 / 2) * |z| ^ (2 : ℝ))) := by
    intro z
    simp only [gaussianPDFReal,Real.rpow_two,sq_abs,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul]
    rw [show -z ^ 2 / 2 = -(1 / 2) * z ^ 2 by ring]
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_comp_abs (f := fun z => z ^ (4/3:ℝ) *
    Real.exp (-(1 / 2) * z ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by norm_num),
    show ((4:ℝ)/3+1)/2=7/6 by norm_num]
  have h6 : ((6:ℝ)^(1/3:ℝ))^6 = 36 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤6),
      show (1/3:ℝ)*(↑(6:ℕ):ℝ) = 2 by norm_num,Real.rpow_two]
    norm_num
  have he : ((1/2:ℝ)^(-((4:ℝ)/3+1)/2 : ℝ))^6 = 128 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),
      show -((4:ℝ)/3+1)/2 * (↑(6:ℕ):ℝ) = -((7:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),Real.rpow_natCast]
    norm_num
  have hs : √(2*Real.pi)^6 = (2*Real.pi)^3 := by
    rw [show 6 = 2*3 by rfl,pow_mul,Real.sq_sqrt (by positivity)]
  simp only [classicalK,mul_pow,div_pow,inv_pow,h6,he,hs]
  field_simp
  ring

public theorem haarK_lower : 0.682 < haarK := by
  by_contra! h
  have hn : 0 ≤ haarK := by
    unfold haarK classicalK
    positivity
  have h' := mul_le_mul (pow_le_pow_left₀ hn h 6)
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 3) (by positivity) (by positivity)
  rw [haarK_pow] at h'
  linarith only [h',gamma_lower]

@[expose] public section
namespace Adaptive

/-! Fixed-point upper rectangles for the angular integral. Scale 10⁵, 64 subintervals,
32 factors in the elementary exponential bound. The two truncated subtractions bound
the positive part at the left endpoint and the negative part at the right endpoint. -/
def rect (i : ℕ) : ℕ :=
  let D := 100000
  let N := 64
  let s := 223606
  let j := i+1
  let a := N*N+i*i
  let b := N*N+j*j
  let left := (((s+1)*(N*N-i*i)-2*i*N*D)+a-1)/a
  let right := ((2*j*N*D-s*(N*N-j*j))+b-1)/b
  let v := (max left right)^2
  let d := 6*D^2
  let x := min D ((446631*d*D+400000*2*v*32-1)/(400000*2*v*32))
  let lo := (D-x)^32/D^31
  (2*v*(D-lo)*N*N+d*a-1)/(d*a)

def total : ℕ → ℕ
  | 0 => 0
  | i+1 => total i + rect i

theorem total_eq : total 64 = 1856145 := by decide +kernel

def risk (L : ℝ) : ℝ :=
  (1+(53/20)^3/12 - 446631/400000 + L)/(53/20)

theorem separation {L : ℝ} (hL : L ≤ 4/Real.pi * ((total 64:ℝ)/(100000*64))) :
    risk L < 0.681 ∧ risk L < haarK := by
  rw [total_eq] at hL
  have hp := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
    (by norm_num) Real.pi_gt_d4.le
  have h : risk L < 0.681 := by
    unfold risk
    linarith only [hL,hp]
  exact ⟨h, h.trans (by linarith only [haarK_lower])⟩

end Adaptive
end
end OracleCount.HaarRisk
