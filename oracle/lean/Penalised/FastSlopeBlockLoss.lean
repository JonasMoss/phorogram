module
public import Penalised.FastSlopeBlockScore
import Mathlib.Tactic

/-! Realised loss on the physical cell, including the prescribed mixture at zero power. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockLoss
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}

def fitted (γ : ℝ) (X : Fin n → ℝ) (y h r : ℝ) (e : Bin) :=
  mixHeight (MarkedBase.mix γ n) (height X y h r e)

def lossError (γ u r h M δ : ℝ) := r*u^(γ-1)*err γ M (h*M/u) δ

theorem loss (s : Scale b u r h L) (k : Window u h M δ)
    (hf : Continuous f) (hg : 0 ≤ γ) (he : e.1 < e.2)
    (hx : Near u h M δ (fitted γ X y h r e) (SlopeBlockModel.target b L W e))
    (hd : ∀ x ∈ Icc e.1 e.2, Near u h M δ (f (coord y h r x)) (trend b x)) :
    |MarkedBase.cell γ f X (physical y h r e)/h^3 - u^γ*riskTerm L W e| ≤
      (e.2-e.1)*lossError γ u r h M δ := by
  have hu := s.height
  have hh := s.width
  have hr := s.length
  let z := SlopeBlockModel.target b L W e
  let G (x : ℝ) := powerDev γ (f x) (fitted γ X y h r e)
  let F (x : ℝ) := G (coord y h r x)
  let Q (x : ℝ) := u^(γ-1)*h^2*(trend b x-z)^2
  have hi : IntervalIntegrable F volume e.1 e.2 := by
    have hc : Continuous G := (((Bias.phi_cont hg).comp hf).sub continuous_const).sub
      (continuous_const.mul (hf.sub continuous_const))
    exact (hc.comp (show Continuous (coord y h r) by unfold coord; fun_prop)).intervalIntegrable _ _
  have hj : IntervalIntegrable Q volume e.1 e.2 :=
    (show Continuous Q by unfold Q trend; fun_prop).intervalIntegrable _ _
  have hq : |(∫ x in e.1..e.2, F x) - (∫ x in e.1..e.2, Q x)| ≤
      (e.2-e.1)*(u^(γ-1)*h^2*err γ M (h*M/u) δ) := by
    rw [← intervalIntegral.integral_sub hi hj]
    refine (intervalIntegral.abs_integral_le_integral_abs he.le).trans ?_
    refine (intervalIntegral.integral_mono_on he.le (hi.sub hj).abs intervalIntegrable_const
      (fun x h => k.approx hg (hd x h) hx)).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
  have heq : MarkedBase.cell γ f X (physical y h r e)/h^3 =
      r/h^2*(∫ x in e.1..e.2, F x) := by
    change (∫ x in y+h*r*e.1..y+h*r*e.2, G x)/h^3 =
      r/h^2*(∫ x in e.1..e.2, G (y+h*r*x))
    rw [intervalIntegral.integral_comp_add_mul G (by positivity : h*r ≠ 0),smul_eq_mul]
    field_simp
  have heq' : u^γ*riskTerm L W e = r/h^2*(∫ x in e.1..e.2, Q x) := by
    unfold Q z
    rw [← s.risk_eq he W,intervalIntegral.integral_const_mul,rpow_sub hu,rpow_one]
    field_simp
  rw [heq,heq',← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < r/h^2)]
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
  unfold lossError
  field_simp

end OracleCount.Penalised.Extreme.Fast.SlopeBlockLoss
