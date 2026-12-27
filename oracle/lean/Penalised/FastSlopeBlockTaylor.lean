module
public import Penalised.FastSlopeBlockModel
import Mathlib.Tactic

/-! A quantitative quadratic approximation with both arguments moving. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockTaylor
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel
open scoped Classical

variable {x y X Y u h M δ γ ρ : ℝ}

structure Window (u h M δ : ℝ) : Prop where
  pos : 0 < u
  width : 0 < h
  size : 0 ≤ M
  nonneg : 0 ≤ δ
  narrow : h*M/u ≤ 1/2

/-- x is approximated by u+hX. -/
def Near (u h M δ x X : ℝ) := |x-u| ≤ h*M ∧ |x-u-h*X| ≤ h*δ

theorem Window.anchor (s : Window u h M δ) : Near u h M δ u 0 := by
  simp [Near,mul_nonneg s.width.le s.size,mul_nonneg s.width.le s.nonneg]

theorem Window.positive (s : Window u h M δ) (hx : |x-u| ≤ h*M) : 0 < x := by
  linarith only [s.pos,(div_le_iff₀ s.pos).mp s.narrow,(abs_le.mp hx).1]

theorem relative (hu : 0 < u) (hx : |x-u| ≤ h*M) : |x/u-1| ≤ h*M/u := by
  rw [div_sub_one hu.ne',abs_div,abs_of_pos hu]
  exact div_le_div_of_nonneg_right hx hu.le

theorem Window.curve (s : Window u h M δ) (hg : 0 ≤ γ)
    (hx : |x-u| ≤ h*M) (hy : |y-u| ≤ h*M) :
    |powerDev γ x y - u^(γ-1)*(x-y)^2| ≤
      modulus (γ-1)*(h*M/u)*(u^(γ-1)*(x-y)^2) := by
  have hu := s.pos
  have h₁ := s.positive hx
  have h₂ := s.positive hy
  have ht (z : ℝ) (hz : z ∈ uIcc x y) :
      (1-modulus (γ-1)*(h*M/u))*u^(γ-1) ≤ z^(γ-1) ∧
      z^(γ-1) ≤ (1+modulus (γ-1)*(h*M/u))*u^(γ-1) := by
    have h : |z-u| ≤ h*M := by
      rw [abs_le] at hx hy ⊢
      exact ⟨by linarith only [(le_min (show u-h*M ≤ x by linarith)
        (show u-h*M ≤ y by linarith)).trans hz.1],
        by linarith only [hz.2.trans (max_le (show x ≤ u+h*M by linarith)
          (show y ≤ u+h*M by linarith))]⟩
    have hr := relative hu h
    have hb := (mod_bound (γ-1) _ (hr.trans s.narrow)).trans
      (mul_le_mul_of_nonneg_left hr (mod_nonneg (γ-1)))
    rw [div_rpow (s.positive h).le hu.le,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
      le_div_iff₀ (rpow_pos_of_pos hu _),div_le_iff₀ (rpow_pos_of_pos hu _)] at hb
    constructor <;> linarith only [hb.1,hb.2]
  have hl := Bias.curvature hg h₁ h₂ (fun z hz => (ht z hz).1)
  have hr := Bias.upper_curvature hg h₁ h₂ (fun z hz => (ht z hz).2)
  rw [powerDev,abs_le]
  constructor <;> linarith only [hl,hr]

def err (γ M ρ δ : ℝ) := modulus (γ-1)*ρ*(2*M)^2 + 2*δ*(4*M+2*δ)

theorem err_nn (γ M : ℝ) (hρ : 0 ≤ ρ) (hd : 0 ≤ δ) (hm : 0 ≤ M) :
    0 ≤ err γ M ρ δ := by
  have := mod_nonneg (γ-1)
  unfold err
  positivity

theorem Window.approx (s : Window u h M δ) (hg : 0 ≤ γ)
    (hx : Near u h M δ x X) (hy : Near u h M δ y Y) :
    |powerDev γ x y - u^(γ-1)*h^2*(X-Y)^2| ≤
      u^(γ-1)*h^2*err γ M (h*M/u) δ := by
  have hu := s.pos
  have hh := s.width
  have hm := s.size
  have hd := s.nonneg
  have hk := mod_nonneg (γ-1)
  have ha : |x-y| ≤ 2*(h*M) := by
    rw [← sub_sub_sub_cancel_right x y u,two_mul]
    exact (abs_sub ..).trans (add_le_add hx.1 hy.1)
  have hb : |x-y-h*(X-Y)| ≤ 2*(h*δ) := by
    rw [show x-y-h*(X-Y) = x-u-h*X-(y-u-h*Y) by ring,two_mul]
    exact (abs_sub ..).trans (add_le_add hx.2 hy.2)
  have hc := ScanPower.perturb ha ((abs_abs_sub_abs_le ..).trans hb)
  refine (abs_sub_le _ (u^(γ-1)*(x-y)^2) _).trans ?_
  rw [show u^(γ-1)*h^2*(X-Y)^2 = u^(γ-1)*(h*(X-Y))^2 by ring,
    ← mul_sub,abs_mul,abs_of_pos (rpow_pos_of_pos hu (γ-1))]
  have h₀ : (x-y)^2 ≤ (2*(h*M))^2 := by rw [← sq_abs]; gcongr
  refine (add_le_add ((s.curve hg hx.1 hy.1).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ (by positivity))
      (by positivity))) (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq ?_
  unfold err
  ring

end OracleCount.Penalised.Extreme.Fast.SlopeBlockTaylor
