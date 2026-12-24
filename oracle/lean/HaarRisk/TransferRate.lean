module
public import HaarRisk.SobolevTransfer
import Mathlib.Tactic

/-! A scale-free modulus. Use widths t/m and 1/(m t²) to balance
the signal and noise errors at a requested accuracy t. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {D : ℝ → ℝ → Finset ℝ} {η m t : ℝ} {f g u v : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℝ → Ω → ℝ}
    {A C H : ℝ → ℝ}

def slopeEnergy (g : ℝ → ℝ) := ∫ x in (0:ℝ)..1, g x ^ 2

private theorem slope_bound (hf : SobolevSignal f g) (hu : SobolevSignal u v)
    (he : slopeEnergy (fun x => g x-v x) ≤ 1) :
    slopeEnergy v ≤ 2*(slopeEnergy g+1) := by
  have hi := hf.sq 0 1
  have hj := (hf.sub hu).sq 0 1
  have h := intervalIntegral.integral_mono_on zero_le_one (hu.sq 0 1)
    ((hi.add hj).const_mul 2) (fun x _ => by
      nlinarith only [sq_nonneg (2*g x-v x)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj] at h
  unfold slopeEnergy at *
  linarith

private theorem clock_bound (hx : GaussianClock μ X A) (hy : GaussianClock μ Y C)
    (hxy : GaussianClock μ (fun t ω => X t ω-Y t ω) H)
    (ha : A 1-A 0 ≤ 1/m) (hh : H 1-H 0 ≤ 1/m) : C 1-C 0 ≤ 4/m := by
  have h := integral_mono (hy.integrable_sq 0 1)
    (((hx.integrable_sq 0 1).add (hxy.integrable_sq 0 1)).const_mul 2) (fun ω => by
      dsimp only [Pi.add_apply]
      nlinarith only [sq_nonneg (2*(X 1 ω-X 0 ω)-(Y 1 ω-Y 0 ω))])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (hx.integrable_sq 0 1) (hxy.integrable_sq 0 1),
    hx.second zero_le_one,hy.second zero_le_one,hxy.second zero_le_one] at h
  rw [show (4:ℝ)/m = 4*(1/m) by ring]
  linarith

def transferConstant (g : ℝ → ℝ) (η : ℝ) := 3*(3+3*slopeEnergy g+576/η)

theorem transfer_rate [IsProbabilityMeasure μ]
    (h : BandData D η (t/m) (1/(m*t^2))) (ht : 0 < t) (ht' : t ≤ 1) (hm : 0 < m)
    (hf : SobolevSignal f g) (hu : SobolevSignal u v)
    (hx : GaussianClock μ X A) (hy : GaussianClock μ Y C)
    (hxy : GaussianClock μ (fun t ω => X t ω-Y t ω) H)
    (ha : A 1-A 0 ≤ 1/m) (hh : H 1-H 0 ≤ t^3/m)
    (he : slopeEnergy (fun x => g x-v x) ≤ t^6) :
    (∫ ω, (rootValue D f X m ω - rootValue D u Y m ω)^2 ∂μ) ≤ transferConstant g η * t^2 := by
  have hη := h.pos
  have hv := slope_bound hf hu (he.trans (pow_le_one₀ ht.le ht'))
  have hc := clock_bound hx hy hxy ha (hh.trans
    (div_le_div_of_nonneg_right (pow_le_one₀ ht.le ht') hm.le))
  refine (sobolev_transfer h hf hu m hx hy hxy).2.trans ?_
  unfold treeEnergy
  have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ m^2*(1/(m*t^2))^2)
  have h2 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 96/(η*(t/m)))
  have h3 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ m^2*(t/m)^2)
  have h4 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 96/(η*(1/(m*t^2))))
  have h5 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 96/(η*(1/(m*t^2))))
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2)
    (add_le_add (add_le_add le_rfl h3) (add_le_add h4 h5))) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold transferConstant slopeEnergy
  field_simp
  ring

end OracleCount.HaarRisk
