module
public import Penalised.ProfileBounds
public import Penalised.ProfileMeas
public import Penalised.Rate
import Mathlib.Tactic

/-! The deterministic target of the expected least-squares transfer.
On the zero set division by zero returns zero and the entire term is
multiplied by f. No lower bound on the density is needed. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

def localSlope (f : ℝ → ℝ) (c x : ℝ) := c^(3/2:ℝ) * deriv f x / Real.sqrt (f x)

def profile (f : ℝ → ℝ) (c p q : ℝ) :=
  ∫ x in Ioc (0:ℝ) 1, f x * Local.H (localSlope f c x) p q

def profileLoss (f : ℝ → ℝ) (c p : ℝ) :=
  ∫ x in Ioc (0:ℝ) 1, f x * Local.lossConstant (localSlope f c x) p

def miseConstant (f : ℝ → ℝ) (c p : ℝ) := profileLoss f c p / c

variable {f : ℝ → ℝ} {p c q : ℝ}

theorem density_int (hf : H1Density f) : IntegrableOn f (Ioc 0 1) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hf.dens.cont.intervalIntegrable 0 1 (μ := volume))
  exact h.congr_fun (fun _ hx => ext_eq (Ioc_subset_Icc_self hx)) measurableSet_Ioc

theorem slope_ae (hf : H1Density f) (c : ℝ) :
    AEMeasurable (localSlope f c) (volume.restrict (Ioc 0 1)) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    hf.ac.intervalIntegrable_deriv
  exact (aemeasurable_const.mul hi.aemeasurable).div (density_int hf).aemeasurable.sqrt

theorem slope_weight (c : ℝ) {x : ℝ} (h : 0 ≤ f x) :
    f x * (localSlope f c x)^2 ≤ (c^(3/2:ℝ))^2 * (deriv f x)^2 := by
  rcases h.eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  rw [localSlope,div_pow,Real.sq_sqrt h.le,mul_pow,mul_div_cancel₀ _ h.ne']

theorem weighted_int (hf : H1Density f) (c : ℝ) {F : ℝ → ℝ} (hm : Measurable F)
    {K : ℝ} (hb : ∀ a, ‖F a‖ ≤ 4*(a^2/6+K)) :
    IntegrableOn (fun x => f x * F (localSlope f c x)) (Ioc 0 1) := by
  have h₁ := density_int hf
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf.sq
  have h₃ : Integrable (fun x => 4*((c^(3/2:ℝ))^2 * (deriv f x)^2/6+K*f x))
      (volume.restrict (Ioc 0 1)) :=
    (((h₂.const_mul _).div_const _).add (h₁.const_mul _)).const_mul _
  apply h₃.mono' (h₁.aemeasurable.mul (hm.comp_aemeasurable (slope_ae hf c))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h := hf.nonneg x (Ioc_subset_Icc_self hx)
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [norm_mul, Real.norm_of_nonneg h]
  apply (mul_le_mul_of_nonneg_left (hb _) h).trans
  nlinarith only [slope_weight c h]

theorem profile_int (hf : H1Density f) (c : ℝ) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    IntegrableOn (fun x => f x * Local.H (localSlope f c x) p q) (Ioc 0 1) := by
  apply weighted_int hf c (Local.H_measurable p q) (K := p+3600*Local.V)
  intro a
  rw [Real.norm_eq_abs]
  obtain ⟨hu,hv⟩ := Local.H_bounds a hp hq
  exact abs_le.mpr (by constructor <;> nlinarith [Local.V_nonneg])

theorem profileLoss_int (hf : H1Density f) (c : ℝ) (hp : 0 ≤ p) :
    IntegrableOn (fun x => f x * Local.lossConstant (localSlope f c x) p) (Ioc 0 1) := by
  apply weighted_int hf c (Local.lossConstant_measurable p hp) (K := p+3600*Local.V)
  intro a
  obtain ⟨hl,hu⟩ := Local.lossConstant_bounds a hp
  rw [Real.norm_of_nonneg hl]
  unfold Local.slopeCap at hu
  linarith

theorem profile_deriv (hf : H1Density f) (c : ℝ) (hp : 0 ≤ p) :
    HasDerivAt (profile f c p) (profileLoss f c p) 0 := by
  let F := fun q x => f x * Local.H (localSlope f c x) p q
  let D := fun q x => (F q x - F 0 x) / q
  let B := fun x => f x * Local.slopeCap (localSlope f c x) p
  have hB : IntegrableOn B (Ioc 0 1) := by
    apply weighted_int hf c (F := fun a => Local.slopeCap a p)
      (by unfold Local.slopeCap; fun_prop) (K := p+3600*Local.V)
    intro a
    rw [Real.norm_of_nonneg (Local.slopeCap_nonneg a hp)]
    unfold Local.slopeCap
    linarith
  have hq : ∀ᶠ q : ℝ in 𝓝[≠] 0, |q| ≤ 1/4 :=
    ((continuous_abs.continuousAt.tendsto.eventually_lt_const
      (show |(0:ℝ)| < 1/4 by norm_num)).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  have hi (q : ℝ) (h : |q| ≤ 1/4) : IntegrableOn (F q) (Ioc 0 1) :=
    profile_int hf c hp (by linarith)
  have hz := hi 0 (by norm_num)
  apply Local.zero_slope.mpr
  unfold profileLoss
  apply Tendsto.congr' (f₁ := fun q => ∫ x in Ioc (0:ℝ) 1, D q x)
  · filter_upwards [hq] with q h
    unfold D
    rw [integral_div,integral_sub (hi q h) hz]
    rfl
  apply tendsto_integral_filter_of_dominated_convergence B _ _ hB
  · filter_upwards with x
    exact Local.zero_slope.mp (((Local.brownian_deriv (localSlope f c x) hp).2).const_mul (f x))
  · filter_upwards [hq] with q h
    exact (((hi q h).sub hz).div_const q).aestronglyMeasurable
  · filter_upwards [hq] with q h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hn := hf.nonneg x (Ioc_subset_Icc_self hx)
    unfold D F B
    rw [← mul_sub,mul_div_assoc,norm_mul,Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (Local.H_slope_bound _ hp h) hn

end OracleCount.Penalised
