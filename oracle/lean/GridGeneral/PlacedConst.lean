module

public import GridGeneral.PlacedCost
public import GridGeneral.GridConstant

/-! # The grid constant with a mesh that depends on the point

The mesh at x is δ(x)/n^(1/3), with δ bounded and 1/δ integrable. The cost per unit length on m
cells, integrated over [0,1], converges to the integral of the grid constant as m grows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g δ : ℝ → ℝ} {m : ℕ} {C : ℝ}

/-- The mesh can be moved into the slope. -/
theorem modelRisk_mesh (a b : ℝ) {d : ℝ} (hd : 0 ≤ d) (m : ℕ) :
    modelRisk a b d m = modelRisk (a * d^(3/2:ℝ)) b 1 m := by
  have h : (d^(3/2:ℝ))^2 = d^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd, ← Real.rpow_natCast]; norm_num
  unfold modelRisk modelCost
  simp only [mul_pow, h, mul_one]
  refine integral_congr_ae (ae_of_all _ fun γ => ?_)
  dsimp only
  congr 1
  funext i j; ring

/-- A mesh function: positive, bounded, with integrable inverse. -/
structure MeshFn (δ : ℝ → ℝ) (C : ℝ) : Prop where
  meas : AEMeasurable δ unitVol
  bound : ∀ᵐ x ∂unitVol, 0 < δ x ∧ δ x ≤ C
  inv : Integrable (fun x => 1 / δ x) unitVol

theorem unit_mem : ∀ᵐ x ∂unitVol, x ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h

theorem dens_aemeas (hD : Dens f g) : AEMeasurable (fun x => (|g x|, f x)) unitVol := by
  have h1 : AEMeasurable g unitVol := (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  exact (continuous_abs.measurable.comp_aemeasurable h1).prodMk hD.cont.measurable.aemeasurable

theorem MeshFn.risk_aemeas (h : MeshFn δ C) (hD : Dens f g) (m : ℕ) :
    AEMeasurable (fun x => modelRisk |g x| (f x) (δ x) m) unitVol := by
  have h1 := dens_aemeas hD
  have h2 : AEMeasurable (fun x => (|g x| * δ x ^ (3/2:ℝ), f x)) unitVol :=
    (h1.fst.mul (h.meas.pow_const _)).prodMk h1.snd
  refine ((modelRisk_continuous 1 m).measurable.comp_aemeasurable h2).congr ?_
  filter_upwards [h.bound] with x hx
  exact (modelRisk_mesh _ _ hx.1.le m).symm

/-- The cost of one cell per bin, an integrable bound. -/
def oneBd (f g δ : ℝ → ℝ) (C x : ℝ) : ℝ := g x ^ 2 * C^2 / 12 + f x / δ x

theorem dens_sq_int (hD : Dens f g) : Integrable (fun x => g x ^ 2) unitVol :=
  ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)

theorem MeshFn.oneBd_integrable (h : MeshFn δ C) (hD : Dens f g) :
    Integrable (oneBd f g δ C) unitVol := by
  refine ((dens_sq_int hD).mul_const _ |>.div_const _).add ?_
  refine (h.inv.const_mul (supBd g)).mono' (hD.cont.measurable.aemeasurable.div
    h.meas).aestronglyMeasurable ?_
  filter_upwards [h.bound, unit_mem] with x h1 h2
  rw [Real.norm_of_nonneg (div_nonneg (hD.nonneg x) h1.1.le), mul_one_div]
  exact div_le_div_of_nonneg_right (dens_sup hD h2) h1.1.le

theorem MeshFn.unit_le (h : MeshFn δ C) (hD : Dens f g) (hm : 0 < m) : ∀ᵐ x ∂unitVol,
    ‖modelRisk |g x| (f x) (δ x) m / (m * δ x)‖ ≤ oneBd f g δ C x := by
  filter_upwards [h.bound] with x hx
  rw [Real.norm_of_nonneg (unit_cost_nonneg _ (hD.nonneg x) hx.1.le m)]
  refine (unit_cost_le _ (hD.nonneg x) hx.1 hm).trans ?_
  rw [sq_abs, oneBd]
  have := pow_le_pow_left₀ hx.1.le hx.2 2
  gcongr

theorem MeshFn.unit_aesm (h : MeshFn δ C) (hD : Dens f g) (m : ℕ) : AEStronglyMeasurable
    (fun x => modelRisk |g x| (f x) (δ x) m / (m * δ x)) unitVol :=
  ((h.risk_aemeas hD m).div (h.meas.const_mul _)).aestronglyMeasurable

theorem MeshFn.unit_integrable (h : MeshFn δ C) (hD : Dens f g) (hm : 0 < m) :
    Integrable (fun x => modelRisk |g x| (f x) (δ x) m / (m * δ x)) unitVol :=
  (h.oneBd_integrable hD).mono' (h.unit_aesm hD m) (h.unit_le hD hm)

theorem MeshFn.grid_lim (h : MeshFn δ C) (hD : Dens f g) : ∀ᵐ x ∂unitVol,
    Tendsto (fun m : ℕ => modelRisk |g x| (f x) (δ x) m / (m * δ x)) atTop
      (𝓝 (gridC |g x| (f x) (δ x))) :=
  h.bound.mono fun x hx => gridC_tendsto _ (hD.nonneg x) hx.1

theorem MeshFn.grid_integrable (h : MeshFn δ C) (hD : Dens f g) :
    Integrable (fun x => gridC |g x| (f x) (δ x)) unitVol := by
  refine (h.oneBd_integrable hD).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (h.unit_aesm hD) (h.grid_lim hD)) ?_
  filter_upwards [h.bound, h.unit_le hD one_pos] with x hx h1
  rw [Real.norm_of_nonneg (gridC_nonneg _ (hD.nonneg x) hx.1.le)]
  exact (gridC_le _ (hD.nonneg x) hx.1.le one_pos).trans ((le_abs_self _).trans h1)

/-- The cost per unit length on m cells converges in the mean. -/
theorem MeshFn.grid_tendsto (h : MeshFn δ C) (hD : Dens f g) :
    Tendsto (fun m : ℕ => ∫ x, modelRisk |g x| (f x) (δ x) m / (m * δ x) ∂unitVol) atTop
      (𝓝 (∫ x, gridC |g x| (f x) (δ x) ∂unitVol)) := by
  refine tendsto_integral_filter_of_dominated_convergence (oneBd f g δ C)
    (Eventually.of_forall (h.unit_aesm hD)) ?_ (h.oneBd_integrable hD) (h.grid_lim hD)
  filter_upwards [eventually_gt_atTop 0] with m hm using h.unit_le hD hm

theorem MeshFn.grid_le (h : MeshFn δ C) (hD : Dens f g) (hm : 0 < m) :
    ∫ x, gridC |g x| (f x) (δ x) ∂unitVol ≤
      ∫ x, modelRisk |g x| (f x) (δ x) m / (m * δ x) ∂unitVol :=
  integral_mono_ae (h.grid_integrable hD) (h.unit_integrable hD hm)
    (h.bound.mono fun x hx => gridC_le _ (hD.nonneg x) hx.1.le hm)

end OracleCount.GridGeneral
