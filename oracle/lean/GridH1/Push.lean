module

public import H1Counts.Local
public import H1Counts.Public
public import GridCounts.Tree

/-! # Passage between the density 1/2 + x and a density bounded below

The map cdf⁻¹ ∘ prim f sends a sample from f to a sample from 1/2 + x, and both have the same
probability times. So every almost sure bound in probability time, proved in `Count` and
`GridCounts` for the linear density, holds for f. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lam : ℝ} {n : ℕ}

/-- A density that is at least lam > 0 on the line. On [0,1] this is inf f > 0. -/
structure PosDens (f g : ℝ → ℝ) (lam : ℝ) : Prop extends Dens f g where
  pos : 0 < lam
  low : ∀ x, lam ≤ f x

namespace PosDens

theorem fpos (h : PosDens f g lam) (x : ℝ) : 0 < f x := h.pos.trans_le (h.low x)

/-- A bin has at least lam times its length as mass. -/
theorem mass_ge (h : PosDens f g lam) {x y : ℝ} (hxy : x ≤ y) :
    lam * (y - x) ≤ prim f y - prim f x := by
  rw [prim_sub h.cont]
  have := intervalIntegral.integral_mono_on (μ := volume) hxy (intervalIntegrable_const (c := lam))
    (h.cont.intervalIntegrable _ _) (fun z _ => h.low z)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

theorem lam_le_one (h : PosDens f g lam) : lam ≤ 1 := by
  have := h.mass_ge zero_le_one
  rw [h.prim_one, prim_zero] at this; linarith

theorem strict (h : PosDens f g lam) : StrictMono (prim f) := fun x y hxy => by
  have := h.mass_ge hxy.le
  have := mul_pos h.pos (sub_pos.mpr hxy)
  linarith

theorem surj (h : PosDens f g lam) : Function.Surjective (prim f) := by
  refine (prim_cont h.cont).surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop h.pos)
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := h.mass_ge hx
    rw [prim_zero] at this; simpa using this
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot h.pos)
    filter_upwards [eventually_le_atBot 0] with x hx
    have := h.mass_ge hx
    rw [prim_zero] at this; simp only [id]; linarith

/-- The inverse of the distribution function. -/
def quant (h : PosDens f g lam) : ℝ ≃o ℝ :=
  (StrictMono.orderIsoOfSurjective (prim f) h.strict h.surj).symm

theorem quant_prim (h : PosDens f g lam) (x : ℝ) : h.quant (prim f x) = x :=
  (StrictMono.orderIsoOfSurjective (prim f) h.strict h.surj).symm_apply_apply x

theorem prim_quant (h : PosDens f g lam) (t : ℝ) : prim f (h.quant t) = t :=
  (StrictMono.orderIsoOfSurjective (prim f) h.strict h.surj).apply_symm_apply t

end PosDens

/-- The inverse of cdf on [0,1]. -/
def cdfInv (t : ℝ) : ℝ := √(1/4 + 2*t) - 1/2

theorem cdfInv_cdf {x : ℝ} (hx : 0 ≤ x) : cdfInv (cdf x) = x := by
  rw [cdfInv, show 1/4 + 2*cdf x = (x+1/2)^2 by unfold cdf; ring, sqrt_sq (by linarith)]; ring

theorem cdf_cdfInv {t : ℝ} (ht : 0 ≤ t) : cdf (cdfInv t) = t := by
  have := sq_sqrt (show 0 ≤ 1/4 + 2*t by linarith)
  unfold cdf cdfInv; nlinarith

theorem cdfInv_meas : Measurable cdfInv := by unfold cdfInv; fun_prop

theorem linear_pos : ∀ᵐ x ∂linearLaw, 0 ≤ x := by
  have h : ∀ᵐ x ∂linearLaw, x ∈ Ioc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  exact h.mono fun x hx => hx.1.le

private theorem linearLaw_map_cdf' : linearLaw.map cdf = uniformTime := linearLaw_map_cdf

theorem cdfInv_law : uniformTime.map cdfInv = linearLaw := by
  rw [← linearLaw_map_cdf', Measure.map_map cdfInv_meas continuous_cdf.measurable]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [linear_pos] with x hx using cdfInv_cdf hx

/-- A sample from f, moved to a sample from the linear density. -/
def toLin (f : ℝ → ℝ) (X : Fin n → ℝ) : Fin n → ℝ := fun i => cdfInv (prim f (X i))

/-- The way back. -/
def PosDens.ofLin (h : PosDens f g lam) (Y : Fin n → ℝ) : Fin n → ℝ := fun i => h.quant (cdf (Y i))

theorem toLin_times {X : Fin n → ℝ} (hX : Reg f X) : sampleTimes n (toLin f X) = times f X := by
  change draw n _ = draw n _
  congr 1
  funext i
  exact cdf_cdfInv (hX.tmem i).1.le

theorem PosDens.ofLin_toLin (h : PosDens f g lam) {X : Fin n → ℝ} (hX : Reg f X) :
    h.ofLin (toLin f X) = X := by
  funext i
  change h.quant (cdf (cdfInv (prim f (X i)))) = X i
  rw [cdf_cdfInv (hX.tmem i).1.le, h.quant_prim]

theorem toLin_preserving (h : Dens f g) (n : ℕ) :
    MeasurePreserving (toLin f) (iidLaw (densLaw f) n) (iidLaw linearLaw n) := by
  have := h.prob
  have hm : Measurable fun x => cdfInv (prim f x) := cdfInv_meas.comp (prim_cont h.cont).measurable
  have h1 : MeasurePreserving (fun x => cdfInv (prim f x)) (densLaw f) linearLaw := by
    refine ⟨hm, ?_⟩
    change (densLaw f).map (cdfInv ∘ prim f) = _
    rw [← Measure.map_map cdfInv_meas (prim_cont h.cont).measurable, h.map, cdfInv_law]
  exact measurePreserving_pi _ _ fun _ : Fin n => h1

theorem PosDens.ofLin_preserving (h : PosDens f g lam) (n : ℕ) :
    MeasurePreserving h.ofLin (iidLaw linearLaw n) (iidLaw (densLaw f) n) := by
  have := h.prob
  have hq : Measurable h.quant := h.quant.continuous.measurable
  have h1 : MeasurePreserving (fun x => h.quant (cdf x)) linearLaw (densLaw f) := by
    refine ⟨hq.comp continuous_cdf.measurable, ?_⟩
    change linearLaw.map (h.quant ∘ cdf) = _
    rw [← Measure.map_map hq continuous_cdf.measurable, linearLaw_map_cdf', ← h.map,
      Measure.map_map hq (prim_cont h.cont).measurable]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    exact Eventually.of_forall fun x => h.quant_prim x
  exact measurePreserving_pi _ _ fun _ : Fin n => h1

end OracleCount.GridH1
