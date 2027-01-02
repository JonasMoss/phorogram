module
public import Penalised.FastSlopeSumScanPoolRate
public import Penalised.FastSlopeSumScanWitnessLevel
import Mathlib.Tactic

/-! Uniform exponential envelope on the retained sample law for
one-unit fits. See oracle/notes/response-profile.md, Two tests on
interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolCoarse
open Real Set Filter Topology MeasureTheory ScanPooled ScanBlocks
open EventApply EventMeas EventCoeff SlopeSumScanPoolSharp

variable {n : ℕ} {fit : (Fin n → ℝ) → Bins} {μ : Measure (Fin n → ℝ)}
  {y h τ L z γ D ρ R η x q U α a v ζ : ℝ}
  {V Z : ℕ → ℝ} {ι : Type} {o : ι → ℝ}
  {f : ℝ → ℝ} {S : Bins} {I : Set (Fin n → ℝ)}

def constant (R D ζ A : ℝ) := 2*(kappa R+6*cStar)*(exp (ζ/2)/A)*(1+D)+D

theorem constant_pos (hR : 0 ≤ R) (hD : 0 ≤ D) (hA : 0 < a) (ζ : ℝ) :
    0 < constant R D ζ a := by
  have hs := star_pos
  have hk := RawBracket.kappa_nonneg hR
  unfold constant
  positivity

theorem shift_half (hL : Tendsto V atTop atTop) :
    ∀ᶠ i in atTop, 1/2 ≤ EventApply.shift (V i) :=
  (EventTile.shift_one hL).eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))


theorem coarse [IsProbabilityMeasure μ] {i : ℕ}
    (hA : 0 < MarkedRisk.amplitude γ f S)
    (hL : 1 ≤ V i) (hs : 1/2 ≤ EventApply.shift (V i))
    (hD : 0 ≤ D) (hη : η ∈ Icc 0 1) (hρ : ρ ∈ Icc (10*η) R)
    (ha : 0 ≤ α) (hv : 0 < v) (hU : v ≤ U) (hq : 0 ≤ q)
    (hz : LocateProbe.offset Z V i + q/v^α ≤ z)
    (hb : Bounds (μ.restrict I) fit y h τ (V i) z ζ (kappa ρ-6*cStar*η)
      (kappa ρ+6*cStar*η) D o) :
    let B := constant R D ζ (MarkedRisk.amplitude γ f S)
    (μ.restrict I).real (marks fit (h/(V i)^6) y h (interior (V i) o)) ≤
      B*exp (-(1/(2*U^α))*q)*PressurePair.width γ f S Z V i / V i + B/(V i)^6 := by
  intro B
  have hp := zero_lt_one.trans_le hL
  have hc := (RawBracket.coefficients (r := fun _ => ρ) (y := 0)
    hρ.2 hη hρ.1).2
  change kappa ρ+6*cStar*η ∈ Icc 0 (kappa R+6*cStar) at hc
  have hmax := hc.1.trans hc.2
  have hrare : rare (z-ζ) ≤ (exp (ζ/2)/MarkedRisk.amplitude γ f S)*
      exp (-(1/(2*U^α))*q)*PressurePair.width γ f S Z V i / V i := by
    refine le_trans ?_ (SlopeSumScanWitnessLevel.tail hA hp ha hv hU hq Z ζ)
    unfold rare
    exact exp_le_exp.mpr (by linarith only [hz])
  have hcoef := mul_le_mul hc.2 hrare (show 0 ≤ rare (z-ζ) from (exp_pos _).le) hmax
  have hnon := mul_nonneg hc.1 (show 0 ≤ rare (z-ζ) from (exp_pos _).le)
  have hratio := (div_le_div_of_nonneg_left hnon (by norm_num : (0:ℝ)<1/2) hs).trans
    (div_le_div_of_nonneg_right hcoef (by norm_num))
  have htail : D/(V i)^6 ≤ D :=
    div_le_self hD (one_le_pow₀ hL)
  have hcut : (μ.restrict I).real
      (cuts fit (h/(V i)^6) y h (Ioo 0 τ)) + D/(V i)^6 ≤ 1+D :=
    add_le_add ((measureReal_mono (subset_univ _)).trans (by
      rw [measureReal_restrict_apply_univ]
      exact measureReal_le_one)) htail
  have hcost : D ≤ B := by
    unfold B constant
    exact le_add_of_nonneg_left (by positivity)
  have hwidth : 0 ≤ PressurePair.width γ f S Z V i := by
    unfold PressurePair.width MarkedResponse.scale
    positivity
  apply hb.1.trans
  apply add_le_add _ (div_le_div_of_nonneg_right hcost (by positivity))
  refine (mul_le_mul hratio hcut (add_nonneg measureReal_nonneg (by positivity))
    (div_nonneg (hnon.trans hcoef) (by norm_num))).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 2*(kappa R+6*cStar)*
      (exp (ζ/2)/MarkedRisk.amplitude γ f S)*(1+D) ≤ B from le_add_of_nonneg_right hD)
      (exp_pos (-(1/(2*U^α))*q)).le) hwidth) hp.le)
  exact le_of_eq (by ring)

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanPoolCoarse
