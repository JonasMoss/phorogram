module
public import GridCounts.GMomentBridgeMass
public import GridCounts.GMomentTail
import Mathlib.Tactic

/-! # A coupling for Gaussian count moments

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3).
The comparison here permits an affine correction to the Gaussian
cumulative path. Its failure probability of order n⁻² permits the
trivial count bound on the exceptional set.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

theorem moment_bridge {f : ℝ → ℝ} {D R : ℝ} (hf : H1Density f)
    (hD : BoundedSlope 0 1 D f) (_hR : 0 ≤ R) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n in atTop, ∀ {l r : ℝ},
      0 ≤ l → l ≤ r → r ≤ 1 → cubeTime n*(r-l) ≤ 2*R →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (Z : Ω → WindowPath l r) (E : Set Ω),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧ Measurable Z ∧
        WindowGaussian f l r (cubeTime n) (μ.map Z) ∧ MeasurableSet E ∧
        μ.real E ≤ K/(n:ℝ)^2 ∧ ∀ᵐ ω ∂μ, ω ∉ E → ∃ c : ℝ,
          MassClose 0 (cubeTime n*(r-l)) (C*(log (n:ℝ)/cubeTime n))
            (stepMass (cubeTime n) l (leftCDF (X ω)))
            (stepMass (cubeTime n) l (fun u => stepGaussian f (cubeTime n) (Z ω) u + c*u)) := by
  obtain ⟨C,hC,K,hK,h⟩ := moment_tail hf
  have hd := hD.nonneg
  refine ⟨C+8*D*R^2,by positivity,K,hK,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro l r hl _ hr hw
  have ht : 1 ≤ cubeTime n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  obtain ⟨Ω,mΩ,μ,hμ,X,W,E,hX,hW,hm,hp,hgood⟩ := h n hn
  obtain ⟨Z,hZ,hz⟩ := path_continuous (l := l) (r := r) (T := cubeTime n) hf hW
  refine ⟨Ω,mΩ,μ,hμ,X,Z,E,hX,hZ,?_,hm,hp,?_⟩
  · intro ι _ v
    have hmeas : Measurable (fun g : WindowPath l r => fun i => g (v i)) :=
      Continuous.measurable (by fun_prop)
    have heq : (μ.map Z).map (fun g i => g (v i)) = μ.map (fun ω i => √(cubeTime n) *
        (W (probClock f (v i).val).toNNReal ω - W (probClock f l).toNNReal ω)) := by
      rw [Measure.map_map hmeas hZ]
      apply Measure.map_congr
      filter_upwards [hz] with ω hω
      exact funext fun i => hω (v i)
    rw [heq]
    exact path_gaussian hW (path_clock_zero hf hl) (fun i => hf.dens.mono (v i).property.1)
      (zero_lt_one.trans_le ht)
  · filter_upwards [hz] with ω hω
    intro he
    exact moment_bridge_mass hf hD hl hr ht (cubeTime_cube n) hw (X ω) (fun t => W t ω)
      (Z ω) hω (hgood ω he).1 (hgood ω he).2

end OracleCount.GridCone
