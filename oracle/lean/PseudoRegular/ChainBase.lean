module

public import PseudoRegular.BridgePaths
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
variable {k : ℕ}

/-- Any law of continuous paths admits a common initial tolerance.
Use the central configuration and a fixed ball of path mass at least 1/2. -/
theorem chainRobust_base (μ : Measure (ChainPaths k)) [IsProbabilityMeasure μ] :
    ∃ R : ℝ, 0 < R ∧ ∀ (a b : ChainRow k → ℝ), (∀ i, |a i| ≤ 1) →
      (∀ i, |b i| ≤ 1) → ∀ δ L : ℝ, δ ≤ 1 →
      1/2 ≤ μ.real (bridgePaths a b ⁻¹' chainRobust k δ L R) := by
  let E := fun n : ℕ => Metric.ball (0 : ChainPaths k) (n:ℝ)
  have hm : Monotone E := fun i j hij => Metric.ball_subset_ball (by exact_mod_cast hij)
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [show (⋃ n, E n) = Set.univ from Metric.iUnion_ball_nat _,measure_univ] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  rw [ENNReal.toReal_one] at hr
  obtain ⟨n,hn⟩ := (hr.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)).exists
  refine ⟨2*n + 2, by positivity,fun a b ha hb δ L hδ => ?_⟩
  refine le_trans hn.le (measureReal_mono ?_)
  intro x hx v hv
  let u : I := ⟨1/2,by norm_num,by norm_num⟩
  refine ⟨fun _ => u,⟨fun _ => ?_,fun _ => ?_⟩,fun i => ?_⟩
  · norm_num [u]
  · norm_num [u]
  have hx' : ‖x‖ < n := by simpa [E] using hx
  have hi (t : I) : |x i t| ≤ n :=
    ((x i).norm_coe_le_norm t).trans ((norm_le_pi_norm x i).trans hx'.le)
  have he : |v i u| ≤ 1 := ((hv i).1 u).trans hδ
  rw [bridgePaths_apply]
  change |x i u - (1/2:ℝ)*x i 1 + (1-1/2)*a i + 1/2*b i - v i u| ≤ _
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hi u),abs_le.mp (hi 1),abs_le.mp he,
    abs_le.mp (ha i),abs_le.mp (hb i)]

end OracleCount.PseudoRegular
