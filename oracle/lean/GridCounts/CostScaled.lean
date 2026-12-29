module
public import GridCounts.CostTight
import Mathlib.Tactic

/-! # Scaled cost errors vanish in probability

For oracle/notes/ratio-one-general.md, §5, Steps 3a and 3b.
The probability tolerance and the scaled cost tolerance are independent.
The event covers every admissible cutoff, price and tie in one window.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

def ScaledCost (f : ℝ → ℝ) (b G : ℕ → ℝ) (ζ R β₀ s : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ {a x l r : ℝ},
    x ∈ Icc ζ (1-ζ) → ζ ≤ l → l < r → r ≤ 1-ζ →
    x-R/cubeTime n ≤ l → r ≤ x+R/cubeTime n →
    ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
      StrongWindow f n l r C (ε/2) (ε/2) J ∧
      (∀ χ, LocalCutoff ζ x χ → WindowAgreement f n l r (ε/2) J (cutSlope χ (b n) x)) ∧
      ∃ E, MeasurableSet E ∧ (stepData f n J).real E ≤ ε ∧
        ∀ z : (Fin n → ℝ) × WindowPath l r, z ∉ E → ∀ χ, LocalCutoff ζ x χ →
          let T := cubeTime n
          let M := leftCDF z.1
          let N := stepGaussian f T z.2
          let g := kernelPilot (b n) z.1
          let q := stepLine f x (cutSlope χ (b n) x z.1)
          ∀ {β : ℝ} {y : ℕ → ℝ} {k : ℕ}, |β| ≤ β₀ → y 0 = l → y k = r →
            (BestPath (latticeSites a (1/G n)) (histogramFee M g (samplePrice n T (G n) β)) y k ∨
             BestPath (latticeSites a (1/G n)) (histogramFee N q (samplePrice n T (G n) β)) y k) →
            (G n/T)^s * |stepGap n T l r M N g q y k| ≤ η

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b G : ℕ → ℝ}
  {ζ R β₀ s : ℝ}

theorem stepRate_mono {β L u ω : ℝ} (hL : 1 ≤ L) (hu : 0 ≤ u) (hb : |β| ≤ β₀) :
    stepRate L β u ω ≤ stepRate L β₀ u ω := by
  by_cases h : β₀ = 0
  · rw [abs_nonpos_iff.mp (hb.trans_eq h),h]
  simpa only [stepRate,ite_eq_right h,one_ne_zero,ite_false] using
    (stepRate_le (β := β) (ω := ω) hL hu)

theorem ReflectedCost.scaled (h : ReflectedCost f b G ζ R β₀) (hg : SampleRegime cubeTime G)
    (hlim : ∀ A ≥ (0:ℝ), Tendsto (fun n => (G n/cubeTime n)^s *
      stepRate (G n/cubeTime n) β₀ (log (n:ℝ)/cubeTime n) (stepOmega A n)) atTop (𝓝 0)) :
    ScaledCost f b G ζ R β₀ s := by
  obtain ⟨C,hC,D,_,A,hA,H,hH,B,hB,hw⟩ := h
  refine ⟨C,hC,fun ε he η hη => ?_⟩
  let U := √(B/(ε/2)+1)
  have hu : 0 < U := by unfold U; positivity
  have hb : B ≤ U^2*(ε/2) := by
    rw [show U^2 = B/(ε/2)+1 by exact sq_sqrt (by positivity),add_mul,
      div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  have hv := (hlim A hA).const_mul (H*U)
  rw [mul_zero] at hv
  filter_upwards [hg.root,hg.fine.eventually_ge_atTop 1,hw (ε/2) (half_pos he),
    hv.eventually (gt_mem_nhds hη)] with n ht hL hn hl
  intro a x l r hx h₁ h₂ h₃ h₄ h₅
  obtain ⟨J,hJ,hj,hag,E,hE,hm,hg'⟩ := (hn (a := a) hx h₁ h₂ h₃ h₄ h₅).tight ht hL hA hH.le hu hb
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hm
  refine ⟨J,hJ,hj,hag,E,hE,hm,?_⟩
  intro z hz χ hχ T M N g q β y k hβ hy hy' hp
  have hgap := (hg' z hz χ hχ hβ hy hy' hp).2
  have hb' := hgap.trans (mul_le_mul_of_nonneg_left
    (stepRate_mono hL (div_nonneg (log_natCast_nonneg n) ht.le) hβ) (by positivity))
  refine (mul_le_mul_of_nonneg_left hb'
    (rpow_nonneg (zero_le_one.trans hL) s)).trans ?_
  rw [mul_left_comm]
  exact le_of_lt hl

end OracleCount.GridCone
