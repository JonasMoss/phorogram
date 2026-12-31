module
public import GridCounts.ConeBrownian
import Mathlib.Tactic

/-! # A common modulus on the central Brownian window

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. After fixing
the desired height tolerance, choose a deterministic mesh bound that
retains at least half of the central event's probability. Neither choice
depends on the lengths of the exterior guards.
-/

open Set Filter MeasureTheory ProbabilityTheory OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def coreGood (δ ε : ℝ) : Set C(unitInterval, ℝ) :=
  {x | x ∈ centerTube ∧ ∀ z ∈ Icc (-256:ℝ) 257, ∀ w ∈ Icc (-256:ℝ) 257,
    |z-w| ≤ δ → |centerPath x z - centerPath x w| ≤ ε}

theorem coreGood_closed (δ ε : ℝ) : IsClosed (coreGood δ ε) := by
  simp only [coreGood, ofPred_and, ofPred_forall]
  refine centerTube_closed.inter (isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)
  exact isClosed_le (by unfold centerPath; fun_prop) continuous_const

theorem coreGood_meas (δ ε : ℝ) : MeasurableSet (coreGood δ ε) :=
  (coreGood_closed δ ε).measurableSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- For any prescribed tolerance, the events at scales 1/(n+1)
increase to the entire central tube by uniform continuity. -/
theorem coreGood_mass (h : IsBrownianReal W P) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ P.real (windowMk h 0 513 ⁻¹' centerTube)/2 ≤
      P.real (windowMk h 0 513 ⁻¹' coreGood δ ε) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let B (n : ℕ) := windowMk h 0 513 ⁻¹' coreGood (1/(n+1:ℝ)) ε
  have hm : Monotone B := by
    intro i j hij ω hω
    refine ⟨hω.1, fun z hz w hw hzw => hω.2 z hz w hw (hzw.trans ?_)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hs : windowMk h 0 513 ⁻¹' centerTube ⊆ ⋃ n, B n := by
    intro ω hω
    have hc : Continuous (centerPath (windowMk h 0 513 ω)) := by
      have hc' : Continuous clamped := continuous_projIcc
      unfold centerPath
      fun_prop
    obtain ⟨η,hη,hc'⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (-256:ℝ)) (b := 257)).uniformContinuousOn_of_continuous
        hc.continuousOn) ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hη
    refine mem_iUnion.mpr ⟨n,hω,?_⟩
    intro z hz w hw hzw
    rw [← Real.dist_eq]
    exact (hc' z hz w hw (by rw [Real.dist_eq]; exact hzw.trans_lt hn)).le
  have hp : 0 < P.real (windowMk h 0 513 ⁻¹' centerTube) :=
    ENNReal.toReal_pos (centerTube_positive h).ne' (measure_ne_top _ _)
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) hm)
  obtain ⟨n,hn⟩ := (hlim.eventually
    (lt_mem_nhds ((half_lt_self hp).trans_le (measureReal_mono hs)))).exists
  exact ⟨1/(n+1:ℝ), by positivity, hn.le⟩

/-- Only differences enter the modulus, so the two choices of origin
give exactly the same bound throughout the central window. -/
theorem coreGood_ae (h : IsBrownianReal W P) (A δ ε : ℝ) :
    ∀ᵐ ω ∂P, windowMk h (-256-A) 513 ω ∈ coreGood δ ε →
      ∀ z ∈ Icc (-256:ℝ) 257, ∀ w ∈ Icc (-256:ℝ) 257, |z-w| ≤ δ →
        |relativePath W A ω z - relativePath W A ω w| ≤ ε := by
  filter_upwards [windowMk_ae h (-256-A) 513] with ω hw hω z hz w hw' hzw
  have htime (v : ℝ) (hv : v ∈ Icc (-256:ℝ) 257) :
      -256-A + 513*(clamped ((v+256)/513)).val = v-A := by
    have hv' : (v+256)/513 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hv.1,hv.2]
    rw [clamped, projIcc_of_mem _ hv']
    dsimp
    ring
  simpa only [centerPath, relativePath, hw, htime z hz, htime w hw',
    sub_sub_sub_cancel_right] using hω.2 z hz w hw' hzw

end OracleCount.GridCone
