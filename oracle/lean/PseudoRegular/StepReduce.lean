module

public import PseudoRegular.PriceStep
import Mathlib.Tactic

/-! # From normalized comparisons of the thinning costs to price steps -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure SharpRisk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {r : Bool}

/-- A uniform shift comparison on common blocks, with the two costs
normalized separately by their respective length scales. -/
def NormalizedStep (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (r : Bool) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 0 < N ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    PathSure P fun K ω => ∀ B : Bins, PartOn 0 (K*τ) B →
      pathPay (!r) ((τ/(q*N))^3) (fun t => W t.toNNReal ω) B ≤ 5*(K*τ) →
      ((!r) = false → MergeStable ((τ/(q*N))^3) (fun t => W t.toNNReal ω) B) →
      thinCost r ((τ/N)^3) (pathContact (fun t => W t.toNNReal ω) B (K*τ)) /
          (τ/N)^(5/2:ℝ) ≤
        (thinGamma r / thinGamma (!r)) *
          (thinCost (!r) ((τ/(q*N))^3) (pathContact (fun t => W t.toNNReal ω) B (K*τ)) /
            (τ/(q*N))^(5/2:ℝ)) + ε * (K*τ)

private theorem step_denormalize {σ q X Y ε L a : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hc : X / σ^(5/2:ℝ) ≤ a * (Y / (σ/q)^(5/2:ℝ)) + ε * L) :
    X ≤ a * q^(5/2:ℝ) * Y + (ε * σ^(5/2:ℝ)) * L := by
  rw [Real.div_rpow hσ.le hq.le] at hc
  have hs : 0 < σ^(5/2:ℝ) := by positivity
  refine ((div_le_iff₀ hs).mp hc).trans_eq ?_
  rw [div_div_eq_mul_div,add_mul,mul_assoc a,div_mul_cancel₀ _ hs.ne']
  ring

/-- Fix the block parameter first, then take τ = σN to recover the
desired costs at prices σ³ and (σ/q)³. -/
theorem NormalizedStep.priceStep (h : IsBrownianReal W P) (hn : NormalizedStep P W r) :
    PriceStep r := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  intro q hq ε hε
  obtain ⟨N,hN,hstep⟩ := hn q hq ε hε
  have hq' : 0 < (q:ℝ) := by positivity
  have hτ : Tendsto (fun σ : ℝ => σ*N) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0)).mul_const N)
    filter_upwards [self_mem_nhdsWithin] with σ hσ using mul_pos (show 0 < σ from hσ) hN
  filter_upwards [hτ.eventually hstep,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)] with σ hs hσ hσ1
  have hp : 0 < σ := hσ
  have hu : σ ≤ 1 := hσ1
  have hu' : σ/q ≤ 1 := (div_le_one hq').mpr (hu.trans (by exact_mod_cast hq))
  have hg : ∀ b : Bool, 0 < thinGamma b := by
    obtain ⟨hf,hl,_⟩ := thinGamma_strict
    rintro (_|_)
    · exact hf
    exact (half_pos hf).trans hl
  have ha := mul_nonneg (div_nonneg (hg r).le (hg (!r)).le)
    (Real.rpow_nonneg hq'.le (5/2))
  refine pathPrice_compare (r := r) (r' := !r) (s := σ^3) (s' := (σ/q)^3)
    (ε := ε * σ^(5/2:ℝ)) h (by positivity) (pow_le_one₀ hp.le hu)
      (by positivity) (pow_le_one₀ (by positivity) hu') ha (mul_pos hp hN) ?_
  have h1 : σ*N / (q*N) = σ/q := by field_simp
  simp only [mul_div_cancel_right₀ σ hN.ne',h1] at hs
  refine hs.mono (Eventually.of_forall fun K => Eventually.of_forall fun ω hw B hb hv hm => ?_)
  exact step_denormalize hp hq' (hw B hb hv hm)

end OracleCount.PseudoRegular
