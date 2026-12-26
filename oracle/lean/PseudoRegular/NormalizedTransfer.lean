module

public import PseudoRegular.StepReduce
public import PseudoRegular.ScoreConcentration
public import PseudoRegular.ContactEstimate
public import PseudoRegular.ContactParameters
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open scoped Topology
open Real AlmostSure SharpRisk PriceLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem thinGamma_pos (r : Bool) : 0 < thinGamma r := by
  obtain ⟨hb,hu,_⟩ := thinGamma_strict
  cases r
  · exact hb
  exact (half_pos hb).trans hu

private theorem common_time {x y a b T E F L ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : 0 ≤ L) (hu : x ≤ a*T + E*L) (hl : b*T ≤ y + F*L)
    (he : E + (a/b)*F ≤ ε) :
    x ≤ a/b*y + ε*L := by
  have h1 := mul_le_mul_of_nonneg_left hl (div_pos ha hb).le
  rw [← mul_assoc,div_mul_cancel₀ _ hb.ne'] at h1
  linarith only [hu,h1,mul_le_mul_of_nonneg_right he hL]

/-- Uniform comparison on one interpolant. Both charges use the same
physical block length τ, with local horizons N and qN. Thus the starting
statistic cancels without a comparison across different time scales. -/
theorem normalized_step (h : IsBrownianReal W P) (r : Bool) : NormalizedStep P W r := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨A,hA,hS⟩ := score_uniform h
  intro q hq ε hε
  obtain ⟨N,δ,e,hN,hd,hd',he,he',h1,h2,h3⟩ := contact_parameters r hA hq hε
  have hd1 : δ ≤ 1/2 := by linarith
  have hd4 : 4*δ ≤ 1 := by linarith
  have hqN : 0 < (q:ℝ)*N := by positivity

  have hV := hS visitScore_blockScore hd hd1 he
  have hU := hS (envScore_blockScore r true hN (by positivity) hd4) hd hd1 he
  have hD := hS (envScore_blockScore (!r) false hqN (by positivity) hd4) hd hd1 he
  refine ⟨N,hN,?_⟩
  filter_upwards [hV,hU,hD,h3,self_mem_nhdsWithin] with τ hv hu hl herr hτ
  change 0 < τ at hτ
  unfold UniformScore at hv hu hl
  apply (hv.and (hu.and hl)).mono
  have hT : Tendsto (fun K : ℕ => (K:ℝ)*τ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hτ
  filter_upwards [hT.eventually (eventually_ge_atTop (1/τ))] with K hK
  filter_upwards [normWindow_eval_ae h τ,h.cont] with ω hy hw hh B hb hc hm
  have hs : 0 ≤ (τ/(q*N))^3 := by positivity
  have hw' := (hw.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (K*τ))
  have hener := (mergeEnergy_le_pay _ hs _ hb).trans hc
  have h0 := hh.1 B hb hener

  have hupper := contact_transfer r true hN hA hd hd' hτ herr.1 hK he he' hs hb hc
    (fun hr _ => hm (by rw [hr]; rfl)) hw' hy h0 (hh.2.1 B hb hener) h1
  have hlower := contact_transfer (!r) false hqN hA hd hd' hτ herr.1 hK he he' hs hb hc
    (fun _ hf => by contradiction) hw' hy h0 (hh.2.2 B hb hener) h2
  simp only [Bool.false_eq_true,ite_true,ite_false] at hupper hlower
  exact common_time (thinGamma_pos r) (thinGamma_pos (!r)) (by positivity) hupper hlower herr.2

end OracleCount.PseudoRegular
