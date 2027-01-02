module

public import PseudoRegular.ThinEnvelopeStable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {u y : α → ℝ}

/-- At every height, the expected envelope converges even when the
starting height varies along with the envelope radius. We pull the
integrals back to the underlying probability space before using almost
sure stability of the zero set. -/
theorem thinEnvMean_limit (r upper : Bool) (hN : 0 < N) (hu : Tendsto u l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 ≤ u i) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => thinEnvMean r upper N (u i) (y i)) l (𝓝 (thinMean r N x)) := by
  let W := windowMk canonical_brownian 0 1
  have hm : Measurable W := windowMk_meas _ _ _
  have := (canonical_brownian.hasLaw_eval 0).isProbabilityMeasure
  let F := fun i (X : Path) => thinEnv r upper N (u i) (ContinuousMap.const I (y i) + X)
  let f := fun X : Path => thinLocal r N (ContinuousMap.const I x + X)
  have hF (i) (hi : 0 ≤ u i) : AEMeasurable (F i) (preLaw.map W) :=
    thinEnv_shift_aemeasurable r upper hN hi (y i) _
  have hf : Measurable f := (thinLocal_meas r hN).comp (measurable_const.add measurable_id)
  have he : thinMean r N x = ∫ w, f (W w) ∂preLaw :=
    integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [he]
  have ht : Tendsto (fun i => ∫ w, F i (W w) ∂preLaw) l (𝓝 (∫ w, f (W w) ∂preLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => thinEnvCap N) ?_ ?_
      (integrable_const _) ?_
    · exact hp.mono fun i hi => ((hF i hi).comp_measurable hm).aestronglyMeasurable
    · filter_upwards [hp] with i hi
      filter_upwards with w
      rw [Real.norm_of_nonneg (thinEnv_nonneg r upper hN hi _)]
      exact thinEnv_le_cap _ _ hN hi _
    filter_upwards [brownian_stable canonical_brownian (-x)] with w hw
    have hshift : W w - ContinuousMap.const I (-x) = ContinuousMap.const I x + W w := by
      ext t
      simp only [sub_apply,ContinuousMap.const_apply,add_apply]
      ring
    rw [show windowMk canonical_brownian 0 1 w = W w from rfl,hshift] at hw
    exact hw.thinEnv_limit r upper hN hu hp hy
  apply ht.congr'
  filter_upwards [hp] with i hi
  exact (integral_map hm.aemeasurable (hF i hi).aestronglyMeasurable).symm

theorem thinMean_limit (r : Bool) (hN : 0 < N) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => thinMean r N (y i)) l (𝓝 (thinMean r N x)) := by
  simpa only [thinEnvMean,thinEnv_zero r false hN,thinMean] using
    (thinEnvMean_limit r false hN (tendsto_const_nhds (x := (0:ℝ)))
      (Eventually.of_forall fun _ => le_rfl) hy)

theorem thinEnvMean_compact (r upper : Bool) (hN : 0 < N) (he : 0 < ε)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ x ∈ K,
      |thinEnvMean r upper N η x - thinMean r N x| ≤ ε * exp (-|x|) := by
  let s := {p : ℝ × ℝ | |thinEnvMean r upper N p.1 p.2 - thinMean r N p.2| ≤
    ε * exp (-|p.2|)}
  have hs : s ∈ (𝓝[>] (0:ℝ)) ×ˢ nhdsSet K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x _
    let l := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x
    have hu : Tendsto Prod.fst l (𝓝[>] (0:ℝ)) := tendsto_fst
    have hy : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
    have hpos : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
    have hp : ∀ᶠ p in l, 0 ≤ p.1 := hu.eventually (hpos.mono fun _ h => h.le)
    have ht := thinEnvMean_limit r upper hN (hu.mono_right nhdsWithin_le_nhds) hp hy
    have hm := thinMean_limit r hN hy
    have hv := ((ht.sub hm).abs).eventually_lt ((Real.continuous_exp.continuousAt.tendsto.comp hy.abs.neg).const_mul ε)
      (by rw [sub_self,abs_zero]; positivity)
    exact hv.mono fun _ h => h.le
  exact (show ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ nhdsSet K, p ∈ s from hs).curry.mono
    fun _ h => h.self_of_nhdsSet

end OracleCount.PseudoRegular
