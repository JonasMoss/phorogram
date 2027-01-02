module
public import GridCounts.VisitTransport
public import GridCounts.GMomentTail
public import GridCounts.VisitBlock
import Mathlib.Tactic

/-! # A bridge coupling at any fixed mesh

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Use a uniform sample in the strong approximation and transport it
to the reference law of the dyadic visit bound. Its sample times
are the original observations, including the strict count convention.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped NNReal Topology
open ProbabilityTheory OracleCount.Penalised

private theorem constant_h1 : H1Density (fun _ => 1) := by
  refine ⟨(LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
    ?_,fun _ _ => zero_le_one,?_⟩
  · simp
  · simp

private theorem uniform_probability : IsProbabilityMeasure (densLaw (fun _ => 1)) := by
  rw [show densLaw (fun _ => 1) = uniformTime by simp [densLaw,uniformTime]]
  infer_instance

private theorem uniform_times (n : ℕ) :
    ∀ᵐ z ∂iidLaw (densLaw (fun _ => 1)) n,
      sampleTimes n (visitTransport (fun _ => 1) z) = draw n z := by
  have := uniform_probability
  have hs : ∀ᵐ t ∂densLaw (fun _ => 1), t ∈ Ioc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have h : ∀ᵐ z ∂iidLaw (densLaw (fun _ => 1)) n, ∀ i, z i ∈ Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => densLaw (fun _ => 1)) i)
      |>.quasiMeasurePreserving.ae hs
  filter_upwards [h] with z hz
  unfold sampleTimes visitTransport
  apply congrArg (draw n)
  funext i
  have he : visitClock (fun _ => 1) (z i) = z i := by
    rw [visitClock,densLaw_interval continuousOn_const (fun _ _ => zero_le_one)
      le_rfl (hz i).1.le (hz i).2]
    simp
  rw [he,cdf_uncdf (hz i).1.le]

private theorem choose_sample (m : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (C K : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 ≤ (n:ℝ)*width (1+m) ∧ K/(n:ℝ)^2 ≤ ε ∧
      C*log (n:ℝ)/√(n:ℝ) ≤ δ := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hw := hn.atTop_mul_const (width_pos (1+m))
  have hk : Tendsto (fun n : ℕ => K/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ (0:ℕ))).comp hn)
  have hl : Tendsto (fun n : ℕ => C*log (n:ℝ)/√(n:ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp hn
    simpa only [sqrt_eq_rpow,Function.comp_def,mul_div_assoc,mul_zero] using h.const_mul C
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 1,hw.eventually (eventually_ge_atTop 1),
    hk.eventually (gt_mem_nhds hε),hl.eventually (gt_mem_nhds hδ)] with n hp hw' hk' hl'
  exact ⟨hp,hw',le_of_lt hk',le_of_lt hl'⟩

theorem stable_width_coupling (m : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 ≤ (n:ℝ)*width (1+m) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (Z : Ω → Fin n → ℝ) (W : ℝ≥0 → Ω → ℝ) (E : Set Ω),
        MeasurePreserving Z μ (iidLaw linearLaw n) ∧ IsBrownianReal W μ ∧
        MeasurableSet E ∧ μ.real E ≤ ε ∧ ∀ᵐ ω ∂μ, ω ∉ E →
          ∃ Y : ℝ → ℝ, (∀ t ∈ Icc (0:ℝ) 1, |Y t - bridgeAt (fun s => W s ω) t| ≤ δ) ∧
            ∀ t, √(n:ℝ)*Y t = before (sampleTimes n (Z ω)) t - (n:ℝ)*t := by
  have := uniform_probability
  obtain ⟨C,_,K,_,ht⟩ := moment_tail constant_h1
  obtain ⟨n,hn,hm,hK,hC⟩ := choose_sample m hδ hε C K
  obtain ⟨Ω,mo,μ,hμ,X,W,E,hX,hW,hmE,hE,hg⟩ := ht n hn
  refine ⟨n,hn,hm,Ω,mo,μ,hμ,_,W,E,(visitTransport_law _ n).comp hX,hW,hmE,hE.trans hK,?_⟩
  filter_upwards [hX.quasiMeasurePreserving.ae (uniform_times n)] with ω hx hω
  have hp : 0 < (n:ℝ) := by positivity
  have hq : 0 < √(n:ℝ) := by positivity
  refine ⟨fun t => (n:ℝ)*(leftCDF (X ω) t - t)/√(n:ℝ),?_,?_⟩
  · intro t ht'
    have hb := (hg ω hω).2 t ht'
    have he : prim (ext (fun _ => 1)) t = t := by simp [prim,ext]
    rw [bridgeError,he] at hb
    apply le_trans _ hC
    rw [div_sub' hq.ne',abs_div,abs_of_pos hq]
    exact div_le_div_of_nonneg_right hb hq.le
  · intro t
    rw [Function.comp_apply,hx,mul_div_cancel₀ _ hq.ne',mul_sub,leftCDF,
      mul_div_cancel₀ _ hp.ne']
    rfl

end OracleCount.GridCone
