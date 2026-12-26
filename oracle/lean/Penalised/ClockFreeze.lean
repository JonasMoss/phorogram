module
public import Penalised.ClockIndependent
public import Penalised.ClockBudget
public import Penalised.ClockCorrection
public import Penalised.ClockError
import Mathlib.Tactic

/-! Uniform mean-square freezing of a Brownian bridge on deterministic blocks.
Using the block average for the clock speed keeps adjacent windows disjoint.
The histogram itself is still normalised at its left endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {J : ℕ} {a ε : ℝ}

theorem freeze_clock (hf : H1Density f) (hJ : 0 < J) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0,
    ∀ (Ω : Type) [_m : MeasurableSpace Ω] (μ : Measure Ω) (W : ℝ≥0 → Ω → ℝ),
    IsBrownianReal W μ →
    ∀ (k : ℕ) (x : Fin k → ℝ),
    (∀ i, 0 ≤ x i) → (∀ i, x i + w*J ≤ 1) → (∀ i, a ≤ f (x i)) →
    (∀ i j, i < j → x i + w*J ≤ x j) →
    ∃ (P : Fin k → Ω → Path) (E : Fin k → Ω → ℝ),
      (∀ i, HasLaw (P i) wiener μ) ∧
      iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ ∧
      (∀ i, Integrable (E i) μ ∧ (∫ ω, E i ω ∂μ) ≤ ε) ∧
      ∀ᵐ ω ∂μ, ∀ i, ∀ t ∈ Icc (0:ℝ) J,
        |clockIncrement f (bridgeAt (fun s => W s ω)) (x i) w (f (x i)) t -
          P i ω t|^2 ≤ E i ω := by
  have hdpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hde⟩ := (hdpos.and (((clockMean_limit J).mono_left nhdsWithin_le_nhds).eventually_lt_const he)).exists
  change 0 < d at hd
  filter_upwards [self_mem_nhdsWithin,clockAverage_uniform hf hJ ha hd,
    clockTime_uniform hf hJ (half_pos ha) hd,bridgeCorrection_uniform hf J ha hd]
    with w hw hav hc hb Ω m μ W hW k x hx hr hF hsep
  change 0 < w at hw
  let s := fun i => prim (ext f) (x i)
  let G := fun i => cellAverage f (x i) (x i+w*J)
  let r := fun i => w*G i
  have hs (i) : 0 ≤ s i := prim_zero.symm.trans_le (hf.dens.mono (hx i))
  have hg (i) : 0 < G i := (half_pos ha).trans_le (hav _ (hx i) (hr i) (hF i)).1
  have hpos (i) : 0 < r i := mul_pos hw (hg i)
  have hdis (i j) (h : i < j) : s i + r i * J ≤ s j := by
    have hmass := block_mass_eq_average hf hJ hw (hx i) (hr i)
    have hle := hf.dens.mono (hsep i j h)
    unfold s r G
    linarith
  let P := fun i => scaledPath W (s i) (r i)
  have hp (i) : HasLaw (P i) wiener μ :=
    ⟨scaledPath_aemeasurable hW (hs i) (hpos i),scaledPath_map hW (hs i) (hpos i)⟩
  refine ⟨P,fun i ω => clockBudget J d (P i ω) (W 1 ω),hp,
    scaledPath_independent hW J hs hpos hdis,fun i => ?_,ae_all_iff.mpr fun i => ?_⟩
  · obtain ⟨hi,hv⟩ := clockBudget_integral hW (hp i) J d
    exact ⟨hi,hv.trans_le hde.le⟩
  filter_upwards [scaledPath_ae hW (hs i) (hpos i)] with ω hω t ht
  have hm := clockTime_mem hf hJ hw (hx i) (hr i) (hg i) ht
  have h₀ : P i ω 0 = 0 := by simpa [P] using hω 0 le_rfl
  obtain ⟨h1,h2⟩ := hav _ (hx i) (hr i) (hF i)
  rw [clockIdentity (fun z => W z ω) (P i ω) hw (ha.trans_le (hF i)) (hg i) hω hm.1]
  exact clockAlgebra _ h₀ hm ht (hc _ (hx i) (hr i) h1 t ht) h2
    (hb _ (hx i) (hr i) (hF i) t ht)

end OracleCount.Penalised.Local
