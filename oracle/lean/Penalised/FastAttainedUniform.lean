module
public import Penalised.FastAttainedGlobal
import Mathlib.Tactic

/-! Uniform separation outside any ratio tolerance or below any bounded offset. The gap is common to all observable one-unit fits. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedUniform
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit AttainedTrial AttainedRisk AttainedGlobal
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}


theorem gap (reg : Regime atTop N L h W) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    {η : ℝ} (hη : 0 < η) (M : ℝ) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ (p : ℝ) (F : (Fin (N i) → ℝ) → Bins),
      0 ≤ p → EventMeas.Observable F (data f (N i)) →
      (∀ᵐ X ∂data f (N i), NearMax (W i) 1 (criterion α p X) (F X)) →
      full γ f F (h i) < LocateLong.target f γ S/2 + δ →
      |p/L i - 1| < η ∧ LossProbe.center (L i) + M < p := by
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra bad
  have counter (j : ℕ) :
      ∃ i ≥ j, ∃ (p : ℝ) (F : (Fin (N i) → ℝ) → Bins),
        0 ≤ p ∧ EventMeas.Observable F (data f (N i)) ∧
        (∀ᵐ X ∂data f (N i), NearMax (W i) 1 (criterion α p X) (F X)) ∧
        full γ f F (h i) < LocateLong.target f γ S/2 + ε j ∧
        ¬ (|p/L i - 1| < η ∧ LossProbe.center (L i) + M < p) := by
    have hb := not_exists.mp bad (ε j)
    have hn := not_eventually.mp (fun hh => hb ⟨by unfold ε; positivity,hh⟩)
    obtain ⟨i,hi,hh⟩ := frequently_atTop.mp hn j
    refine ⟨i,hi,?_⟩
    simp only [not_forall] at hh
    obtain ⟨p,F,hp,ho,hm,hu,hb⟩ := hh
    exact ⟨p,F,hp,ho,hm,hu,hb⟩
  choose k hk y F hp ho hm hu hb using counter
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have r : Trial (N ∘ k) (L ∘ k) (h ∘ k) (W ∘ k) y f α F :=
    ⟨LocateGap.reindex reg ht,ha,Eventually.of_forall hp,Eventually.of_forall ho,
      Eventually.of_forall hm⟩
  obtain ⟨h₁,h₂,_⟩ := attainment r hf P hs hg (by
    intro x hx
    filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hx))] with j hj
    exact (hu j).trans (by linarith only [hj]))
  obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp h₁ η hη).and
    (h₂.eventually (eventually_gt_atTop M))).exists
  rw [Real.dist_eq] at hj
  exact hb j ⟨hj,by simpa only [LocateProbe.offset,Function.comp_apply,lt_sub_iff_add_lt,
    add_comm] using hj'⟩

end OracleCount.Penalised.Extreme.Fast.AttainedUniform
