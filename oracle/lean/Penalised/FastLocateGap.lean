module
public import Penalised.FastLocateFloor
import Mathlib.Tactic

/-! Any fixed upper bound on the transition offset gives a strict risk gap, uniform over prices near ratio one and all observable near-maximizers. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateGap
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks MarkedSplit
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

theorem reindex (reg : Regime atTop N L h W) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Regime atTop (N ∘ k) (L ∘ k) (h ∘ k) (W ∘ k) :=
  ⟨reg.size.comp hk,reg.level.comp hk,hk.eventually reg.pos,hk.eventually reg.cube,
    hk.eventually reg.width_eq,reg.dense.comp hk⟩

/-- The same tolerance works for all prices and all selectors at each sufficiently large
sample size. It can depend on the density, powers, width sequence and offset ceiling. -/
theorem uniform (reg : Regime atTop N L h W) (hf : H1Density f)
    (P : Conditions f D S b U) (hS : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) (M : ℝ) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ (p : ℝ) (F : (Fin (N i) → ℝ) → Bins),
      |p/L i - 1| < δ → p ≤ LossProbe.center (L i) + M →
      EventMeas.Observable F (data f (N i)) →
      (∀ᵐ X ∂data f (N i), NearMax (W i) 1 (criterion α p X) (F X)) →
      LocateLong.target f γ S/2 + δ ≤ full γ f F (h i) := by
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra bad
  have counter (j : ℕ) :
      ∃ i ≥ j, ∃ (p : ℝ) (F : (Fin (N i) → ℝ) → Bins),
        |p/L i - 1| < ε j ∧ p ≤ LossProbe.center (L i) + M ∧
        EventMeas.Observable F (data f (N i)) ∧
        (∀ᵐ X ∂data f (N i), NearMax (W i) 1 (criterion α p X) (F X)) ∧
        full γ f F (h i) < LocateLong.target f γ S/2 + ε j := by
    have hb := not_exists.mp bad (ε j)
    have hn := not_eventually.mp (fun hh => hb ⟨by unfold ε; positivity,hh⟩)
    obtain ⟨i,hi,hh⟩ := frequently_atTop.mp hn j
    refine ⟨i,hi,?_⟩
    push Not at hh
    exact hh
  choose k hk y F hp hM ho hm hu using counter
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hy : Tendsto (fun j => y j / L (k j)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [he.eventually (gt_mem_nhds hη)] with j hj
    rw [Real.dist_eq]
    exact (hp j).trans hj
  have r : Row (N ∘ k) (L ∘ k) (h ∘ k) (W ∘ k) y f α F :=
    ⟨reindex reg ht,ha,hy,Eventually.of_forall ho,Eventually.of_forall hm⟩
  have hh : ∀ x > LocateLong.target f γ S/2, ∀ᶠ j in atTop, full γ f (F j) (h (k j)) < x := by
    intro x hx
    filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hx))] with j hj
    linarith only [hu j,hj]
  have hx := (LocateFloor.attainment r hf P hg hS hh).1
  obtain ⟨j,hj⟩ := (hx.eventually (eventually_gt_atTop M)).exists
  simp only [LocateProbe.offset,Function.comp_apply] at hj
  linarith only [hj,hM j]

end OracleCount.Penalised.Extreme.Fast.LocateGap
