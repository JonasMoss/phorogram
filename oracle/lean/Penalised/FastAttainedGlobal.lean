module
public import Penalised.FastAttainedTrial
import Mathlib.Tactic

/-! Exact characterisation of optimal first-order expected loss over all deterministic nonnegative price sequences. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedGlobal
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit AttainedTrial AttainedRisk
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}


variable (r : Trial N L h W z f α fit) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (hg : 0 ≤ γ)
include r hf P hs hg


theorem ratio (hu : ∀ c > LocateLong.target f γ S/2, ∀ᶠ i in atTop,
    full γ f (fit i) (h i) < c) :
    Tendsto (fun i => z i/L i) atTop (𝓝 1) := by
  let p := fun i => z i/L i
  have exclude (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hn : StrictMono (N ∘ k))
      (hp : Tendsto (p ∘ k) atTop atTop ∨ ∃ q ≠ (1:ℝ), Tendsto (p ∘ k) atTop (𝓝 q)) :
      False := by
    obtain ⟨c,hc,hc'⟩ := strict_gap hf P hs hg (r.reindex hk) hn hp
    obtain ⟨i,hi,hi'⟩ := (hc'.and (hk.eventually (hu c hc))).exists
    exact hi.not_ge hi'.le
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,hms,hn⟩ := strictMono_subseq_of_tendsto_atTop (r.reg.size.comp hns)
  let k := ns ∘ ms
  have hk : Tendsto k atTop atTop := hns.comp hms.tendsto_atTop
  have hfin : ¬ Tendsto (p ∘ k) atTop atTop := fun h => exclude k hk hn (Or.inl h)
  rw [tendsto_atTop] at hfin
  obtain ⟨B,hb⟩ := not_forall.mp hfin
  have hfq : ∃ᶠ i in atTop, (p ∘ k) i ∈ Icc (0:ℝ) B :=
    ((not_eventually.mp hb).and_eventually (hk.eventually r.ratio_nn)).mono
      fun _ hi => ⟨hi.2,(lt_of_not_ge hi.1).le⟩
  obtain ⟨a,_,j,hj,ha⟩ := isCompact_Icc.tendsto_subseq' hfq
  have heq : a = 1 := by
    by_contra h
    exact exclude (k ∘ j) (hk.comp hj.tendsto_atTop) (hn.comp hj) (Or.inr ⟨a,h,ha⟩)
  rw [heq] at ha
  exact ⟨ms ∘ j,ha⟩

theorem attainment (hu : ∀ c > LocateLong.target f γ S/2, ∀ᶠ i in atTop,
    full γ f (fit i) (h i) < c) :
    Tendsto (fun i => z i/L i) atTop (𝓝 1) ∧
    Tendsto (LocateProbe.offset z L) atTop atTop ∧
    Tendsto (fun i => full γ f (fit i) (h i)) atTop (𝓝 (LocateLong.target f γ S/2)) := by
  have hp := ratio r hf P hs hg hu
  have ht := LocateFloor.attainment (r.row hp) hf P hg hs hu
  exact ⟨hp,ht.1,ht.2.2.2⟩

theorem optimal_iff :
    Tendsto (fun i => full γ f (fit i) (h i)) atTop (𝓝 (LocateLong.target f γ S/2)) ↔
      Tendsto (fun i => z i/L i) atTop (𝓝 1) ∧ Tendsto (LocateProbe.offset z L) atTop atTop := by
  constructor
  · intro ht
    have h := attainment r hf P hs hg fun _ hc => ht.eventually (gt_mem_nhds hc)
    exact ⟨h.1,h.2.1⟩
  exact fun h => (iff_offset (r.row h.1) hf P hs hg).mpr h.2

theorem floor {y : ℝ} (hy : y < LocateLong.target f γ S/2) :
    ∀ᶠ i in atTop, y < full γ f (fit i) (h i) := by
  by_contra h
  obtain ⟨k,hk,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  have ht := (attainment (r.reindex hk.tendsto_atTop) hf P hs hg
    (fun _ hc => Eventually.of_forall fun i => (le_of_not_gt (hb i)).trans_lt
      (hy.trans hc))).2.2
  obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds hy)).exists
  exact hb i hi

end OracleCount.Penalised.Extreme.Fast.AttainedGlobal
