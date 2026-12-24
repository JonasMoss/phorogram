module
public import HaarRisk.BlockOracle
public import HaarRisk.Frontier
public import HaarRisk.MeanBound
import Mathlib.Tactic

/-! A common error budget for all possible macro layouts. Only the blocks
which contain no breakpoint need a local limit in mean absolute error. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ℝ → ℝ → Finset ℝ} {f : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ}
    {R : ℝ → ℝ → ℝ} {B : Finset ℝ} {η γ K : ℝ}

def reachable (D : ℝ → ℝ → Finset ℝ) (e : ℝ × ℝ) : Prop :=
  ∃ T : Tree, T.Valid 0 0 1 ∧ T.Allowed D 0 1 ∧ e ∈ T.bins 0 1

def cellOpt (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (m : ℝ) (e : ℝ × ℝ) (ω : Ω) :=
  blockValue D f (fun x => X m x ω) m e.1 e.2

def layout (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (T : Tree) (m : ℝ) (ω : Ω) :=
  ∑ e ∈ T.bins 0 1, cellOpt D f X m e ω

/-- R m is a primitive of the proposed leading risk density. -/
structure BlockLimit (μ : Measure Ω) (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ)
    (X : ℝ → ℝ → Ω → ℝ) (R : ℝ → ℝ → ℝ) (B : Finset ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  target : ∀ m, 1 ≤ m → ∀ e, reachable D e →
    |R m e.2 - R m e.1| ≤ K*(e.2-e.1)
  good : ∀ e, reachable D e → (¬ ∃ x ∈ B, e.1 < x ∧ x < e.2) →
    Tendsto (fun m => ∫ ω, |cellOpt D f X m e ω - (R m e.2 - R m e.1)| ∂μ) atTop (𝓝 0)
  bad : ∀ e, reachable D e → (∃ x ∈ B, e.1 < x ∧ x < e.2) →
    ∀ᶠ m in atTop, (∫ ω, cellOpt D f X m e ω ∂μ) ≤ K*(e.2-e.1)

theorem target_sum {T : Tree} {l r : ℝ} (hv : T.Valid η l r) (P : ℝ → ℝ) :
    ∑ e ∈ T.bins l r, (P e.2 - P e.1) = P r-P l := by
  induction T generalizing l r with
  | leaf => simp [Tree.bins]
  | split t L R ih jh =>
    rw [Tree.bins, Finset.sum_union hv.bins_disjoint]
    rw [Tree.Valid] at hv
    rw [ih hv.2.2.2.2.1,jh hv.2.2.2.2.2]
    ring

omit [IsProbabilityMeasure μ] in
theorem layout_int {m : ℝ} {A : ℝ → ℝ} (hx : GaussianClock μ (X m) A)
    {T : Tree} (hv : T.Valid η 0 1) :
    Integrable (layout D f X T m) μ :=
  integrable_finsetSum _ fun e he =>
    blockValue_integrable D f m (hv.bins_free.proper e he).2.1 hx

def goodError (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (R : ℝ → ℝ → ℝ) (B : Finset ℝ) (T : Tree) (m : ℝ) (ω : Ω) :=
  ∑ e ∈ (T.bins 0 1).filter (fun e => ¬ ∃ x ∈ B, e.1 < x ∧ x < e.2),
    |cellOpt D f X m e ω - (R m e.2 - R m e.1)|

variable {A : ℝ → ℝ → ℝ} {T : Tree}

theorem goodError_int (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hv : T.Valid η 0 1) {m : ℝ} (hm : 1 ≤ m) :
    Integrable (goodError D f X R B T m) μ := by
  apply integrable_finsetSum
  intro e he
  exact ((blockValue_integrable D f m
    (hv.bins_free.proper e (Finset.mem_filter.mp he).1).2.1 (hx m hm)).sub (integrable_const _)).abs

theorem goodError_tendsto (h : BlockLimit μ D f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hv : T.Valid η 0 1) (ha : T.Allowed D 0 1) :
    Tendsto (fun m => ∫ ω, goodError D f X R B T m ω ∂μ) atTop (𝓝 0) := by
  let P := (T.bins 0 1).filter (fun e => ¬ ∃ x ∈ B, e.1 < x ∧ x < e.2)
  have ht := tendsto_finsetSum P (fun e he =>
    h.good e ⟨T,hv.zero_balance,ha,(Finset.mem_filter.mp he).1⟩ (Finset.mem_filter.mp he).2)
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
  symm
  apply integral_finsetSum
  intro e he
  exact ((blockValue_integrable D f m
    (hv.bins_free.proper e (Finset.mem_filter.mp he).1).2.1 (hx m hm)).sub (integrable_const _)).abs

omit [IsProbabilityMeasure μ] in
theorem layout_lower (h : BlockLimit μ D f X R B K) (hv : T.Valid η 0 1)
    (ha : T.Allowed D 0 1) (hg : 0 ≤ γ) (hw : ∀ e ∈ T.bins 0 1, e.2-e.1 ≤ γ)
    {m : ℝ} (hm : 1 ≤ m) (ω : Ω) :
    R m 1-R m 0 ≤ layout D f X T m ω + goodError D f X R B T m ω + K*(B.card*γ) := by
  let p := fun e : ℝ × ℝ => ∃ x ∈ B, e.1 < x ∧ x < e.2
  rw [← target_sum hv (R m),layout,goodError,
    ← Finset.sum_filter_add_sum_filter_not (T.bins 0 1) p,
    ← Finset.sum_filter_add_sum_filter_not (T.bins 0 1) p (fun e => cellOpt D f X m e ω)]
  have h1 := mul_le_mul_of_nonneg_left (bad_width hv.bins_free B hg hw) h.pos
  rw [Finset.mul_sum] at h1
  have h2 : ∑ e ∈ (T.bins 0 1).filter p, (R m e.2 - R m e.1) ≤ K*(B.card*γ) :=
    (Finset.sum_le_sum fun e he => (le_abs_self _).trans
      (h.target m hm e ⟨T,hv.zero_balance,ha,(Finset.mem_filter.mp he).1⟩)).trans h1
  have h3 : 0 ≤ ∑ e ∈ (T.bins 0 1).filter p, cellOpt D f X m e ω :=
    Finset.sum_nonneg fun e he => blockValue_nonneg _ _ _ _
      (hv.bins_free.proper e (Finset.mem_filter.mp he).1).2.1
  have h4 : ∑ e ∈ (T.bins 0 1).filter (fun e => ¬ p e), (R m e.2-R m e.1) ≤
      (∑ e ∈ (T.bins 0 1).filter (fun e => ¬ p e), cellOpt D f X m e ω) +
      ∑ e ∈ (T.bins 0 1).filter (fun e => ¬ p e), |cellOpt D f X m e ω - (R m e.2 - R m e.1)| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ => by
      linarith only [neg_le_abs (cellOpt D f X m e ω - (R m e.2 - R m e.1))]
  unfold p at *
  linarith only [h2,h3,h4]

end OracleCount.HaarRisk
