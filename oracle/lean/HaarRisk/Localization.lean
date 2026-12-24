module
public import HaarRisk.LayoutLower
public import HaarRisk.LayoutUpper
import Mathlib.Tactic

/-! Localization sandwich, with a simultaneous guarantee for every
sample-dependent coarse layout above a fixed positive width floor. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ} {S : Finset ℝ}
    {A R : ℝ → ℝ → ℝ} {B : Finset ℝ} {K : ℝ}

def layoutRegret (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (T : Tree) (m : ℝ) (ω : Ω) :=
  layout D f X T m ω - oracleValue D f (fun x => X m x ω) m

omit [MeasurableSpace Ω] in
theorem regret_nonneg {D : ℝ → ℝ → Finset ℝ} {T : Tree} {η : ℝ}
    (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (hv : T.Valid η 0 1) (ha : T.Allowed D 0 1) (m : ℝ) (ω : Ω) :
    0 ≤ layoutRegret D f X T m ω := by
  rw [layoutRegret,sub_nonneg,layout_eq_fold D f X hv]
  exact blockValue_graft f (fun t => X m t ω) m hv ha

/-- Even the worst choice among legal initial layouts with minimum width a
has vanishing excess. The envelope is independent of the selection rule. -/
theorem uniform_of_fixed (hfine : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hr : ∀ T : Tree, T.Allowed (fractionCuts S) 0 1 →
      Tendsto (fun m => ∫ ω, layoutRegret (fractionCuts S) f X T m ω ∂μ) atTop (𝓝 0))
    {a : ℝ} (ha' : 0 < a) :
    ∃ E : ℝ → Ω → ℝ, (∀ m, 1 ≤ m → Integrable (E m) μ) ∧
      Tendsto (fun m => ∫ ω, E m ω ∂μ) atTop (𝓝 0) ∧
      ∀ m ω, ∀ T : Tree, T.Allowed (fractionCuts S) 0 1 →
        (∀ e ∈ T.bins 0 1, a ≤ e.2-e.1) →
        0 ≤ layoutRegret (fractionCuts S) f X T m ω ∧
          layoutRegret (fractionCuts S) f X T m ω ≤ E m ω := by
  classical
  obtain ⟨η,_,hv⟩ := fraction_balance S hfine
  have fin := floorTrees_finite (fractionCuts S) η ha' 0 1
  let P := fin.toFinset
  have hv' (T) (ht : T ∈ P) := (fin.mem_toFinset.mp ht).1
  have ht' (T) (ht : T ∈ P) := (fin.mem_toFinset.mp ht).2.1
  have hi (m) (hm : 1 ≤ m) (T) (ht : T ∈ P) :
      Integrable (layoutRegret (fractionCuts S) f X T m) μ :=
    (layout_int (hx m hm) (hv' T ht)).sub (oracle_integrable _ _ _
      (hx m hm).measurable ((hx m hm).integrable_sq 0 1))
  refine ⟨fun m ω => ∑ T ∈ P, layoutRegret (fractionCuts S) f X T m ω,
    fun m hm => integrable_finsetSum _ (hi m hm),?_,?_⟩
  · have lim := tendsto_finsetSum P (fun T ht => hr T (ht' T ht))
    simp only [Finset.sum_const_zero] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
    exact (integral_finsetSum P (hi m hm)).symm
  intro m ω T ht hw
  exact ⟨regret_nonneg f X (hv T 0 1 zero_lt_one ht) ht m ω,
    Finset.single_le_sum (f := fun U => layoutRegret (fractionCuts S) f X U m ω)
      (fun U hu => regret_nonneg f X (hv' U hu) (ht' U hu) m ω)
      (fin.mem_toFinset.mpr ⟨hv T 0 1 zero_lt_one ht,ht,hw⟩)⟩

namespace BlockLimit
variable (h : BlockLimit μ (fractionCuts S) f X R B K)
    (hf : SobolevSignal f g) (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (ha : Tendsto (fun m => A m 1-A m 0) atTop (𝓝 0))
include h hf hne hs hx ha

theorem sandwich {T : Tree} (ht : T.Allowed (fractionCuts S) 0 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, R m 1-R m 0 - ε ≤ meanValue μ (fractionCuts S) f (X m) m ∧
      (∫ ω, layout (fractionCuts S) f X T m ω ∂μ) ≤ R m 1-R m 0 + ε := by
  obtain ⟨η,hη,hb⟩ := fraction_band S hne hs
  have h₀ := hb (1/η) (1/η) (by positivity) (by field_simp; exact le_rfl) le_rfl
  filter_upwards [adaptive_lower h hx hf hb hη ha he,
    layout_upper h hx hη h₀.split (h₀.balance T ht) ht he] with m hl hu
  exact ⟨sub_le_iff_le_add.mpr hl,hu⟩

theorem mean_limit :
    Tendsto (fun m => meanValue μ (fractionCuts S) f (X m) m - (R m 1-R m 0))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.sandwich hf hne hs hx ha (T := .leaf) trivial (half_pos he)] with m hm
  have hv : Tree.leaf.Valid 0 0 1 := zero_lt_one
  have heq : (∫ ω, layout (fractionCuts S) f X .leaf m ω ∂μ) =
      meanValue μ (fractionCuts S) f (X m) m := by
    simp_rw [layout_eq_fold _ _ _ hv,Tree.fold]
    rfl
  rw [heq] at hm
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [hm.1,hm.2]

theorem fixed_regret {T : Tree} (ht : T.Allowed (fractionCuts S) 0 1) :
    Tendsto (fun m => ∫ ω, layoutRegret (fractionCuts S) f X T m ω ∂μ) atTop (𝓝 0) := by
  obtain ⟨_,_,hv⟩ := fraction_balance S hs
  have hv' := hv T 0 1 zero_lt_one ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.sandwich hf hne hs hx ha ht (show 0 < ε/3 by positivity),
    eventually_ge_atTop (1:ℝ)] with m hm hm'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (regret_nonneg f X hv' ht m))]
  unfold layoutRegret
  rw [integral_sub (layout_int (hx m hm') hv') (oracle_integrable _ _ _
    (hx m hm').measurable ((hx m hm').integrable_sq 0 1))]
  unfold meanValue at hm
  linarith [hm.1,hm.2]

/-- Even the worst choice among legal initial layouts with minimum width a
has vanishing excess. The envelope is independent of the selection rule. -/
theorem uniform_regret {a : ℝ} (ha' : 0 < a) :
    ∃ E : ℝ → Ω → ℝ, (∀ m, 1 ≤ m → Integrable (E m) μ) ∧
      Tendsto (fun m => ∫ ω, E m ω ∂μ) atTop (𝓝 0) ∧
      ∀ m ω, ∀ T : Tree, T.Allowed (fractionCuts S) 0 1 →
        (∀ e ∈ T.bins 0 1, a ≤ e.2-e.1) →
        0 ≤ layoutRegret (fractionCuts S) f X T m ω ∧
          layoutRegret (fractionCuts S) f X T m ω ≤ E m ω :=
  uniform_of_fixed hs hx (fun _ => h.fixed_regret hf hne hs hx ha) ha'

end BlockLimit
end OracleCount.HaarRisk
