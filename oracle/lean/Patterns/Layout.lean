module
public import Patterns.Transfer
public import HaarRisk.Frontier
import Mathlib.Tactic

/-! # From blocks to the whole interval

A layout is a tree with bins of width about γ. For a finite menu there are finitely many layouts.
So limits for single blocks, in mean absolute error, give the limit for the oracle, which picks
its layout after it has seen the noise. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk AlmostSure SharpRisk

variable {ι : Type*} [Finite ι] {S : ι → Pattern} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ} {A R : ℝ → ℝ → ℝ} {B : Finset ℝ}
    {η γ K : ℝ}

/-- An interval that some tree has as a bin. -/
def Reach (S : ι → Pattern) (e : ℝ × ℝ) : Prop := ∃ T : PTree S, e ∈ T.bins 0 1

omit [Finite ι] in
theorem Reach.proper {e : ℝ × ℝ} (h : Reach S e) : 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 :=
  h.choose.proper h.choose_spec

def blockCost (S : ι → Pattern) (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ) (m : ℝ) (e : ℝ × ℝ) (ω : Ω) :=
  value S f (fun x => X m x ω) m e.1 e.2

/-- A breakpoint in the interior of the block. -/
def Hit (B : Finset ℝ) (e : ℝ × ℝ) : Prop := ∃ x ∈ B, e.1 < x ∧ x < e.2

instance (B : Finset ℝ) : DecidablePred (Hit B) := fun e =>
  inferInstanceAs (Decidable (∃ x ∈ B, e.1 < x ∧ x < e.2))

/-- R m is a primitive of the proposed limiting risk density. -/
structure BlockLimit (μ : Measure Ω) (S : ι → Pattern) (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (R : ℝ → ℝ → ℝ) (B : Finset ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  target : ∀ m, 1 ≤ m → ∀ e, Reach S e → |R m e.2 - R m e.1| ≤ K*(e.2-e.1)
  good : ∀ e, Reach S e → ¬ Hit B e →
    Tendsto (fun m => ∫ ω, |blockCost S f X m e ω - (R m e.2 - R m e.1)| ∂μ) atTop (𝓝 0)
  bad : ∀ e, Reach S e → Hit B e →
    ∀ᶠ m in atTop, (∫ ω, blockCost S f X m e ω ∂μ) ≤ K*(e.2-e.1)

def goodError (S : ι → Pattern) (f : ℝ → ℝ) (X : ℝ → ℝ → Ω → ℝ)
    (R : ℝ → ℝ → ℝ) (B : Finset ℝ) (T : PTree S) (m : ℝ) (ω : Ω) :=
  ∑ e ∈ (T.bins 0 1).filter (fun e => ¬ Hit B e),
    |blockCost S f X m e ω - (R m e.2 - R m e.1)|

theorem block_int (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)) {T : PTree S} {e : ℝ × ℝ}
    (he : e ∈ T.bins 0 1) {m : ℝ} (hm : 1 ≤ m) : Integrable (blockCost S f X m e) μ :=
  value_integrable S f m (T.proper he).2.1 (hx m hm).measurable ((hx m hm).integrable_sq _ _)

theorem goodError_int (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)) (T : PTree S)
    {m : ℝ} (hm : 1 ≤ m) : Integrable (goodError S f X R B T m) μ :=
  integrable_finsetSum _ fun _ he =>
    ((block_int hx (Finset.mem_filter.mp he).1 hm).sub (integrable_const _)).abs

theorem goodError_tendsto (h : BlockLimit μ S f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)) (T : PTree S) :
    Tendsto (fun m => ∫ ω, goodError S f X R B T m ω ∂μ) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum ((T.bins 0 1).filter fun e => ¬ Hit B e) (fun e he =>
    h.good e ⟨T,(Finset.mem_filter.mp he).1⟩ (Finset.mem_filter.mp he).2)
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
  exact (integral_finsetSum _ fun e he =>
    ((block_int hx (Finset.mem_filter.mp he).1 hm).sub (integrable_const _)).abs).symm

omit [Finite ι] in
theorem hit_width (T : PTree S) (hT : T.Narrow γ 0 1) (hg : 0 ≤ γ) (B : Finset ℝ) (hK : 0 ≤ K) :
    ∑ e ∈ (T.bins 0 1).filter (Hit B), K*(e.2-e.1) ≤ K*(B.card*γ) := by
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bad_width T.free B hg hT) hK

omit [Finite ι] [IsProbabilityMeasure μ] in
theorem layout_lower (h : BlockLimit μ S f X R B K) (T : PTree S) (hT : T.Narrow γ 0 1)
    (hg : 0 ≤ γ) {m : ℝ} (hm : 1 ≤ m) (ω : Ω) :
    R m 1-R m 0 ≤ T.fold (value S f (fun x => X m x ω) m) 0 1 + goodError S f X R B T m ω +
      K*(B.card*γ) := by
  rw [← T.fold_diff (R m) 0 1,T.fold_bins zero_lt_one,T.fold_bins zero_lt_one,goodError,
    ← Finset.sum_filter_add_sum_filter_not (T.bins 0 1) (Hit B),
    ← Finset.sum_filter_add_sum_filter_not (T.bins 0 1) (Hit B) (fun e => value S f _ m e.1 e.2)]
  have h1 := hit_width T hT hg B h.pos
  have h2 : ∑ e ∈ (T.bins 0 1).filter (Hit B), (R m e.2 - R m e.1) ≤ K*(B.card*γ) := by
    exact (Finset.sum_le_sum fun e he => (le_abs_self _).trans
      (h.target m hm e ⟨T,(Finset.mem_filter.mp he).1⟩)).trans h1
  have h3 : 0 ≤ ∑ e ∈ (T.bins 0 1).filter (Hit B), value S f (fun x => X m x ω) m e.1 e.2 :=
    Finset.sum_nonneg fun e he => value_nonneg _ _ _ _
      (T.proper (Finset.mem_filter.mp he).1).2.1
  have h4 : ∑ e ∈ (T.bins 0 1).filter (fun e => ¬ Hit B e), (R m e.2-R m e.1) ≤
      (∑ e ∈ (T.bins 0 1).filter (fun e => ¬ Hit B e), value S f (fun x => X m x ω) m e.1 e.2) +
      ∑ e ∈ (T.bins 0 1).filter (fun e => ¬ Hit B e),
        |blockCost S f X m e ω - (R m e.2 - R m e.1)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have := neg_le_abs (blockCost S f X m e ω - (R m e.2 - R m e.1))
    unfold blockCost at *
    linarith only [this]
  linarith only [h2,h3,h4]

/-- One error term serves all layouts, so also the one that the oracle picks. -/
theorem frontier_error (h : BlockLimit μ S f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)) {a : ℝ} (ha : 0 < a) (hg : 0 ≤ γ) :
    ∃ E : ℝ → Ω → ℝ, (∀ m, 1 ≤ m → Integrable (E m) μ) ∧
      Tendsto (fun m => ∫ ω, E m ω ∂μ) atTop (𝓝 0) ∧
      ∀ m, 1 ≤ m → ∀ ω, ∀ T : PTree S, T.Wide a 0 1 → T.Narrow γ 0 1 →
        R m 1-R m 0 ≤ T.fold (value S f (fun x => X m x ω) m) 0 1 + E m ω + K*(B.card*γ) := by
  classical
  have fin := wide_finite S ha zero_lt_one
  let P := fin.toFinset
  refine ⟨fun m ω => ∑ T ∈ P, goodError S f X R B T m ω,
    fun m hm => integrable_finsetSum P fun T _ => goodError_int hx T hm,?_,?_⟩
  · have ht := tendsto_finsetSum P (fun T _ => goodError_tendsto h hx T)
    simp only [Finset.sum_const_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
    exact (integral_finsetSum P fun T _ => goodError_int hx T hm).symm
  intro m hm ω T ht hw
  refine (layout_lower h T hw hg hm ω).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact Finset.single_le_sum (f := fun U => goodError S f X R B U m ω)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fin.mem_toFinset.mpr ht)

theorem adaptive_lower [Nonempty ι] (h : BlockLimit μ S f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)) (hf : SobolevSignal f g)
    (ha : Tendsto (fun m => A m 1-A m 0) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, R m 1-R m 0 ≤ meanCost μ S f (X m) m + ε := by
  obtain ⟨η,-,hS⟩ := exists_fine S
  have hη := hS.pos
  obtain ⟨γ,hg,hg1,hg2⟩ : ∃ γ : ℝ, 0 < γ ∧ η*γ ≤ 1 ∧ K*(B.card*γ) < ε/2 := by
    have hk := h.pos
    let γ := min (1/η) (ε/4/(K*B.card+1))
    have hg : 0 < γ := by unfold γ; positivity
    refine ⟨γ,hg,?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hη).mp (min_le_left _ _)
    · have hh := (le_div_iff₀ (by positivity : 0 < K*B.card+1)).mp
        (show γ ≤ ε/4/(K*B.card+1) from min_le_right _ _)
      linarith only [hh,hg,hε]
  obtain ⟨E,hi,he,hlo⟩ := frontier_error h hx (mul_pos hη hg) hg.le
  have ht : Tendsto (fun m : ℝ => 1/m^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht' : Tendsto (fun m : ℝ => treeEnergy g m (1/m^2) 0 1) atTop (𝓝 0) := by
    have h' := ht.mul_const (slopeEnergy g)
    rw [zero_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
    unfold treeEnergy slopeEnergy
    field_simp
  have hn := ((ht'.add (ha.const_mul (96/(η*γ)))).add he)
  simp only [mul_zero,add_zero] at hn
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (ge_mem_nhds hg),
    hn.eventually (ge_mem_nhds (half_pos hε))] with m hm hd hsmall
  have hm' := zero_lt_one.trans_le hm
  obtain ⟨Z,iz,_,ez,hz⟩ := hS.recovery (by positivity : 0 < 1/m^2)
    ((mul_le_mul_of_nonneg_left hd hη.le).trans hg1) hd hf m (hx m hm).control
  let U := fun ω => value S f (fun t => X m t ω) m 0 1
  have iu : Integrable U μ := value_integrable S f m zero_lt_one (hx m hm).measurable
    ((hx m hm).integrable_sq 0 1)
  have bound (ω : Ω) :
      R m 1-R m 0-K*(B.card*γ)-treeEnergy g m (1/m^2) 0 1 ≤ U ω + Z ω + E m ω := by
    obtain ⟨T,-,hw,hc⟩ := hz ω
    have hl := hlo m hm ω (T.cutoff γ 0 1) (hS.cutoff_wide hg.le T (by simpa using hg1))
      (cutoff_narrow T hw)
    have hvle := value_pre f (fun x => X m x ω) m (T.cutoff_pre γ 0 1) zero_lt_one
    unfold U
    linarith only [hl,hvle,hc]
  have iuz : Integrable (fun ω => U ω + Z ω) μ := iu.add iz
  have hind := integral_mono (integrable_const _) (iuz.add (hi m hm)) bound
  rw [integral_const,probReal_univ,one_smul,integral_add' iuz (hi m hm),integral_add iu iz] at hind
  change R m 1 - R m 0 ≤ (∫ ω, U ω ∂μ) + ε
  linarith only [hind,hsmall,hg2,ez]

private theorem refined_upper (h : BlockLimit μ S f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)) (hg : 0 ≤ γ) (T : PTree S)
    (hw : T.Narrow γ 0 1) :
    ∀ᶠ m in atTop, meanCost μ S f (X m) m ≤ R m 1 - R m 0 +
      (∫ ω, goodError S f X R B T m ω ∂μ) + 2*(K*(B.card*γ)) := by
  let bad := (T.bins 0 1).filter (Hit B)
  let good := (T.bins 0 1).filter fun e => ¬ Hit B e
  have hb : ∀ᶠ m in atTop, ∀ e ∈ bad, (∫ ω, blockCost S f X m e ω ∂μ) ≤ K*(e.2-e.1) := by
    rw [Filter.eventually_all_finset]
    exact fun e he => h.bad e ⟨T,(Finset.mem_filter.mp he).1⟩ (Finset.mem_filter.mp he).2
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with m hbad hm
  let c := fun e => ∫ ω, blockCost S f X m e ω ∂μ
  let d := fun e : ℝ × ℝ => R m e.2 - R m e.1
  let err := fun e => ∫ ω, |blockCost S f X m e ω - d e| ∂μ
  have hi (e) (he : e ∈ T.bins 0 1) : Integrable (blockCost S f X m e) μ := block_int hx he hm
  have h₀ : (∑ e ∈ bad, K*(e.2-e.1)) ≤ K*(B.card*γ) := hit_width T hw hg B h.pos
  have h₁ : (∑ e ∈ bad, c e) ≤ (∑ e ∈ bad, d e) + 2*(K*(B.card*γ)) := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2)) _)
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hh : |d e| ≤ K*(e.2-e.1) := h.target m hm e ⟨T,(Finset.mem_filter.mp he).1⟩
    exact (hbad e he).trans (by linarith only [(abs_le.mp hh).1])
  have h₂ : (∑ e ∈ good, c e) ≤ (∑ e ∈ good, d e) + ∑ e ∈ good, err e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hi' := (hi e (Finset.mem_filter.mp he).1).sub (integrable_const (d e))
    have hle := integral_mono hi' hi'.abs (fun _ => le_abs_self _)
    simp only [Pi.sub_apply] at hle
    rw [integral_sub (hi e (Finset.mem_filter.mp he).1) (integrable_const _),integral_const,
      probReal_univ,one_smul] at hle
    exact sub_le_iff_le_add'.mp hle
  have hl : meanCost μ S f (X m) m ≤ ∑ e ∈ T.bins 0 1, c e := by
    unfold c
    rw [← integral_finsetSum _ hi]
    refine integral_mono (value_integrable S f m zero_lt_one (hx m hm).measurable
      ((hx m hm).integrable_sq 0 1)) (integrable_finsetSum _ hi) fun ω => ?_
    exact (value_graft f (fun x => X m x ω) m T zero_lt_one).trans_eq (T.fold_bins zero_lt_one _)
  have he : (∫ ω, goodError S f X R B T m ω ∂μ) = ∑ e ∈ good, err e :=
    integral_finsetSum _ fun e he =>
      ((hi e (Finset.mem_filter.mp he).1).sub (integrable_const (d e))).abs
  have hd : R m 1 - R m 0 = ∑ e ∈ T.bins 0 1, d e :=
    (T.fold_diff (R m) 0 1).symm.trans (T.fold_bins zero_lt_one _)
  refine hl.trans ?_
  rw [he,hd,← Finset.sum_filter_add_sum_filter_not _ (Hit B) c,
    ← Finset.sum_filter_add_sum_filter_not _ (Hit B) d]
  change (∑ e ∈ bad, c e) + (∑ e ∈ good, c e) ≤ (∑ e ∈ bad, d e) + (∑ e ∈ good, d e) +
    (∑ e ∈ good, err e) + 2*(K*(B.card*γ))
  linarith only [h₁,h₂]

theorem adaptive_upper [Nonempty ι] (h : BlockLimit μ S f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, meanCost μ S f (X m) m ≤ R m 1 - R m 0 + ε := by
  obtain ⟨η,-,hS⟩ := exists_fine S
  have hK := h.pos
  let γ := ε/4 / (K*B.card + 1)
  have hg : 0 < γ := by unfold γ; positivity
  have hsmall : 2*(K*(B.card*γ)) ≤ ε/2 := by
    have : γ*(K*B.card+1) = ε/4 := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨U,-,-,hw,-⟩ := hS.refine (Classical.arbitrary ι) hg (mul_pos hS.pos hg).le le_rfl le_rfl
    .leaf zero_lt_one (PTree.leaf_wide.mpr (by simp))
  filter_upwards [refined_upper h hx hg.le U hw,
    (goodError_tendsto h hx U).eventually_le_const (half_pos hε)] with m hupp he
  linarith only [hupp,hsmall,he]

theorem BlockLimit.mean_limit [Nonempty ι] (h : BlockLimit μ S f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)) (hf : SobolevSignal f g)
    (ha : Tendsto (fun m => A m 1-A m 0) atTop (𝓝 0)) :
    Tendsto (fun m => meanCost μ S f (X m) m - (R m 1-R m 0)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [adaptive_lower h hx hf ha (half_pos he),adaptive_upper h hx (half_pos he)]
    with m h1 h2
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

end OracleCount.Patterns
