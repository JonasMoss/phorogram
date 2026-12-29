module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

/-! # Testing an approximate maximum using countably many evaluations

See oracle/note/fixed-bin/README.md, “Which argmax tools fit”.
For a bounded test g, take its upper envelope on rational near maximizers.
This works on the product sigma field, even when the sample spaces change. -/

open Set Filter Topology MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

open scoped Classical in
def testCandidate (g : ℝ → ℝ) (B R δ : ℝ) (q : ℚ) (Z : ℝ → ℝ) : ℝ :=
  if |(q : ℝ)| < R ∧ ∀ v : ℚ, |(v : ℝ)| < R → Z v ≤ Z q + δ then g q else -B

/-- Upper test on a window of radius R with objective tolerance δ.
Use -B as a default, where |g| ≤ B. -/
def envelope (g : ℝ → ℝ) (B R δ : ℝ) (Z : ℝ → ℝ) : ℝ :=
  ⨆ q : ℚ, testCandidate g B R δ q Z

variable {g Z : ℝ → ℝ} {B R δ x : ℝ}

theorem measurable_envelope (g : ℝ → ℝ) (B R δ : ℝ) :
    Measurable (envelope g B R δ) := by
  apply Measurable.iSup
  intro q
  unfold testCandidate
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [ofPred_and]
  apply MeasurableSet.inter
  · by_cases h : |(q:ℝ)| < R <;> simp [h]
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) ((measurable_pi_apply _).add_const _)

private theorem testCandidate_bound (hg : ∀ x, |g x| ≤ B) (R δ : ℝ) (q : ℚ) (Z : ℝ → ℝ) :
    |testCandidate g B R δ q Z| ≤ B := by
  unfold testCandidate
  split
  · exact hg q
  rw [abs_neg, abs_of_nonneg ((abs_nonneg _).trans (hg 0))]

private theorem testCandidate_le (hg : ∀ x, |g x| ≤ B) (R δ : ℝ) (q : ℚ) (Z : ℝ → ℝ) :
    testCandidate g B R δ q Z ≤ envelope g B R δ Z := by
  exact le_ciSup (f := fun q => testCandidate g B R δ q Z)
    ⟨B,forall_mem_range.mpr fun q => (abs_le.mp (testCandidate_bound hg R δ q Z)).2⟩ q

theorem envelope_bound (hg : ∀ x, |g x| ≤ B) (R δ : ℝ) (Z : ℝ → ℝ) :
    |envelope g B R δ Z| ≤ B :=
  abs_le.mpr ⟨(abs_le.mp (testCandidate_bound hg R δ 0 Z)).1.trans (testCandidate_le hg R δ 0 Z),
    ciSup_le fun q => (abs_le.mp (testCandidate_bound hg R δ q Z)).2⟩

theorem envelope_congr (g : ℝ → ℝ) (B δ : ℝ) {Y : ℝ → ℝ}
    (h : ∀ u, |u| < R → Y u = Z u) :
    envelope g B R δ Y = envelope g B R δ Z := by
  unfold envelope
  apply iSup_congr
  intro q
  unfold testCandidate
  split <;> split
  · rfl
  · next h₁ h₂ =>
      exact (h₂ ⟨h₁.1, fun v hv => by rw [← h _ hv, ← h _ h₁.1]; exact h₁.2 v hv⟩).elim
  · next h₁ h₂ =>
      exact (h₁ ⟨h₂.1, fun v hv => by rw [h _ hv, h _ h₂.1]; exact h₂.2 v hv⟩).elim
  · rfl

private theorem rational_near {p : ℝ → Prop} (h : ∀ᶠ u in 𝓝 x, p u) :
    ∃ q : ℚ, p q := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨x,hx⟩
  exact ⟨q,hu hq⟩

theorem le_envelope (hg : ∀ x, |g x| ≤ B) (hc : Continuous g)
    (hx : |x| < R) (hz : ContinuousAt Z x) (hd : 0 < δ)
    (hm : ∀ u, |u| < R → Z u ≤ Z x + δ/2) :
    g x ≤ envelope g B R δ Z := by
  by_contra! h
  have h₁ := (continuous_abs.tendsto x).eventually_lt_const hx
  have h₂ := (hc.tendsto x).eventually_const_lt h
  have h₃ := hz.eventually_const_lt (show Z x - δ/2 < Z x by linarith)
  obtain ⟨q,hq,hgq,hzq⟩ := rational_near (h₁.and (h₂.and h₃))
  have hw : ∀ v : ℚ, |(v : ℝ)| < R → Z v ≤ Z q + δ := fun v hv => by
    linarith [hm v hv]
  have hl := testCandidate_le hg R δ q Z
  rw [testCandidate, ite_eq_left ⟨hq,hw⟩] at hl
  exact hgq.not_ge hl

private theorem separated (hc : Continuous g) (hz : Continuous Z)
    (hm : ∀ u, u ≠ x → Z u < Z x)
    (ht : ∃ R : ℝ, ∀ u : ℝ, R ≤ |u| → Z u < Z 0 - 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ u, g x + ε ≤ g u → Z u ≤ Z x - η := by
  obtain ⟨r,hr⟩ := ht
  have h₀ : Z 0 ≤ Z x := by
    by_cases h : 0 = x
    · rw [h]
    exact (hm 0 h).le
  let S := Icc (-r) r ∩ {u | g x + ε ≤ g u}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  rcases S.eq_empty_or_nonempty with h|h
  · refine ⟨1, one_pos, fun u hu => ?_⟩
    have hur : r ≤ |u| := by
      by_contra! hv
      exact notMem_empty u (h ▸ (show u ∈ S from ⟨abs_le.mp hv.le, hu⟩))
    linarith [hr u hur]
  obtain ⟨y,hy,hmax⟩ := hS.exists_isMaxOn h hz.continuousOn
  have hyx : y ≠ x := by
    have := show g x + ε ≤ g y from hy.2
    intro e
    rw [e] at this
    linarith
  refine ⟨min 1 (Z x - Z y), lt_min one_pos (sub_pos.mpr (hm _ hyx)), fun u hu => ?_⟩
  rcases le_total r |u| with hr'|hr'
  · linarith [hr u hr', min_le_left (1:ℝ) (Z x - Z y)]
  have hu' : u ∈ S := ⟨abs_le.mp hr',hu⟩
  linarith [show Z u ≤ Z y from hmax hu', min_le_right (1:ℝ) (Z x - Z y)]

theorem tendsto_envelope (hg : ∀ x, |g x| ≤ B) (hc : Continuous g) (hz : Continuous Z)
    (hm : ∀ u, u ≠ x → Z u < Z x)
    (ht : ∃ R : ℝ, ∀ u : ℝ, R ≤ |u| → Z u < Z 0 - 1) :
    Tendsto (fun k : ℕ => envelope g B k (1 / ((k:ℝ)+1)) Z) atTop (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨η,hη,hs⟩ := separated hc hz hm ht (half_pos he)
  obtain ⟨v,hv⟩ := rational_near
    ((hz.tendsto x).eventually_const_lt (show Z x - η/2 < Z x by linarith))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |(v:ℝ)|),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hη)]
    with k hk hvk hd
  have hm' (u : ℝ) : Z u ≤ Z x := (eq_or_ne u x).elim (fun h => h ▸ le_rfl)
    fun h => (hm u h).le
  let δ := 1 / ((k:ℝ)+1)
  have hd' : 0 < δ := by unfold δ; positivity
  have hl := le_envelope hg hc hk hz.continuousAt hd' fun u _ =>
    (hm' u).trans (le_add_of_nonneg_right (by positivity))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
  suffices envelope g B k δ Z ≤ g x + ε/2 by change envelope g B k δ Z - g x < ε; linarith
  apply ciSup_le
  intro q
  unfold testCandidate
  split
  · next h =>
      by_contra! hq
      linarith [hs q hq.le, h.2 v hvk]
  · linarith [(abs_le.mp (hg x)).1]

end OracleCount.FixedBin
