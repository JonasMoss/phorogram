module
public import Penalised.FastSlopeSumCubic
import Mathlib.Tactic

/-! A bin can cross a knot separating adjacent slopes and still lie wholly in the slope union. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumUnion
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

def region (S : Bins) := ⋃ d ∈ S, Ico d.1 d.2
def onSlope (S : Bins) (e : ℝ × ℝ) := Ico e.1 e.2 ⊆ region S

theorem single (hd : d ∈ S) (ha : d.1 ≤ e.1) (hb : e.2 ≤ d.2) : onSlope S e :=
  (Ico_subset_Ico ha hb).trans (subset_iUnion₂_of_subset d hd Subset.rfl)

theorem check (S : Bins) (e : ℝ × ℝ) :
    onSlope S e ↔ e.2 ≤ e.1 ∨ (e.1 ∈ region S ∧
      ∀ d ∈ S, d.2 ∈ Ico e.1 e.2 → d.2 ∈ region S) := by
  constructor
  · intro h
    rcases le_or_gt e.2 e.1 with h'|h'
    · exact Or.inl h'
    exact Or.inr ⟨h ⟨le_rfl,h'⟩,fun _ _ hx => h hx⟩
  intro h x hx
  obtain ⟨h₁,h₂⟩ := h.resolve_left (hx.1.trans_lt hx.2).not_ge
  let A := S.filter fun d => d.1 ≤ x
  obtain ⟨d,hd,hl,hr⟩ := mem_iUnion₂.mp h₁
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image A Prod.snd ⟨d,
    Finset.mem_filter.mpr ⟨hd,hl.trans hx.1⟩⟩
  have ht := hr.trans_le (hm d (Finset.mem_filter.mpr ⟨hd,hl.trans hx.1⟩))
  obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
  rcases lt_or_ge x a.2 with h|h
  · exact mem_iUnion₂.mpr ⟨a,ha,ha',h⟩
  obtain ⟨b,hb,hb',hb''⟩ := mem_iUnion₂.mp (h₂ a ha ⟨ht.le,h.trans_lt hx.2⟩)
  exact (hb''.not_ge (hm b (Finset.mem_filter.mpr ⟨hb,hb'.trans h⟩))).elim

theorem measurable (n : ℕ) (S : Bins) :
    MeasurableSet {q : (Fin n → ℝ) × ℝ × ℝ | onSlope S q.2} := by
  have hu : MeasurableSet (region S) :=
    MeasurableSet.biUnion S.finite_toSet.countable fun _ _ => measurableSet_Ico
  have he : {q : (Fin n → ℝ) × ℝ × ℝ | onSlope S q.2} =
      {q | q.2.2 ≤ q.2.1} ∪ ({q | q.2.1 ∈ region S} ∩ ⋂ d ∈ (S : Set (ℝ × ℝ)),
        {q | d.2 ∈ Ico q.2.1 q.2.2 → d.2 ∈ region S}) := by
    ext q
    simp only [Set.mem_ofPred_eq,check,Set.mem_union,Set.mem_inter_iff,Set.mem_iInter,
      Finset.mem_coe]
  rw [he]
  refine (measurableSet_le measurable_snd.snd measurable_snd.fst).union
    ((measurable_snd.fst hu).inter (MeasurableSet.biInter S.finite_toSet.countable ?_))
  intro d hd
  by_cases h : d.2 ∈ region S
  · simp [h]
  simp only [h,imp_false]
  exact ((measurableSet_le measurable_snd.fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd.snd)).compl

theorem longest (he : e.1 < e.2) (hx : onSlope S e) :
    ∃ d ∈ S, e.2-e.1 ≤ S.card * portion e d.1 d.2 := by
  have hs : Ico e.1 e.2 ⊆ ⋃ d ∈ S, Ico (max e.1 d.1) (min e.2 d.2) := by
    intro x hy
    obtain ⟨d,hd,hl,hr⟩ := mem_iUnion₂.mp (hx hy)
    exact mem_iUnion₂.mpr ⟨d,hd,max_le hy.1 hl,lt_min hy.2 hr⟩
  have hn : S.Nonempty := by
    obtain ⟨d,hd,_⟩ := mem_iUnion₂.mp (hx (left_mem_Ico.mpr he))
    exact ⟨d,hd⟩
  obtain ⟨d,hd,hm⟩ := S.exists_max_image (fun d => portion e d.1 d.2) hn
  have heq := Subset.antisymm hs (iUnion₂_subset fun d hd =>
    Ico_subset_Ico (le_max_left ..) (min_le_left ..))
  have hu := measureReal_biUnion_finset_le (μ := volume) S
    (fun d => Ico (max e.1 d.1) (min e.2 d.2))
  rw [← heq] at hu
  simp only [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr he.le)] at hu
  refine ⟨d,hd,hu.trans ?_⟩
  simpa only [Finset.sum_const,nsmul_eq_mul,portion] using Finset.sum_le_sum hm

end OracleCount.Penalised.Extreme.Fast.SlopeSumUnion
