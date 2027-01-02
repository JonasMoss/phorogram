module

public import StepCounts.Bound
import Mathlib.Tactic

/-! Run budgets for empirical histograms. Empty bins count just like occupied bins. -/

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B D : Bins} {e : ℝ × ℝ} {n K : ℕ}

/-- The unique possible preceding bin of the same width. -/
def prev (e : ℝ × ℝ) : ℝ × ℝ := (2 * e.1 - e.2, e.1)

def runStarts (B : Bins) : Bins := B.filter fun e => prev e ∉ B

def runs (B : Bins) := (runStarts B).card

@[simp] theorem mem_runStarts : e ∈ runStarts B ↔ e ∈ B ∧ prev e ∉ B :=
  Finset.mem_filter

@[simp] theorem runs_empty : runs ∅ = 0 := by simp [runs, runStarts]

theorem runs_le_card (B : Bins) : runs B ≤ B.card := Finset.card_filter_le _ _

theorem runs_pos (h : FreePartition B) : 0 < runs B := by
  obtain ⟨e, he, h0, h1⟩ := h.covers 0 ⟨le_rfl, one_pos⟩
  refine Finset.card_pos.mpr ⟨e, mem_runStarts.mpr ⟨he, fun hp => ?_⟩⟩
  have := (h.proper _ hp).1
  simp only [prev] at this
  linarith

theorem runs_union_le (B D : Bins) : runs (B ∪ D) ≤ runs B + runs D := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le (runStarts B) (runStarts D))
  intro e he
  simp only [mem_runStarts, Finset.mem_union] at he ⊢
  tauto

/-- No new runs if every equal adjacent pair survives the displacement. -/
theorem runs_image_le (B : Bins) (g : ℝ × ℝ → ℝ × ℝ)
    (hg : ∀ e ∈ B, prev e ∈ B → prev (g e) = g (prev e)) :
    runs (B.image g) ≤ runs B := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := runStarts B) (f := g))
  intro e he
  obtain ⟨hm, hp⟩ := mem_runStarts.mp he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
  refine Finset.mem_image_of_mem g (mem_runStarts.mpr ⟨hd, fun h => hp ?_⟩)
  rw [hg d hd h]
  exact Finset.mem_image_of_mem _ h

def runLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (K : ℕ) : ℝ :=
  ⨅ P : {P : Bins // FreePartition P ∧ runs P ≤ K}, histLoss f X P

def runPricedLoss (f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) : ℝ :=
  ⨅ P : {P : Bins // FreePartition P}, (n * histLoss f X P + t * runs P)

theorem feasible (hK : 0 < K) : Nonempty {P : Bins // FreePartition P ∧ runs P ≤ K} := by
  refine ⟨⟨{(0,1)}, ⟨?_, ?_, ?_, ?_⟩, (runs_le_card _).trans ?_⟩⟩
  · simp
  · simp
  · simp
  · simp
  · rw [Finset.card_singleton]; exact hK

theorem runLoss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (K : ℕ) : 0 ≤ runLoss f X K :=
  Real.iInf_nonneg fun P => histLoss_nonneg f X P.1

theorem runLoss_le (f : ℝ → ℝ) (X : Fin n → ℝ) (h : FreePartition B) (hk : runs B ≤ K) :
    runLoss f X K ≤ histLoss f X B :=
  ciInf_le (f := fun P : {P : Bins // FreePartition P ∧ runs P ≤ K} => histLoss f X P.1) ⟨0, Set.forall_mem_range.mpr fun P => histLoss_nonneg f X P.1⟩ ⟨B,h,hk⟩

theorem weak_duality (f : ℝ → ℝ) (X : Fin n → ℝ) (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t) :
    runPricedLoss f t X ≤ n * runLoss f X K + t * K := by
  have := feasible hK
  unfold runLoss
  rw [Real.mul_iInf_of_nonneg (by positivity : 0 ≤ (n:ℝ)), ← sub_le_iff_le_add]
  refine le_ciInf fun P => ?_
  apply sub_le_iff_le_add.mpr
  refine le_trans (ciInf_le (f := fun B : {B : Bins // FreePartition B} =>
    n * histLoss f X B + t * runs B) ?_ ⟨P.1,P.2.1⟩) ?_
  · exact ⟨0, Set.forall_mem_range.mpr fun B => add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (histLoss_nonneg _ _ _)) (by positivity)⟩
  · gcongr
    exact P.2.2

end OracleCount.PseudoRegular
