module
public import GridCounts.StableVisitFlag
import Mathlib.Tactic

/-! # Measurable lists using only exterior knot times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The allowed times can omit many open bins. Every code and the size
of the list can then be read without the heights inside those bins.
-/

open Real MeasureTheory Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k j l r : ℕ} {t u K : ℝ} {T : Set ℝ} {W V : ℝ → ℝ}

def visitExteriorCodes (t u K : ℝ) (k j : ℕ) (T : Set ℝ) (W : ℝ → ℝ) :=
  (visitSkeletons t u K k j W).filter fun f =>
    Route (latticeSites 0 u) 0 (u*k) (decodeWidth u f) j ∧
    ∀ i ≤ j, decodeWidth u f i ∈ T

theorem visitExteriorCodes_shift {c : ℝ} (h : ∀ z ∈ T, W z = V z + c) :
    visitExteriorCodes t u K k j T W = visitExteriorCodes t u K k j T V := by
  suffices ∀ (W V : ℝ → ℝ) (c : ℝ), (∀ z ∈ T, W z = V z + c) →
      visitExteriorCodes t u K k j T W ⊆ visitExteriorCodes t u K k j T V from
    Subset.antisymm (this W V c h) (this V W (-c) fun z hz => by rw [h z hz]; ring)
  intro W V c h f hf
  obtain ⟨ha,hx,ht⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (mem_filter.mp ha).2.transfer (fun _ _ => rfl) (fun i hi => h _ (ht i hi))⟩,hx,ht⟩

theorem visitExteriorCodes_congr (h : Set.EqOn W V T) :
    visitExteriorCodes t u K k j T W = visitExteriorCodes t u K k j T V :=
  visitExteriorCodes_shift (c:=0) (fun _ hz => by rw [h hz,add_zero])

theorem measurableSet_visitExteriorCodes (t u K : ℝ) (k j : ℕ) (T : Set ℝ) (f : Fin j → Fin k) :
    MeasurableSet {W | f ∈ visitExteriorCodes t u K k j T W} := by
  simp only [visitExteriorCodes,visitSkeletons,mem_filter,mem_univ,true_and]
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  simp only [visitSkeletonTest,Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.const _).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (by unfold edgeTurn edgeSlope; fun_prop) measurable_const

private theorem visit_exterior_card {α : Type} [Fintype α] (L : (ℝ → ℝ) → Finset α)
    (h : ∀ i, MeasurableSet {W | i ∈ L W}) (M : ℝ) :
    MeasurableSet {W | ((L W).card:ℝ) ≤ M} := by
  have he : (fun W => ((L W).card:ℝ)) =
      fun W => ∑ i : α, {V | i ∈ L V}.indicator (fun _ => (1:ℝ)) W := by
    ext W
    simp [Set.indicator]
  refine measurableSet_le ?_ measurable_const
  rw [he]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (h i)

theorem measurableSet_visitExteriorCodes_card (t u K : ℝ) (k j : ℕ) (T : Set ℝ) (M : ℝ) :
    MeasurableSet {W | ((visitExteriorCodes t u K k j T W).card:ℝ) ≤ M} :=
  visit_exterior_card _ (measurableSet_visitExteriorCodes t u K k j T) M

theorem visitExteriorCodes_sample (hu : 0 < u) (hT : 0 ∈ T) (t K : ℝ)
    (k j : ℕ) (p : Path × Path) :
    visitExteriorCodes t u K k j T (linePath p) =
      visitAnchorList u t K {n : Fin k | visitTime u n ∉ T} j (lineSteps k 0 u p) := by
  ext f
  constructor
  · intro hf
    obtain ⟨ha,hx,ht⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hx,?_⟩
    · apply visitSkeletonTest.transfer (mem_filter.mp ha).2 (fun _ _ => rfl) (c:=linePath p 0)
      intro i hi
      obtain ⟨n,hn⟩ := jump_site_index hu (hx.site hi)
      rw [← hn,jump_readGrid hu,← Function.comp_apply (g:=lineSteps k 0 u) (f:=gridPath),
        ← lineGrid_eq,lineGrid,zero_add,sub_add_cancel]
    · intro i hi n hn he
      exact hn (show u*(n.val+1:ℕ) ∈ T from he ▸ ht i hi)
  intro hf
  obtain ⟨_,hx,ho⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨visitAnchorList_sample hu _ _ _ _ _ hf,hx,?_⟩
  intro i hi
  obtain ⟨n,hn⟩ := jump_site_index hu (hx.site hi)
  cases n using Fin.cases with
  | zero => simpa [← hn] using hT
  | succ n => exact of_not_not fun h => ho i hi n (by
      change visitTime u n ∉ T
      exact fun hz => h (hn ▸ hz)) hn.symm


def visitExteriorFlags (t u K : ℝ) (k l r : ℕ) (T : Set ℝ) (W : ℝ → ℝ) :
    Finset (VisitFlag k l r) :=
  visitExteriorCodes t u K k l T W ×ˢ (visitExteriorCodes t u K k r T W ×ˢ univ)

theorem visitExteriorFlags_shift {c : ℝ} (h : ∀ z ∈ T, W z = V z + c) :
    visitExteriorFlags t u K k l r T W = visitExteriorFlags t u K k l r T V := by
  unfold visitExteriorFlags
  rw [visitExteriorCodes_shift h,visitExteriorCodes_shift h]

theorem visitExteriorFlags_congr (h : Set.EqOn W V T) :
    visitExteriorFlags t u K k l r T W = visitExteriorFlags t u K k l r T V :=
  visitExteriorFlags_shift (c:=0) (fun _ hz => by rw [h hz,add_zero])

theorem measurableSet_visitExteriorFlags (t u K : ℝ) (k l r : ℕ) (T : Set ℝ)
    (a : VisitFlag k l r) :
    MeasurableSet {W | a ∈ visitExteriorFlags t u K k l r T W} := by
  simp only [visitExteriorFlags,mem_product,mem_univ,and_true,Set.ofPred_and]
  exact (measurableSet_visitExteriorCodes _ _ _ _ _ _ _).inter
    (measurableSet_visitExteriorCodes _ _ _ _ _ _ _)

theorem measurableSet_visitExteriorFlags_card (t u K : ℝ) (k l r : ℕ) (T : Set ℝ) (M : ℝ) :
    MeasurableSet {W | ((visitExteriorFlags t u K k l r T W).card:ℝ) ≤ M} :=
  visit_exterior_card _ (measurableSet_visitExteriorFlags t u K k l r T) M

theorem visitExteriorFlags_card :
    (visitExteriorFlags t u K k l r T W).card =
      (visitExteriorCodes t u K k l T W).card *
      ((visitExteriorCodes t u K k r T W).card * 2^l) := by
  rw [visitExteriorFlags,card_product,card_product,card_univ,Fintype.card_finset,Fintype.card_fin]

theorem visitExteriorFlags_sample {p : Path × Path} {a : VisitFlag k l r} {ρ : ℝ}
    (hu : 0 < u) (hT : 0 ∈ T) (hg : ∀ i ∈ visitGuard u a, visitTime u i ∈ T)
    (hx : a.1 ∈ visitAnchorList u t K ∅ l (lineSteps k 0 u p))
    (hy : a.2.1 ∈ visitAnchorList u t K ∅ r (lineSteps k 0 u p))
    (hl : ((visitAnchorList u t K ∅ l (lineSteps k 0 u p)).card:ℝ) ≤ exp (ρ*t))
    (hr : ((visitAnchorList u t K ∅ r (lineSteps k 0 u p)).card:ℝ) ≤ exp (ρ*t))
    (hf : (Fintype.card (Finset (Fin l)):ℝ) ≤ exp (ρ*t)) :
    let F := visitExteriorFlags t u K k l r T (linePath p)
    a ∈ F ∧ (F.card:ℝ) ≤ exp (3*ρ*t) := by
  dsimp only [visitExteriorFlags]
  rw [visitExteriorCodes_sample hu hT,visitExteriorCodes_sample hu hT]
  constructor
  · refine mem_product.mpr ⟨visitAnchorList_protect hu hx ?_,
      mem_product.mpr ⟨visitAnchorList_protect hu hy ?_,mem_univ _⟩⟩
    · exact fun i hi h => h (hg i (mem_union_left _ hi))
    exact fun i hi h => h (hg i (mem_union_right _ hi))
  rw [card_product,card_product,card_univ,Nat.cast_mul,Nat.cast_mul,
    show 3*ρ*t = ρ*t+(ρ*t+ρ*t) by ring,exp_add,exp_add]
  exact mul_le_mul ((Nat.cast_le.mpr (card_le_card (visitAnchorList_sub _ _ _ _ _ _))).trans hl)
    (mul_le_mul ((Nat.cast_le.mpr (card_le_card (visitAnchorList_sub _ _ _ _ _ _))).trans hr)
      hf (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le

end OracleCount.GridCone
