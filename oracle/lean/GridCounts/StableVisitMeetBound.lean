module
public import GridCounts.StableVisitMeetCount
public import GridCounts.StableVisitSectionSum
import Mathlib.Tactic

/-! # The total cost of narrow crossings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge an exceptional section once at its cap. The charged reference
bins are all different by disjointness, regardless of the other sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {W V : ℝ → ℝ} {p v s u e f D B C : ℝ} {x y : ℕ → ℝ} {G : ℕ → ℝ}
  {i l j m a b c d : ℕ}

/-- A section with two meetings. The other sample and the price can be
chosen separately on each section. -/
def visitMet (u D B : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (a b c d : ℕ) : Prop :=
  a < b ∧ c < d ∧ x (b+1) - x a ≤ D ∧
  ∃ (V : ℝ → ℝ) (p : ℝ) (y : ℕ → ℝ) (m : ℕ) (e f : ℝ),
    d < m ∧ y (d+1) - y c ≤ D ∧ |p| ≤ B ∧
    BestPath (latticeSites 0 u) (fee V id p) y m ∧
    (∀ i, a ≤ i → i ≤ b+1 → V (x i) = W (x i) - (e + f*x i)) ∧
    (∀ i, c ≤ i → i ≤ d+1 → V (y i) = W (y i) - (e + f*y i)) ∧
    visitMeet V (x a) (x (a+1)) (y c) (y (c+1)) ∧
    visitMeet V (x b) (x (b+1)) (y d) (y (d+1))

def visitMeetBound (u D B C H : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {a b c d : ι → ℕ},
    Pairwise (fun i h => Disjoint (Ico (a i) (b i+1)) (Ico (a h) (b h+1))) →
    (∀ i, b i < j ∧ visitMet u D B W x (a i) (b i) (c i) (d i)) →
    (∑ i, min C |((b i-a i:ℕ):ℝ)-((d i-c i:ℕ):ℝ)|) ≤ H

theorem visitSectionBudget.meet_bound {r : ℝ}
    (hg : visitSectionBudget (latticeSites 0 u) W D x j v G)
    (hu : 0 < u) (hv : 0 < v) (hD : 0 < D) (hC : 0 ≤ C) (hB : B ≤ v)
    (hs : 16*D*B ≤ s*v)
    (hx : Route (latticeSites 0 u) 0 r x j)
    (ho : BestPath (latticeSites 0 u) (fee W id 0) x j) :
    visitMeetBound u D B C (2*G j + C*(rimBins W u s (2*D^2) x j).card) W x j := by
  intro ι _ a b c d hd h
  let P := rimBins W u s (2*D^2) x j
  let T (i : ι) := Ico (a i) (b i+1) ∩ P
  have ht (i : ι) : a i ≤ b i+1 := (h i).2.1.le.trans (Nat.le_succ _)
  have h₁ := hg.sum ht (fun i => (h i).1) hd
  have h₂ : (∑ i, ((T i).card:ℝ)) ≤ P.card := by
    have hsub : univ.biUnion T ⊆ P := by
      intro n hn
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
      exact (mem_inter.mp hi).2
    have hf := card_le_card hsub
    rw [card_biUnion (fun i _ k _ he => (hd he).mono inter_subset_left inter_subset_left)] at hf
    exact_mod_cast hf
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h₂ hC))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨hb,hab,hcd,hx',V,p,y,m,e,f,hm,hy',hp,hy,he,hf,hl,hr⟩ := h i
  by_cases hn : (T i).Nonempty
  · have h₃ : (1:ℝ) ≤ (T i).card := by exact_mod_cast card_pos.mpr hn
    have h₄ := hg.2.1 (hab.trans hb).le hb (ht i)
    exact (min_le_left _ _).trans ((le_mul_of_one_le_right hC h₃).trans
      (le_add_of_nonneg_left (by linarith only [h₄])))
  have no (n : ℕ) (h₀ : n ∈ Ico (a i) (b i+1)) : n ∉ P :=
    fun hp => hn ⟨n,mem_inter.mpr ⟨h₀,hp⟩⟩
  have h₅ : 16*D*max p 0 ≤ s*v :=
    (mul_le_mul_of_nonneg_left (max_le ((le_abs_self _).trans hp)
      ((abs_nonneg _).trans hp)) (by positivity : 0 ≤ 16*D)).trans hs
  exact (min_le_right _ _).trans ((hg.meet hu h₅ hx hab hb hx' hv (hp.trans hB) ho hy
    hcd hm hy' he hf hl hr (no _ (mem_Ico.mpr ⟨le_rfl,by omega⟩))
      (no _ (mem_Ico.mpr ⟨hab.le,by omega⟩))).trans (le_add_of_nonneg_right (by positivity)))

end OracleCount.GridCone
