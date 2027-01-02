module
public import GridCounts.WindowTail
import Mathlib.Tactic

/-! # Levels and visited cells for a run inside a window

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). At each scale,
charge a long adjacent pair to its left endpoint and the parity of
its index. Pairs with the same parity cannot charge the same cell.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open SampleChainGrid

/-- Count occupied cells in natural units, anchored at the left endpoint.
The knot at the right end is included. -/
def knotVisits (x : ℕ → ℝ) (j : ℕ) (a b T w : ℝ) :=
  (((Finset.range (j+1)).filter fun t => x t ∈ Icc a b).image
    (fun t => ⌊T*(x t-a)/w⌋)).card

variable {x : ℕ → ℝ} {i j d K : ℕ} {a b T w : ℝ}
  {Z : Set ℝ} {F : ℝ → ℝ → ℝ}

private theorem pair_visits (hx : BestPath Z F x j) (hi : i+d+1 ≤ j)
    (hl : a ≤ x i) (hu : x (i+d+1) ≤ b) (ht : 0 < T) (hw : 0 < w)
    (s : Finset (Fin d))
    (hs : ∀ l ∈ s, let t := i+l.val
      w < max (T*(x (t+1)-x t)) (T*(x (t+2)-x (t+1)))) :
    s.card ≤ 2*knotVisits x j a b T w := by
  let cell (t : ℕ) := ⌊T*(x t-a)/w⌋
  let V := ((Finset.range (j+1)).filter fun t => x t ∈ Icc a b).image cell
  let key (l : Fin d) := ((⟨l.val%2,by omega⟩ : Fin 2),cell (i+l.val))
  have hsep {l u : Fin d} (h : l ∈ s) (hle : l.val+2 ≤ u.val) :
      cell (i+l.val) ≠ cell (i+u.val) := by
    intro he
    have h₁ := mul_le_mul_of_nonneg_left
      (hx.ordered (show i+l.val+1 ≤ i+u.val by omega) (by omega)) ht.le
    have h₂ := mul_le_mul_of_nonneg_left
      (hx.ordered (show i+l.val+2 ≤ i+u.val by omega) (by omega)) ht.le
    have h₃ := mul_le_mul_of_nonneg_left (hx.inc (i+l.val) (by omega)).le ht.le
    have hlow : (cell (i+l.val):ℝ)*w ≤ T*(x (i+l.val)-a) :=
      (le_div_iff₀ hw).mp (Int.floor_le _)
    have hhigh : T*(x (i+u.val)-a) < ((cell (i+u.val):ℝ)+1)*w :=
      (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)
    rw [he] at hlow
    rcases lt_max_iff.mp (hs l h) with h|h <;> linarith
  change s.card ≤ 2*V.card
  rw [← Fintype.card_fin 2,← Finset.card_univ,← Finset.card_product]
  refine Finset.card_le_card_of_injOn key ?_ ?_
  · intro l _
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr
      ⟨i+l.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,?_⟩,rfl⟩⟩
    · exact hl.trans (hx.ordered (by omega) (by omega))
    · exact (hx.ordered (by omega) hi).trans hu
  · intro l hl u hu he
    have hp : l.val%2 = u.val%2 := congrArg (fun t => t.1.val) he
    have hc : cell (i+l.val) = cell (i+u.val) := congrArg Prod.snd he
    exact Fin.ext (by
      have h₁ : ¬ l.val+2 ≤ u.val := fun h => hsep hl h hc
      have h₂ : ¬ u.val+2 ≤ l.val := fun h => hsep hu h hc.symm
      omega)

/-- Choose the least level covering both lengths in every pair.
The level sum is bounded by the visits of the whole fit in [a,b]. -/
theorem BestPath.run_levels {G c : ℝ} (hx : BestPath Z F x j) (hi : i+d+1 ≤ j)
    (hl : a ≤ x i) (hu : x (i+d+1) ≤ b) (ht : 0 < T) (hg : 0 < G) (hc : 0 < c)
    (hK : T*(b-a) ≤ c*(2:ℝ)^K*(G/T)^(-(2:ℝ)/5)) :
    ∃ k : Fin d → ℕ, RunCutoff x i T G c k ∧
      ∑ l, k l ≤ 2 * ∑ r ∈ Finset.range K,
        knotVisits x j a b T (c*(2:ℝ)^r*(G/T)^(-(2:ℝ)/5)) := by
  let width (r : ℕ) := c*(2:ℝ)^r*(G/T)^(-(2:ℝ)/5)
  let length (l : Fin d) := let t := i+l.val
    max (T*(x (t+1)-x t)) (T*(x (t+2)-x (t+1)))
  have hbig (l : Fin d) : length l ≤ width K := by
    refine le_trans (max_le ?_ ?_) hK
    · exact mul_le_mul_of_nonneg_left (sub_le_sub
        ((hx.ordered (by omega) hi).trans hu)
        (hl.trans (hx.ordered (by omega) (by omega)))) ht.le
    · exact mul_le_mul_of_nonneg_left (sub_le_sub
        ((hx.ordered (by omega) hi).trans hu)
        (hl.trans (hx.ordered (by omega) (by omega)))) ht.le
  have hex (l : Fin d) : ∃ r, length l ≤ width r := ⟨K,hbig l⟩
  let k (l : Fin d) := Nat.find (hex l)
  refine ⟨k,fun l => Nat.find_spec (hex l),?_⟩
  have he (l : Fin d) : k l = ∑ r ∈ Finset.range K, if r < k l then 1 else 0 := by
    have hle : k l ≤ K := Nat.find_min' (hex l) (hbig l)
    have hf : ((Finset.range K).filter fun r => r < k l) = Finset.range (k l) := by
      ext r
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [Finset.sum_boole,hf,Finset.card_range,Nat.cast_id]
  calc
    _ = ∑ l : Fin d, ∑ r ∈ Finset.range K, if r < k l then 1 else 0 :=
      Finset.sum_congr rfl fun l _ => he l
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.sum_boole,Nat.cast_id]
      refine pair_visits hx hi hl hu ht (by positivity) _ ?_
      intro l h
      exact lt_of_not_ge (Nat.find_min (hex l) (Finset.mem_filter.mp h).2)

end OracleCount.GridCone
