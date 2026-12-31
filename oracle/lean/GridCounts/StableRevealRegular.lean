module
public import GridCounts.StableTriple
public import GridCounts.StableVisitSignedTurns
public import GridCounts.StableTollShift
import Mathlib.Tactic

/-! # From exceptional windows to exceptional knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A regular turn has two sufficiently long adjacent bins. Their widths
separate its cell from any other regular turn's cell.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : ℝ → Finset ℝ → ℝ} {p : Path × Path}

private theorem Route.reveal_count {D : ℝ} (hx : Route S 0 L x j) (hD : 0 < D)
    (J : Finset ℕ) :
    ((range (j-1)).filter fun i : ℕ =>
      2*D ≤ x (i+1)-x i ∧ ⌊x (i+1)/D⌋₊ ∈ J).card ≤ J.card := by
  refine card_le_card_of_injOn (fun i => ⌊x (i+1)/D⌋₊) (fun i hi => (mem_filter.mp hi).2.2) ?_
  have h (i k : ℕ) (hik : i < k) (hk : k < j-1) (hw : 2*D ≤ x (k+1)-x k) :
      ⌊x (i+1)/D⌋₊ ≠ ⌊x (k+1)/D⌋₊ := by
    have hj : k+1 ≤ j := by omega
    have hle : x (i+1) ≤ x k :=
      hx.mono.monotoneOn (show i+1 ≤ j by omega) (show k ≤ j by omega) hik
    have hl := (le_div_iff₀ hD).mp
      (Nat.floor_le (div_nonneg (hx.site (show i+1 ≤ j by omega)).2.1 hD.le))
    have hr := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (x (k+1)/D))
    intro he
    rw [he] at hl
    linarith only [hw,hle,hl,hr,hD]
  intro i hi k hk he
  rcases lt_trichotomy i k with hl|hl|hl
  · exact (h i k hl (mem_range.mp (mem_filter.mp hk).1) (mem_filter.mp hk).2.1 he).elim
  · exact hl
  · exact (h k i hl (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2.1 he.symm).elim

theorem Route.reveal_regular {P : Finset ℝ} {D : ℝ}
    (hx : Route S 0 L x j) (hs : (S ∩ Icc 0 L).Finite) (ox : BestPath S (fee W id 0) x j)
    (hD : 0 < D) (hs' : 0 < s) (hDs : D*s ≤ a)
    (hc : visitTurnCover S 0 L 0 s a g W P) (hg : 0 ≤ g) (J : Finset ℕ) :
    ∃ I : Finset ℕ, I.card ≤ 2*(badTriple W s a x j).card + P.card + J.card + 1 ∧
      ∀ i ∉ I, i+2 ≤ j →
        x (i+1)-x i ≤ s ∧ x (i+2)-x (i+1) ≤ s ∧
        2*D ≤ x (i+1)-x i ∧ 2*D ≤ x (i+2)-x (i+1) ∧
        ¬ visitAvoid S 0 L (x (i+1)) 0 g W ∧ ⌊x (i+1)/D⌋₊ ∉ J := by
  let A := badTriple W s a x j
  let T := (range (j-1)).filter fun i => x (i+1) ∈ P
  let E := (range (j-1)).filter fun i : ℕ => 2*D ≤ x (i+1)-x i ∧ ⌊x (i+1)/D⌋₊ ∈ J
  have hd : T.card ≤ P.card := by
    refine card_le_card_of_injOn (fun i => x (i+1)) (fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi k hk hik
    have h₁ := mem_range.mp (mem_filter.mp hi).1
    have h₂ := mem_range.mp (mem_filter.mp hk).1
    exact Nat.succ.inj (hx.mono.injOn (show i+1 ≤ j by omega) (show k+1 ≤ j by omega) hik)
  have he : E.card ≤ J.card := hx.reveal_count hD J
  refine ⟨insert (j-2) (((A ∪ A.image Nat.pred) ∪ T) ∪ E),?_,?_⟩
  · refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le ..).trans (Nat.add_le_add ?_ he)
    refine (card_union_le ..).trans (Nat.add_le_add ?_ hd)
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  intro i hi hij
  simp only [mem_insert,mem_union,not_or] at hi
  have hj : i+3 ≤ j := by omega
  have ha (p) (hp : p ∉ A) (hl : p+2 ≤ j) :
      x (p+1)-x p ≤ s ∧ a ≤ |W (x (p+1)) - splitChord W (x (p+1)) (x p) (x (p+2))| :=
    by_contra fun hn => hp (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)
  obtain ⟨hw,h₁⟩ := ha i hi.2.1.1.1 (by omega)
  obtain ⟨hw',_⟩ := ha (i+1) (fun h' => hi.2.1.1.2 (mem_image.mpr ⟨i+1,h',rfl⟩)) hj
  change x (i+2)-x (i+1) ≤ s at hw'
  have hr := h₁.trans (ox.toll_radius hij)
  unfold splitRadius at hr
  have hw₀ := sub_nonneg.mpr (ox.inc i (show i < j by omega)).le
  have hw₁ : 0 ≤ x (i+2)-x (i+1) := sub_nonneg.mpr (ox.inc (i+1) hij).le
  have hl : 2*D ≤ x (i+1)-x i := by
    apply le_of_mul_le_mul_right _ hs'
    linarith only [hDs,hr,mul_le_mul_of_nonneg_left hw' hw₀]
  have hr' : 2*D ≤ x (i+2)-x (i+1) := by
    apply le_of_mul_le_mul_right _ hs'
    linarith only [hDs,hr,mul_le_mul_of_nonneg_right hw hw₁]
  refine ⟨hw,hw',hl,hr',?_,fun h => hi.2.2 (mem_filter.mpr ⟨mem_range.mpr (by omega),hl,h⟩)⟩
  have hu : x (i+1) ∉ P := fun h => hi.2.1.2 (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  exact hc hx (fun _ _ hy => (hx.turnNear_of_best hs ox hg).le hs hy) i hij hw h₁ hu

end OracleCount.GridCone
