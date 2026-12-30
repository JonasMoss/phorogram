module
public import GridCounts.StableVisitOrdered
import Mathlib.Tactic

/-! # A segment with both endpoints in one shifted block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Bound the span in time and number of bins, and bracket any time
in that span by a bin whose start belongs to the same block.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {x : ℕ → ℝ} {L b p : ℝ} {P r a c i j : ℕ}

def visitSpan (b : ℝ) (P r i : ℕ) (x : ℕ → ℝ) (j a c : ℕ) : Prop :=
  a < c ∧ c < j ∧ visitBlock b P r (x a) = i ∧ visitBlock b P r (x c) = i

theorem Route.visit_inside (hx : Route S 0 L x j) (hb : 0 < b)
    (hs : visitSpan b P r i x j a c) {n : ℕ} (ha : a ≤ n) (hn : n ≤ c) :
    visitBlock b P r (x n) = i := by
  obtain ⟨_,hc,ha',hc'⟩ := hs
  have hmono (z w : ℕ) (hzw : z ≤ w) (hw : w ≤ j) :
      visitBlock b P r (x z) ≤ visitBlock b P r (x w) :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_right (hx.mono.monotoneOn (hzw.trans hw) hw hzw) hb.le)) _)
  exact le_antisymm ((hmono n c hn hc.le).trans_eq hc')
    (ha'.symm.trans_le (hmono a n ha (by omega)))

theorem Route.visit_inside_block (hx : Route S 0 L x j) (hb : 0 < b)
    (hs : visitSpan b P r i x j a c) (hp : x a ≤ p) (hp' : p ≤ x c) :
    ∃ n, a ≤ n ∧ n < c ∧ x n ≤ p ∧ p ≤ x (n+1) ∧ visitBlock b P r (x n) = i := by
  have he : ∃ l : ℕ, a < l ∧ p ≤ x l := ⟨c,hs.1,hp'⟩
  have hm := Nat.find_min' he (show a < c ∧ p ≤ x c from ⟨hs.1,hp'⟩)
  obtain ⟨hl,hp''⟩ := Nat.find_spec he
  generalize hn : Nat.find he = l at hm hl hp''
  cases l with
  | zero => omega
  | succ n =>
    refine ⟨n,by omega,hm,?_,hp'',hx.visit_inside hb hs (by omega) (by omega)⟩
    rcases (show a ≤ n by omega).eq_or_lt with h|h
    · exact h ▸ hp
    exact le_of_not_ge fun hu => Nat.find_min he (show n < Nat.find he by omega) ⟨h,hu⟩

theorem Route.visit_span (hx : Route S 0 L x j) (hb : 0 < b) (hP : 0 < P)
    (hs : visitSpan b P r i x j a c) :
    x c - x a ≤ P*b ∧ (↑(c-a):ℝ) ≤ visitLoad b P r x j i := by
  obtain ⟨hac,hc,ha',hc'⟩ := hs
  constructor
  · let A := ⌊x a/b⌋₊+r
    let C := ⌊x c/b⌋₊+r
    have hd : A/P = C/P := ha'.trans hc'.symm
    have h₁ := Nat.mod_add_div A P
    have h₂ := Nat.mod_add_div C P
    rw [hd] at h₁
    have h₃ := Nat.mod_lt C hP
    have hle : ⌊x c/b⌋₊+1 ≤ ⌊x a/b⌋₊+P := by
      have h : C+1 ≤ A+P := by omega
      unfold C A at h
      omega
    have h₄ := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (x c/b))
    have h₅ := (le_div_iff₀ hb).mp (Nat.floor_le
      (div_nonneg (hx.site (hac.le.trans hc.le)).2.1 hb.le))
    have h₆ := (Nat.cast_le (α:=ℝ)).mpr hle
    push_cast at h₆
    linarith only [h₄,h₅,mul_le_mul_of_nonneg_right h₆ hb.le]
  · apply Nat.cast_le.mpr
    rw [← Nat.card_Ico a c]
    refine card_le_card fun n hn => ?_
    obtain ⟨han,hnc⟩ := mem_Ico.mp hn
    refine mem_filter.mpr ⟨mem_range.mpr (hnc.trans hc),?_⟩
    exact hx.visit_inside hb ⟨hac,hc,ha',hc'⟩ han hnc.le

theorem BestPath.visit_direct {F : ℝ → ℝ → ℝ} (hx : BestPath S F x j)
    (hac : a < c) (hc : c ≤ j) : pathCost F x a c ≤ F (x a) (x c) := by
  let y (i : ℕ) := if i = 0 then x a else x c
  have hm (i : ℕ) (_ : i ≤ 1) : y i ∈ S := by
    unfold y
    split <;> exact hx.mem _ (by omega)
  have hi (i : ℕ) (h : i < 1) : y i < y (i+1) := by
    have : i = 0 := by omega
    subst i
    exact hx.mono hac hc
  simpa [y] using hx.segment hac.le hc y 1 rfl rfl hm hi

end OracleCount.GridCone
