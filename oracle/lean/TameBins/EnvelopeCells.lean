module

public import TameBins.EnvelopeInterface
import Mathlib.Tactic

/-!
# Parts of near-best partitions

The bins on one side of a bin of a near-best partition are near-best too (`NearBest.sides`). So if
Z j bounds the number of occupied bins of all near-best partitions inside the cell j of a window,
then ∑ (Z j + 1) is a bound for the whole window (`card_cells`).
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount OracleCount.CLT OracleCount.GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {w : Batch} {a b c ε : ℝ} {P : Bins} {e : ℝ × ℝ}

theorem partOn_self (hP : PartOn a b P) (h : a = b) : P = ∅ :=
  Finset.eq_empty_of_forall_notMem fun e he => by have := hP.proper e he; linarith

/-- Both sides of a bin of a near-best partition. -/
theorem NearBest.sides (h : NearBest f n w a c ε P) (he : e ∈ P) :
    NearBest f n w a e.1 ε (P.filter fun d => d.2 ≤ e.1) ∧
      NearBest f n w e.2 c ε (P.filter fun d => e.2 ≤ d.1) := by
  have hp := h.part.proper e he
  have hL := h.part.left_of he
  have hR := h.part.right_of he
  have hE : PartOn e.1 e.2 {e} := PartOn.single hp.2.1
  have hs := h.part.sum_three he (binCost f n w)
  have key (Q R : Bins) (hQ : PartOn a e.1 Q) (hR : PartOn e.2 c R) :
      winCost f n w P ≤ winCost f n w Q + binCost f n w e + winCost f n w R + ε := by
    have h1 := hQ.union hE hp.1 hp.2.1.le
    have h2 := h.best _ (h1.union hR (hp.1.trans hp.2.1.le) hp.2.2)
    rwa [winCost, winCost, Finset.sum_union (h1.disjoint hR), Finset.sum_union (hQ.disjoint hE),
      Finset.sum_singleton] at h2
  refine ⟨⟨hL, fun Q hQ => ?_⟩, ⟨hR, fun Q hQ => ?_⟩⟩
  · have := key Q _ hQ hR
    unfold winCost at *; linarith
  · have := key _ Q hL hQ
    unfold winCost at *; linarith

theorem card_three (hP : PartOn a c P) (he : e ∈ P) : ((occ w P).card : ℝ) ≤
    (occ w (P.filter fun d => d.2 ≤ e.1)).card + 1 + (occ w (P.filter fun d => e.2 ≤ d.1)).card := by
  have h := hP.sum_three he fun e => if 0 < cnt w e.1 e.2 then (1:ℝ) else 0
  simp only [occ, Finset.card_filter]
  push_cast
  rw [h]
  gcongr
  split_ifs <;> norm_num

/-- **Cells.** Bounds for the cells of a window give a bound for the window. -/
theorem card_cells {y Z : ℕ → ℝ} {K : ℕ} (h0 : ∀ j < K, 0 ≤ Z j)
    (hZ : ∀ j < K, ∀ a c, y j ≤ a → a < c → c ≤ y (j+1) → ∀ P, NearBest f n w a c ε P →
      ((occ w P).card : ℝ) ≤ Z j) :
    ∀ a c, y 0 ≤ a → a < c → c ≤ y K → ∀ P, NearBest f n w a c ε P →
      ((occ w P).card : ℝ) ≤ ∑ j ∈ Finset.range K, (Z j + 1) := by
  induction K with
  | zero => intro a c h1 h2 h3; linarith
  | succ K ih =>
    intro a c h1 h2 h3 P hP
    have h0K := h0 K K.lt_succ_self
    have h0 (j) (hj : j < K) := h0 j (hj.trans K.lt_succ_self)
    have ih := ih h0 fun j hj => hZ j (hj.trans K.lt_succ_self)
    have hK := hZ K K.lt_succ_self
    have hS : 0 ≤ ∑ j ∈ Finset.range K, (Z j + 1) :=
      Finset.sum_nonneg fun j hj => add_nonneg (h0 j (Finset.mem_range.mp hj)) zero_le_one
    rw [Finset.sum_range_succ]
    rcases le_or_gt c (y K) with h4 | h4
    · linarith [ih a c h1 h2 h4 P hP]
    rcases le_or_gt (y K) a with h5 | h5
    · linarith [hK a c h5 h2 h3 P hP]
    obtain ⟨e, he, h6, h7⟩ := hP.part.covers (y K) ⟨h5.le, h4⟩
    have hp := hP.part.proper e he
    obtain ⟨hL, hR⟩ := hP.sides he
    have h8 := card_three (w := w) hP.part he
    have h9 : ((occ w (P.filter fun d => d.2 ≤ e.1)).card : ℝ) ≤
        ∑ j ∈ Finset.range K, (Z j + 1) := by
      rcases hp.1.eq_or_lt with h | h
      · rw [partOn_self hL.part h]; simpa [occ] using hS
      · exact ih _ _ h1 h h6 _ hL
    have h10 : ((occ w (P.filter fun d => e.2 ≤ d.1)).card : ℝ) ≤ Z K := by
      rcases hp.2.2.eq_or_lt with h | h
      · rw [partOn_self hR.part h]; simpa [occ] using h0K
      · exact hK _ _ h7.le h h3 _ hR
    linarith

end TameBins.Envelope
