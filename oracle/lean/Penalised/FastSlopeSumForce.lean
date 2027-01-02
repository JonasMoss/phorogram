module
public import Penalised.FastSlopeSumCut
import Mathlib.Tactic

/-! Exact insertion at a prescribed real cut. Both preliminary splits preserve all old knots. Only bins in a strip of width 6w need a local noise estimate. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumForce
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}

def LocalCost (w K : ℝ) (F H : ℝ × ℝ → ℝ) :=
  ∀ (C : Bins) a b x, Valid w C → 0 ≤ a → b ≤ 1 → b-a ≤ 6*w →
    IsKnot C a → IsKnot C b → w ≤ x-a → w ≤ b-x →
    (∑ e ∈ insideBins C a b, F e) ≤ F (a,x) + F (x,b) + K + ∑ e ∈ insideBins C a b, H e

structure Strip (w x : ℝ) (D : Bins) : Prop where
  proper : ∀ e ∈ D, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ w ≤ e.2-e.1 ∧ e.2-e.1 ≤ 6*w
  window : ∀ e ∈ D, x-3*w ≤ e.1 ∧ e.2 ≤ x+3*w
  sep : (D : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2)
  count : D.card ≤ 6

theorem strip (hc : Valid w C) (hw : 0 < w) (hx : 3*w ≤ x) (hy : x+3*w ≤ 1)
    (ha : a ∈ Icc (x-3*w) (x-w)) (hb : b ∈ Icc (x+w) (x+3*w))
    (ka : IsKnot C a) (kb : IsKnot C b) : Strip w x (insideBins C a b) := by
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  have he := inside hc (by linarith) (by linarith) ka kb
  have hs : insideBins C a b ⊆ C := Finset.filter_subset _ _
  constructor
  · intro e hm
    obtain ⟨h₁,_,h₂⟩ := he.1.proper e hm
    exact ⟨by linarith,by linarith,he.2 e hm,by linarith⟩
  · intro e hm
    obtain ⟨h₁,_,h₂⟩ := he.1.proper e hm
    exact ⟨ha.trans h₁,h₂.trans hb'⟩
  · exact fun _ he _ hd hn => hc.1.disjoint (hs he) (hs hd) hn
  have ht := Finset.sum_le_sum he.2
  rw [Finset.sum_const,nsmul_eq_mul,ShapePatch.sum_length he.1 (by linarith)] at ht
  exact_mod_cast (le_of_mul_le_mul_right (by linarith :
    ((insideBins C a b).card:ℝ)*w ≤ 6*w) hw)

theorem force (hb : Valid w B) (hw : 0 < w) (hK : 0 ≤ K) (hs : Splits w K F)
    (hg : LocalCost w M F H) (hx : 3*w ≤ x) (hy : x+3*w ≤ 1) :
    ∃ C D, Valid w C ∧ Strip w x D ∧ IsKnot C x ∧
      (∀ y, IsKnot B y → x+3*w ≤ y ∨ y ≤ x-3*w → IsKnot C y) ∧
      (∑ e ∈ B, F e) ≤ (∑ e ∈ C, F e) + (2*K+M) + ∑ e ∈ D, H e := by
  obtain ⟨C,a,b,hC,ha,hb,ka,kb,hm,hq⟩ := bracket hb hw hK hs hx hy
  have hD := strip hC hw hx hy ha hb ka kb
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  have hl : 0 ≤ a := by linarith
  have hr : b ≤ 1 := by linarith
  have h₁ := Feasible.singleton hw (by linarith : w ≤ x-a)
  have h₂ := Feasible.singleton hw (by linarith : w ≤ b-x)
  have h₃ := h₁.append h₂ (by linarith) (by linarith)
  have hi := inside hC hl hr ka kb
  have hd : insideBins C a b ⊆ C := Finset.filter_subset _ _
  have hv := replace_valid hC hd hi.1 h₃
  refine ⟨_,_,hv,hD,(ends hv (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_singleton_self (a,x))))).2,?_,?_⟩
  · intro y hk hout e he ho
    rcases Finset.mem_union.mp he with he|he
    · exact hm y hk _ (Finset.mem_sdiff.mp he).1 ho
    obtain ⟨hl,_,hr⟩ := h₃.1.proper e he
    rcases hout with h|h <;> linarith
  have ht := sum_change hC hd hi.1 h₃.1 F
  rw [Finset.sum_union (h₁.1.disjoint h₂.1),Finset.sum_singleton,Finset.sum_singleton] at ht
  linarith only [ht,hq,hg C a b x hC hl hr (by linarith) ka kb (by linarith) (by linarith)]

end OracleCount.Penalised.Extreme.Fast.SlopeSumForce
