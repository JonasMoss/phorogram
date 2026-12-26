module
public import Penalised.FastBiasRate
public import Count.BufferPatch
import Mathlib.Tactic

/-! Equal increments of the optimal knot density on each non-flat piece. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open MeasureTheory Set Real
open scoped Classical

def inc (s : ℝ → ℝ) (e : Cell) := ∫ x in e.1..e.2, s x
def Subcell (e b : Cell) := b.1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b.2
variable {s : ℝ → ℝ} {l r q : ℝ} {n : ℕ}

theorem equal_patch (hi : IntervalIntegrable s volume l r) (hl : l < r)
    (hn : 0 < n) (hq : 0 < q) (ht : (∫ x in l..r, s x) = n*q) :
    ∃ B, Patch (fun _ => True) l r B ∧ B.card = n ∧ ∀ e ∈ B, inc s e = q := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨_,Patch.singleton hl trivial trivial,by simp,by simpa [inc] using ht⟩
    have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hl.le] at hc
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    push_cast at ht
    have hlt : q < ∫ x in l..r, s x := by nlinarith
    obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hl.le hc
      (show q ∈ Icc (∫ x in l..l, s x) (∫ x in l..r, s x) from
        ⟨by simpa using hq.le,hlt.le⟩)
    have hlx := hx.1.lt_of_ne (by rintro rfl; simp at hxe; linarith)
    have hxr := hx.2.lt_of_ne (by rintro rfl; linarith)
    have hi₁ := hi.mono_set (show uIcc l x ⊆ uIcc l r by
      rw [uIcc_of_le hlx.le,uIcc_of_le hl.le]; exact Icc_subset_Icc_right hxr.le)
    have hi₂ := hi.mono_set (show uIcc x r ⊆ uIcc l r by
      rw [uIcc_of_le hxr.le,uIcc_of_le hl.le]; exact Icc_subset_Icc_left hlx.le)
    obtain ⟨B,hB,hcard,he⟩ := ih hi₂ hxr (Nat.pos_of_ne_zero hz)
      (by linarith [intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂])
    have hs : Patch (fun _ => True) l x {(l,x)} := Patch.singleton hlx trivial trivial
    refine ⟨_,hs.append hB hlx.le hxr.le,?_,?_⟩
    · rw [Finset.card_union_of_disjoint (hs.disjoint hB),Finset.card_singleton,hcard,add_comm]
    intro e he'
    rcases Finset.mem_union.mp he' with h|h
    · obtain rfl := Finset.mem_singleton.mp h
      exact hxe
    exact he e h

variable {P : Bins} {A b w H R : ℝ}

theorem assemble (hP : FreePartition P) (Q : Cell → Cell → Prop)
    (hp : ∀ p ∈ P, ∃ B, Patch (fun _ => True) p.1 p.2 B ∧ ∀ e ∈ B, Q p e) :
    ∃ D, FreePartition D ∧ ∀ e ∈ D, ∃ p ∈ P, Subcell e p ∧ Q p e := by
  choose! B hb hq using hp
  refine ⟨P.biUnion B,⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨l,m,r⟩ := (hb p hp).proper e he
    exact ⟨(hP.proper _ hp).1.trans l,m,r.trans (hP.proper _ hp).2.2⟩
  · intro e he f hf
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨q,hq,hf⟩ := Finset.mem_biUnion.mp hf
    rcases hP.sep p hp q hq with rfl|h|h
    · exact (hb p hp).sep e he f hf
    · exact .inr (.inl (((hb p hp).proper _ he).2.2.trans (h.trans ((hb q hq).proper _ hf).1)))
    exact .inr (.inr (((hb q hq).proper _ hf).2.2.trans (h.trans ((hb p hp).proper _ he).1)))
  · intro x hx
    obtain ⟨p,hp,hx⟩ := hP.covers x hx
    obtain ⟨e,he,he'⟩ := (hb p hp).covers x hx
    exact ⟨e,Finset.mem_biUnion.mpr ⟨p,hp,he⟩,he'⟩
  intro e he
  obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp he
  exact ⟨p,hp,(hb p hp).proper _ he,hq p hp e he⟩

def Fitted (s : ℝ → ℝ) (A R H : ℝ) (p e : Cell) :=
  (e = p ∧ inc s p = 0) ∨
  (e.2-e.1 ≤ H ∧ R ≤ A * inc s e ∧ A * inc s e ≤ 1)

theorem construct (hP : Valid w P) (ha : 0 < A) (hr : 0 < R)
    (hi : ∀ p ∈ P, IntervalIntegrable s volume p.1 p.2)
    (hs : ∀ p ∈ P, inc s p = 0 ∨
      (0 < inc s p ∧ R*(A*inc s p + 1) ≤ A*inc s p ∧
       ∀ e, Subcell e p → (R ≤ A*inc s e → w ≤ e.2-e.1) ∧
         (A*inc s e ≤ 1 → e.2-e.1 ≤ H))) :
    ∃ D, Valid w D ∧ ∀ e ∈ D, ∃ p ∈ P, Subcell e p ∧ Fitted s A R H p e := by
  suffices aux : ∀ p ∈ P, ∃ B, Patch (fun _ => True) p.1 p.2 B ∧
      ∀ e ∈ B, w ≤ e.2-e.1 ∧ Fitted s A R H p e by
    obtain ⟨D,hd,h⟩ := assemble hP.1 (fun p e => w ≤ e.2-e.1 ∧ Fitted s A R H p e) aux
    refine ⟨D,⟨hd,?_⟩,?_⟩
    · intro e he
      obtain ⟨_,_,_,hw,_⟩ := h e he
      exact hw
    intro e he
    obtain ⟨p,hp,hsub,_,hf⟩ := h e he
    exact ⟨p,hp,hsub,hf⟩
  intro p hp
  have hl := (hP.1.proper _ hp).2.1
  rcases hs p hp with hz|⟨hm,hR,hwidth⟩
  · refine ⟨_,Patch.singleton hl trivial trivial,fun e he => ?_⟩
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨hP.2 _ hp,.inl ⟨rfl,hz⟩⟩
  let N := ⌈A*inc s p⌉₊
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  obtain ⟨B,hB,_,he⟩ := equal_patch (hi _ hp) hl hn
    (show 0 < inc s p/N by positivity) (mul_div_cancel₀ _ hn'.ne').symm
  refine ⟨B,hB,fun e h => ?_⟩
  have h1 : R ≤ A*inc s e := by
    rw [he e h,← mul_div_assoc,le_div_iff₀ hn']
    exact (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ A*inc s p)).le hr.le).trans hR
  have h2 : A*inc s e ≤ 1 := by
    rw [he e h,← mul_div_assoc,div_le_iff₀ hn',one_mul]
    exact Nat.le_ceil _
  obtain ⟨hw,hh⟩ := hwidth e (hB.proper e h)
  exact ⟨hw h1,.inr ⟨hh h2,h1,h2⟩⟩

end OracleCount.Penalised.Extreme.Fast.Bias
