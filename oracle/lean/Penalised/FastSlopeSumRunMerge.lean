module
public import Penalised.FastSlopeSumSandwich
import Mathlib.Tactic

/-! Merging a short run inside a tilted tile. See oracle/notes/critical-geometry.md,
Local shape on a slope, and oracle/notes/response-profile.md, Count tests and
the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunMerge
open Real ShapeReplace SlopeSumMarked SlopeSumTrial

variable {n j m : ℕ} {Y : Fin n → ℝ} {H : ℝ × ℝ → ℝ} {B : Bins}
  {w x y a b c d e v M α K p s t : ℝ}

private def Run (w x y α p v : ℝ) (Y : Fin n → ℝ) (B : Bins)
    (a b : ℝ) (m : ℕ) (s : ℝ) :=
  x ≤ a ∧ b ≤ y ∧ a < b ∧ w ≤ b-a ∧ ∃ D ⊆ B, Piece a b D ∧ D.card = m ∧
    ∑ e ∈ D, ShapeMerge.cost α p v Y e.1 e.2 = s

private theorem single (ht : Trial w x y 1 (marked α p Y H) B) (v : ℝ) (ha : (a,b) ∈ B) :
    Run w x y α p v Y B a b 1 (ShapeMerge.cost α p v Y a b) := by
  obtain ⟨hl,hab,hr⟩ := ht.feasible.1.proper _ ha
  exact ⟨hl,hr,hab,ht.feasible.2 _ ha,{(a,b)},Finset.singleton_subset_iff.mpr ha,
    Patch.singleton hab trivial trivial,Finset.card_singleton _,Finset.sum_singleton ..⟩

private theorem Run.append (h : Run w x y α p v Y B a b m s)
    (g : Run w x y α p v Y B b c j t) : Run w x y α p v Y B a c (m+j) (s+t) := by
  obtain ⟨hl,_,hab,hw,D,hd,hD,hm,rfl⟩ := h
  obtain ⟨_,hr,hbc,_,F,hf,hF,hj,rfl⟩ := g
  have hdis := hD.disjoint hF
  exact ⟨hl,hr,hab.trans hbc,hw.trans (sub_le_sub hbc.le le_rfl),D ∪ F,
    Finset.union_subset hd hf,hD.append hF hab.le hbc.le,
    by rw [Finset.card_union_of_disjoint hdis,hm,hj],Finset.sum_union hdis⟩

private theorem Run.merge (h : Run w x y α p v Y B a b m s)
    (ht : Trial w x y 1 (marked α p Y H) B) (hw : 0 < w) (hv : 0 < v)
    (hM : 1/v^α ≤ M) (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K) (hm : m ≤ 4) :
    ShapeMerge.cost α p v Y a b + ((m:ℝ)-1)*p ≤ s + (9*K+1)*M := by
  obtain ⟨hl,hr,hab,hwidth,D,hd,hD,hcard,hsum⟩ := h
  have hc := SlopeSumTriplet.replacement ht hd hD hl hr hab hcard hv hM hK (j := 1)
    (by omega) (Feasible.singleton hw hwidth) (Finset.card_singleton _)
    (fun e _ => hmark e) (fun e _ => hmark e)
  rw [Finset.sum_singleton,hsum,Nat.cast_one] at hc
  have hM' : 0 ≤ M := le_trans (by positivity) hM
  have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m:ℝ) ≤ 4) (mul_nonneg hK hM')
  linarith only [hc,hmul]

theorem merge_two (ht : Trial w x y 1 (marked α p Y H) B) (hw : 0 < w) (hv : 0 < v)
    (hM : 1/v^α ≤ M) (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K)
    (ha : (a,b) ∈ B) (hb : (b,c) ∈ B) :
    ShapeMerge.cost α p v Y a c + p ≤
      ShapeMerge.cost α p v Y a b + ShapeMerge.cost α p v Y b c + (9*K+1)*M := by
  have h := (single ht v ha).append (single ht v hb)
  convert h.merge ht hw hv hM hK hmark (by decide) using 1
  norm_num

theorem merge_three (ht : Trial w x y 1 (marked α p Y H) B) (hw : 0 < w) (hv : 0 < v)
    (hM : 1/v^α ≤ M) (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K)
    (ha : (a,b) ∈ B) (hb : (b,c) ∈ B) (hc : (c,d) ∈ B) :
    ShapeMerge.cost α p v Y a d + 2*p ≤
      ShapeMerge.cost α p v Y a b + ShapeMerge.cost α p v Y b c + ShapeMerge.cost α p v Y c d + (9*K+1)*M := by
  have h := ((single ht v ha).append (single ht v hb)).append (single ht v hc)
  convert h.merge ht hw hv hM hK hmark (by decide) using 1
  norm_num

theorem merge_four (ht : Trial w x y 1 (marked α p Y H) B) (hw : 0 < w) (hv : 0 < v)
    (hM : 1/v^α ≤ M) (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K)
    (ha : (a,b) ∈ B) (hb : (b,c) ∈ B) (hc : (c,d) ∈ B) (hd : (d,e) ∈ B) :
    ShapeMerge.cost α p v Y a e + 3*p ≤
      ShapeMerge.cost α p v Y a b + ShapeMerge.cost α p v Y b c +
      ShapeMerge.cost α p v Y c d + ShapeMerge.cost α p v Y d e + (9*K+1)*M := by
  have h := ((single ht v ha).append (single ht v hb)).append (single ht v hc)
  convert (h.append (single ht v hd)).merge ht hw hv hM hK hmark (by decide) using 1
  norm_num

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunMerge
