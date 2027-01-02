module
public import GridCounts.StableVisitMeetWindow
import Mathlib.Tactic

/-! # Cutting off the two ends with no meetings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Minimize the sum of the two edge indices. Choose a last meeting
strictly later on both paths if possible. This works with many
meetings on one edge and also when the two sections never meet.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a b c d l h r t : ℕ} {R : ℕ → ℕ → Prop}

def visitFree (R : ℕ → ℕ → Prop) (a b c d : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ∀ n, c ≤ n → n < d → ¬ R i n

def visitTrim (R : ℕ → ℕ → Prop) (a b c d l h r t : ℕ) : Prop :=
  a ≤ l ∧ l ≤ h ∧ h ≤ b ∧ c ≤ r ∧ r ≤ t ∧ t ≤ d ∧
    visitFree R a l c r ∧ visitFree R h b t d ∧
    ((h = l ∧ t = r ∧ l = b ∧ r = d) ∨
      (R l r ∧ ((h = l+1 ∧ t = r+1) ∨ (l+1 < h ∧ r+1 < t ∧ R (h-1) (t-1)))))

theorem visit_trim (R : ℕ → ℕ → Prop) (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ l h r t, visitTrim R a b c d l h r t := by
  let P := ((Ico a b) ×ˢ (Ico c d)).filter fun p => R p.1 p.2
  have mem (i n : ℕ) : (i,n) ∈ P ↔ (a ≤ i ∧ i < b) ∧ (c ≤ n ∧ n < d) ∧ R i n := by
    simp only [P,mem_filter,mem_product,mem_Ico,and_assoc]
  rcases P.eq_empty_or_nonempty with he|hp
  · refine ⟨b,b,d,d,hab,le_rfl,le_rfl,hcd,le_rfl,le_rfl,?_,?_,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    · intro i ha hb n hc hd h
      have hm := (mem i n).mpr ⟨⟨ha,hb⟩,⟨hc,hd⟩,h⟩
      simp [he] at hm
    intro i hi hi'
    omega
  obtain ⟨⟨l,r⟩,hl,hl'⟩ := P.exists_min_image (fun p => p.1+p.2) hp
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,hr⟩ := (mem l r).mp hl
  have hf : visitFree R a l c r := by
    intro i hi hi' n hn hn' h
    have hm : l+r ≤ i+n :=
      hl' (i,n) ((mem i n).mpr ⟨⟨hi,hi'.trans hb⟩,⟨hn,hn'.trans hd⟩,h⟩)
    omega
  let Q := P.filter fun p => l < p.1 ∧ r < p.2
  have hQ (i n : ℕ) (hi : l < i) (hi' : i < b) (hn : r < n) (hn' : n < d)
      (h : R i n) : (i,n) ∈ Q :=
    mem_filter.mpr ⟨(mem i n).mpr ⟨⟨ha.trans hi.le,hi'⟩,⟨hc.trans hn.le,hn'⟩,h⟩,hi,hn⟩
  rcases Q.eq_empty_or_nonempty with he|hp
  · refine ⟨l,l+1,r,r+1,ha,Nat.le_succ _,hb,hc,Nat.le_succ _,hd,hf,?_,
      Or.inr ⟨hr,Or.inl ⟨rfl,rfl⟩⟩⟩
    intro i hi hi' n hn hn' h
    have hm := hQ i n hi hi' hn hn' h
    simp [he] at hm
  obtain ⟨⟨z,w⟩,hz,hz'⟩ := Q.exists_max_image (fun p => p.1+p.2) hp
  obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨⟨_,hz⟩,⟨_,hw⟩,hm'⟩ := (mem z w).mp hm
  refine ⟨l,z+1,r,w+1,ha,by omega,hz,hc,by omega,hw,hf,?_,
    Or.inr ⟨hr,Or.inr ⟨by omega,by omega,by simpa using hm'⟩⟩⟩
  intro i hi hi' n hn hn' h
  have ht : i+n ≤ z+w := hz' (i,n) (hQ i n (by omega) hi' (by omega) hn' h)
  omega

end OracleCount.GridCone
