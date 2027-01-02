module

public import PseudoRegular.PairStrip
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular


variable {Z : Set ℝ} {x y z d c : ℝ} {n : ℕ}

theorem ThinStride.one_or_two (hz : NoFour Z) (h : ThinStride true Z x y d)
    (hl : x < y) : y = x+d ∨ (y = x+2*d ∧ x+d ∈ Z) := by
  have hd : 0 < d := by
    refine lt_of_le_of_ne h.nonneg fun he => ?_
    subst d
    have hm (t : ℝ) (ha : x < t) (hb : t < y) : t ∈ Z := by
      obtain ⟨u,hu,h1,h2⟩ := h.dense t ha hb
      rwa [show t = u by linarith]
    exact hz x ((y-x)/4) (by linarith) h.left (hm _ (by linarith) (by linarith))
      (hm _ (by linarith) (by linarith)) (hm _ (by linarith) (by linarith))
  rcases h.bound.eq_or_lt with h1|h1
  · exact Or.inl h1.symm
  have hv : x+d ∈ Z := by simpa using
    (h.next 0 (by simpa using hl)).1
  have hw : x+2*d ∈ Z ∧ x+2*d ≤ y := by
    simpa [one_add_one_eq_two] using h.next 1 (by simpa using h1)
  refine Or.inr ⟨?_,hv⟩
  by_contra hn
  have h2 := lt_of_le_of_ne hw.2 (Ne.symm hn)
  apply hz x d hd h.left hv hw.1
  convert (h.next 2 (by norm_num; exact h2)).1 using 1
  push_cast
  ring

def StripRemainder (Z : Set ℝ) (n : ℕ) (x y c : ℝ) : Prop :=
  (x = y ∧ c = 0) ∨ ∃ z m, x < z ∧ z ∈ Z ∧ m+1 ≤ n ∧
    ThinTrace true Z m z y (c - (z-x)^3/12)

/-- Group all initial two-bin runs up to the first single bin.
Discard collapsed runs and retain the original price as an upper bound. -/
theorem ThinTrace.strip (hz : NoFour Z) (hx : x ∈ Z) (h : ThinTrace true Z n x y c) :
    ∃ (k : ℕ) (u : Fin (k+1) → ℝ), k ≤ n ∧ PairStrip Z u ∧ u 0 = x ∧
      StripRemainder Z (n-k) (u (Fin.last k)) y (c - stripCost u) := by
  have base {x : ℝ} (hx : x ∈ Z) : PairStrip Z (fun _ : Fin (0+1) => x) :=
    ⟨fun i => Fin.elim0 i,fun _ => hx,fun i => Fin.elim0 i⟩
  induction n generalizing x c with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,_,le_rfl,base hx,rfl,Or.inl ⟨rfl,by simp [stripCost]⟩⟩
  | succ n ih =>
    obtain ⟨z,d,hs,ht⟩ := h
    rcases hs.le.eq_or_lt with rfl|hl
    · simp only [sub_self,zero_mul,zero_div,sub_zero] at ht
      obtain ⟨k,u,hk,hu,he,hg⟩ := ih hx ht
      refine ⟨k,u,by omega,hu,he,?_⟩
      rcases hg with h|⟨t,m,ht,hm,h1,h2⟩
      · exact Or.inl h
      exact Or.inr ⟨t,m,ht,hm,by omega,h2⟩
    rcases hs.one_or_two hz hl with he|⟨he,hm⟩
    · refine ⟨0,_,Nat.zero_le _,base hx,rfl,Or.inr ⟨z,n,hl,hs.right,by omega,?_⟩⟩
      simp only [stripCost,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
      convert ht using 1
      rw [he]
      ring

    obtain ⟨k,u,hk,hu,hu0,hg⟩ := ih hs.right ht
    let v := Fin.cons (α := fun _ => ℝ) x u
    have hv : PairStrip Z v :=
      hu.cons hx (hu0.symm ▸ hl) (by rwa [hu0,show (x+z)/2=x+d by linarith])
    refine ⟨k+1,v,by omega,hv,by simp [v],?_⟩
    have hc : stripCost v = (z-x)^3/48 + stripCost u := by
      rw [stripCost_tail]
      simp [v,hu0]
    rw [hc,Nat.add_sub_add_right]
    have hvlast : v (Fin.last (k+1)) = u (Fin.last k) :=
      Fin.cons_succ (α := fun _ => ℝ) x u (Fin.last k)
    rw [hvlast,show c - ((z-x)^3/48 + stripCost u) =
        c - (z-x)*d^2/12 - stripCost u by rw [he]; ring]
    exact hg

end OracleCount.PseudoRegular
