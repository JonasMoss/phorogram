module
public import GridCounts.StableTollReach
public import GridCounts.StableTollMiddleRate
public import GridCounts.StableTollMaximal
import Mathlib.Tactic

/-! # Stretching the exclusion backwards by any prescribed factor

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A maximal inequality eliminates starts where an earlier restart could
account for a significant part of the savings.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}
variable {p s : ℕ} {y : ℕ → ℝ}
variable {F : ℝ → ℝ → ℝ} {k : ℕ}
variable {ρ : ℝ} {M : ℕ}

/-- Retain a bound on all intervals containing the start. The integer M
specifies how far to go back in units of the remaining knot count plus K. -/
structure tollBack (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K i b M : ℕ)
    (v C D ρ : ℝ) : Prop extends tollRun S W x j K i b v C D ρ where
  outside : i ∉ tollMaximal S W x j v (C/(32*(M+1:ℝ)))

theorem tollBack.reach_left (h : tollBack S W x j K i b M v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) :
    tollReach S W x j (i-M*(b-i+K)) i b v (C/32*(↑(b-i)+K)) := by
  let a := i-M*(b-i+K)
  have ha : a ≤ i := Nat.sub_le ..
  have hib := h.next
  apply h.earlier hx hs hC ha
  refine (tollMaximal.outside h.outside ha hib h.peak.2.1).trans ?_
  have hlen : b-a ≤ (M+1)*(b-i+K) := by
    rw [Nat.succ_mul]
    unfold a
    omega
  have h₁ : (↑(b-a):ℝ) ≤ (M+1:ℝ)*(↑(b-i)+K) := by exact_mod_cast hlen
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C/(32*(M+1:ℝ)))).trans_eq ?_
  field_simp

theorem tollBack.room (h : tollBack S W x j K i b M v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) :
    M*(b-i+K) < i := by
  have h₁ := (h.reach_left hx hs hC).start hx hs
  omega

def tollBacks (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K M : ℕ)
    (v C D ρ H Z : ℝ) :=
  ∃ I : Finset ℕ, H < (I.card:ℝ) ∧ ∀ i ∈ I, ∃ b,
    tollBack S W x j K i b M v C D ρ ∧ (↑(b-i):ℝ)+K < Z

theorem tollMiddle.backs {Z : ℝ} (h : tollMiddle S W x j K v C D ρ (H+H) Z)
    (hm : ((tollMaximal S W x j v (C/(32*(M+1:ℝ)))).card:ℝ) ≤ H) :
    tollBacks S W x j K M v C D ρ H Z := by
  obtain ⟨I,hI,hi⟩ := h
  let J := tollMaximal S W x j v (C/(32*(M+1:ℝ)))
  refine ⟨I \ J,?_,?_⟩
  · have hsub : I ⊆ (I \ J) ∪ J :=
      fun a ha => mem_union.mpr (or_iff_not_imp_right.mpr fun hn => mem_sdiff.mpr ⟨ha,hn⟩)
    have hsum := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hsum
    change (J.card:ℝ) ≤ H at hm
    linarith only [hsum,hm,hI]
  intro i hi'
  obtain ⟨hi',hn⟩ := mem_sdiff.mp hi'
  obtain ⟨b,hb,hz⟩ := hi i hi'
  exact ⟨b,⟨hb,hn⟩,hz⟩

end OracleCount.GridCone
