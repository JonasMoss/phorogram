module
public import GridCounts.StableCrossAlgebra
public import GridCounts.StableCrossCost
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Counting turns above the deletion threshold

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Deleting a steep knot saves at least the product of the incident
widths times the excess of the absolute turn over their average.
A shortcut charges this saving to the two original edges. Thus
each edge pays at most twice, even for adjacent steep knots.
-/

open Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def steepKnots (W : ℝ → ℝ) (s d : ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  (Finset.range (m-1)).filter fun i => s ≤ y (i+1)-y i ∧ s ≤ y (i+2)-y (i+1) ∧
    (y (i+2)-y i)/2 + d ≤ |edgeTurn W (y i) (y (i+1)) (y (i+2))|

variable {S : Set ℝ} {l r γ s d : ℝ} {W : ℝ → ℝ} {y : ℕ → ℝ} {m i : ℕ}

private theorem steep_gain {A B v : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hA : s ≤ A) (hB : s ≤ B) (hv : (A+B)/2 + d ≤ v) :
    s^2*d ≤ -splitGain A B v := by
  have ha := hs.trans_le hA
  have hb := hs.trans_le hB
  have h : (A+B)^2/4 + (A+B)*d ≤ v^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hv 2,sq_nonneg d]
  calc
    s^2*d ≤ A*B*d := by rw [sq]; gcongr
    _ ≤ -splitGain A B v := by
      unfold splitGain
      field_simp
      linarith only [h]

private theorem steep_charge (hy : Route S l r y m) (hs : (S ∩ Icc l r).Finite)
    (hs' : 0 < s) (hd : 0 < d) (hi : i ∈ steepKnots W s d y m) :
    s^2*d ≤ edgeExcess S l (fee W id 0) (y i) (y (i+1)) +
      edgeExcess S l (fee W id 0) (y (i+1)) (y (i+2)) := by
  obtain ⟨him,hA,hB,ht⟩ := Finset.mem_filter.mp hi
  have him' := Finset.mem_range.mp him
  have h₁ := hy.inc i (by omega)
  have h₂ := hy.inc (i+1) (by omega)
  have h₃ := edgeExcess_nonneg hs (hy.left ▸ hy.mem 0 (Nat.zero_le _))
    (hy.site (by omega : i ≤ m)) (hy.site (by omega : i+2 ≤ m)) (h₁.trans h₂) (fee W id 0)
  refine (steep_gain hs' hd hA hB (v:=|edgeTurn W (y i) (y (i+1)) (y (i+2))|)
    (by linarith only [ht])).trans ?_
  rw [← fee_splitGain W h₁ h₂]
  unfold edgeExcess at *
  linarith only [h₃]

theorem turnNear.steep (hy : turnNear S l r γ W y m) (hs : (S ∩ Icc l r).Finite)
    (hs' : 0 < s) (hd : 0 < d) : ((steepKnots W s d y m).card : ℝ) * s^2 * d ≤ 2*γ := by
  let I := steepKnots W s d y m
  let f := fun i => edgeExcess S l (fee W id 0) (y i) (y (i+1))
  have h (J : Finset ℕ) (hJ : ∀ i ∈ J, i < m) : ∑ i ∈ J, f i ≤ γ :=
    (hy.1.edgeExcess_bound hs _ hJ).trans (sub_le_iff_le_add'.mpr hy.2)
  have hi (i : ℕ) (h : i ∈ I) : i+2 ≤ m := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    omega
  rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  refine (Finset.sum_le_sum fun i h' => steep_charge hy.1 hs hs' hd h').trans ?_
  rw [Finset.sum_add_distrib,two_mul]
  refine add_le_add (h I (fun i h' => by have := hi i h'; omega)) ?_
  change (∑ i ∈ I, f (Nat.succ i)) ≤ γ
  rw [← Finset.sum_image (f := f) Nat.succ_injective.injOn]
  apply h
  intro i h'
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h'
  exact hi k hk

end OracleCount.GridCone
