module

public import HaarRisk.KnotRefitCount
import Mathlib.Tactic

/-! # The two width penalties

See oracle/notes/knot-noise.md, "Unequal widths and spare length".
Use a single success count for a neighbourhood of the reference scale.
Both inequalities retain the global score deficit with coefficient one. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free.Refit
open Finset Set

variable {d z w L δ p c : ℝ} {n : ℕ} {Y : ℝ → ℝ} {B : Bins}

def band (d : ℝ) := Ioo (49*d/50) (51*d/50)
def weight (d : ℝ) := max (26*d^2) (max (2400000/d^2) 3000)
def cost (z w : ℝ) := (w-z)^2*(w+2*z)/12
def excess (z : ℝ) (B : Bins) := ∑ e ∈ B, cost z (e.2-e.1)
def bias (B : Bins) := ∑ e ∈ B, (e.2-e.1)^3/12

theorem excess_eq (hB : Valid δ L B) (hL : 0 ≤ L) (z : ℝ) :
    excess z B = bias B + B.card*z^3/6 - L*z^2/4 := by
  have ht : (∑ e ∈ B, (e.2-e.1)) = L := by simpa using telescope hB.1 hL id
  calc
    _ = ∑ e ∈ B, ((e.2-e.1)^3/12 + z^3/6 - (e.2-e.1)*(z^2/4)) := by
      apply sum_congr rfl
      intro e _
      unfold cost
      ring
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,← sum_mul,ht,sum_const,nsmul_eq_mul,bias]
      ring

theorem weight_pos (d : ℝ) : 0 < weight d :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 3000) (le_max_of_le_right (le_max_right ..))

private theorem width_cost (hd : 0 < d) (hz : z ∈ band d) (hw : 0 ≤ w)
    (hi : ¬ Regular d w) : w+52*d ≤ weight d * cost z w := by
  obtain ⟨hz1,hz2⟩ := hz
  have hs : (d/50)^2 ≤ (w-z)^2 := by
    rw [← sq_abs (w-z)]
    apply pow_le_pow_left₀ (by positivity) _ 2
    unfold Regular at hi
    rw [not_and_or] at hi
    rcases hi with hi|hi
    · linarith [neg_le_abs (w-z)]
    · linarith [le_abs_self (w-z)]
  have hz' : 0 < z := by linarith
  have hc : d^2*(w+2*z)/30000 ≤ cost z w := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ w+2*z by positivity)]
  have hf : 2400000/d^2 ≤ weight d := le_max_of_le_right (le_max_left ..)
  refine le_trans ?_ (mul_le_mul hf hc (by positivity) (weight_pos d).le)
  field_simp
  linarith

private theorem spare_cost (hd : 0 < d) (hz : z ∈ band d) (hw : z ≤ w)
    (hi : ¬ Regular d w) : w+52*d ≤ weight d * (w-z) := by
  obtain ⟨hz1,hz2⟩ := hz
  have hi' : 26*d/25 < w := lt_of_not_ge (fun h => hi ⟨by linarith,h⟩)
  have hf : 3000 ≤ weight d := le_max_of_le_right (le_max_right ..)
  linarith only [mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hw),hi',hz2,hd]

def Holds (K : Set ℝ) (L c : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∀ (δ p : ℝ) (B : Bins), 0 < δ → 0 ≤ p → Valid δ L B →
    (∀ z ∈ K, c*L ≤ deficit Y δ L p B + excess z B) ∧
    (δ ∈ K → c*L ≤ deficit Y δ L p B + (L-B.card*δ))

theorem holds_band (hd : 0 < d) (hc : Continuous Y) (hn : (n:ℝ)*(26*d) ≤ L)
    (S : Finset (Fin n)) (hs : ∀ j ∈ S, Success Y ((j:ℝ)*(26*d)) d 12)
    (hsize : weight d * (c*L) ≤ S.card*(26*d)) : Holds (band d) L c Y := by
  intro δ p B hδ hp hB
  have hL : 0 ≤ L := le_trans (by positivity) hn
  have hi := mul_le_mul_of_nonneg_right (show 26*d^2 ≤ weight d from le_max_left ..)
    (deficit_nonneg hδ hL hp hc hB)
  have hw := weight_pos d
  constructor
  · intro z hz
    have hz' : 0 < z := lt_trans (by positivity) (show 49*d/50 < z from hz.1)
    have H := count hd hδ hp hc hB hn S hs (fun w => weight d * cost z w)
      (fun w h => by have := hδ.trans_le h; unfold cost; positivity)
      (fun w h => width_cost hd hz (hδ.le.trans h))
    rw [← mul_sum] at H
    apply le_of_mul_le_mul_left _ hw
    unfold excess
    linarith only [hsize,H,hi]
  · intro hz
    have H := count hd hδ hp hc hB hn S hs (fun w => weight d * (w-δ))
      (fun _ h => mul_nonneg hw.le (sub_nonneg.mpr h)) (fun _ h => spare_cost hd hz h)
    have ht : (∑ e ∈ B, (e.2-e.1)) = L := by simpa using telescope hB.1 hL id
    rw [← mul_sum,sum_sub_distrib,ht,sum_const,nsmul_eq_mul] at H
    apply le_of_mul_le_mul_left _ hw
    linarith only [hsize,H,hi]

/-- At the mean width the same polynomial measures the Jensen gap. -/
theorem jensen_eq (hB : Valid δ L B) (hL : 0 < L) :
    excess (L/B.card) B = bias B - L*(L/B.card)^2/12 := by
  obtain ⟨e,he,_⟩ := hB.1.covers 0 ⟨le_rfl,hL⟩
  have hm : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨e,he⟩)
  rw [excess_eq hB hL.le]
  field_simp
  ring

/-- At the regular optimum the same polynomial measures the refitting gap. -/
theorem refit_eq (hd : 0 < d) (hd3 : d^3 = 6) (hB : Valid δ L B) (hL : 0 ≤ L) :
    excess d B = bias B + B.card - 3/(2*d)*L := by
  rw [excess_eq hB hL,hd3]
  field_simp
  linarith only [congrArg (fun t : ℝ => L*t) hd3]

end OracleCount.Knot.Free.Refit
