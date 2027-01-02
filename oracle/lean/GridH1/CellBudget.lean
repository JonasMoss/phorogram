module

public import GridH1.ZeroNoise
public import GridH1.Clock
public import GridH1.FittedTube

/-! # Discarding grid cells with large counts

For small H the disjoint cells cost at most n/H discards. At logarithmic H
or larger, the mass tail rules out every such cell with probability at least
1 − 1/n, provided that the expected count in each grid cell is at most H/16. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

def countDiscard (n : ℕ) (H : ℝ) : ℝ :=
  if 64*(1+log n) ≤ H then 0 else (n:ℝ)/H

private theorem cell_tail_sum {G n : ℕ} (hn : 0 < n) (up : G ≤ n^2) :
    (G:ℝ)*(2*exp (-(2*(2*(1+log n))))) ≤ 1/n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (G:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast up
  have e : exp (2*(2*(1+log n))) = exp 4 * (n:ℝ)^4 := by
    rw [show 2*(2*(1+log n)) = 4 + log ((n:ℝ)^4) by rw [log_pow]; push_cast; ring,
      exp_add, exp_log (by positivity)]
  rw [exp_neg, e, ← one_div, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 2 ≤ exp 4 := by linarith [add_one_le_exp 4]
  calc _ ≤ (n:ℝ)^2*(2*1)*n := by gcongr
    _ = 1*(2*(n:ℝ)^3) := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem cell_count_le {p L H u : ℝ} (hp : 0 ≤ p) (hL : 0 < L)
    (small : 16*p ≤ H) (large : 64*L ≤ H)
    (err : u^2 ≤ 9*(2*L)*(p+2*L)) : u+p ≤ H := by
  have hH : 0 < H := by linarith
  have hx : 2*L ≤ H/32 := by linarith
  have hu : u^2 ≤ (H/2)^2 := by
    calc u^2 ≤ 9*(2*L)*(p+2*L) := err
      _ ≤ 9*(H/32)*(H/16+H/32) := by gcongr; linarith
      _ ≤ _ := by nlinarith [sq_nonneg H]
  have := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hu
  linarith

variable {f g : ℝ → ℝ} {lam M H : ℝ} {n G : ℕ}

/-- Outside one exceptional event the deterministic discard budget suffices,
or every short interval in probability time already has count at most H. -/
theorem grid_cell_budget (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hn : 0 < n) (hg : 0 < G) (up : G ≤ n^2) (size : 16*M*((n:ℝ)/G) ≤ H) :
    ∃ A : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real A ≤ 1/n ∧
      ∀ X ∉ A, (n:ℝ)/H ≤ countDiscard n H ∨ (0 ≤ countDiscard n H ∧ ∀ i < G,
        before (times f X) (gridTime f G i+lam/G) - before (times f X) (gridTime f G i) ≤ H) := by
  have := hf.prob
  unfold countDiscard
  split
  case isFalse => exact ⟨∅, by simp, fun _ _ => Or.inl le_rfl⟩
  case isTrue large =>
    let L := 1 + log n
    have hL : 0 < L := by unfold L; linarith [log_natCast_nonneg n]
    let p (i : ℕ) := (n:ℝ)*(gridTime f G (i+1) - gridTime f G i)
    let bad (i : ℕ) : Set (Fin n → ℝ) := {X | 9*(2*L)*(p i + 2*L) <
      (n*massErr f X ((i:ℝ)/G) ((i+1:ℕ)/(G:ℝ)))^2}
    refine ⟨⋃ i ∈ Finset.range G, bad i, ?_, fun X hX => Or.inr ⟨le_rfl, fun i hi => ?_⟩⟩
    · have one (i) (hi : i ∈ Finset.range G) :
          (iidLaw (densLaw f) n).real (bad i) ≤ 2*exp (-(2*(2*L))) :=
        mass_tail hf.toDens hn (by positivity) (grid_le G (Nat.le_succ i))
          ((div_le_one (by positivity)).mpr (by exact_mod_cast Finset.mem_range.mp hi))
          (by positivity)
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum one).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      exact cell_tail_sum hn up
    · have clk := gridClock hf bound hn hg
      have low := clk.low i (i+1) (Nat.le_succ i) hi
      have high := clk.high i (i+1) (Nat.le_succ i) hi
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] at low high
      have gap : gridTime f G i + lam/G ≤ gridTime f G (i+1) := by
        rw [add_comm, ← le_sub_iff_add_le]
        refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) low) (by positivity)
        ring
      have hp : 0 ≤ p i := mul_nonneg (by positivity)
        (sub_nonneg.mpr (clk.mono (Nat.le_succ i)))
      have hs : 16*p i ≤ H := by unfold p; linarith
      have hx : X ∉ bad i := fun h => hX (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, h⟩)
      have hu := cell_count_le hp hL hs large (not_lt.mp hx)
      refine (sub_le_sub_right (before_inc (times f X) gap) _).trans ?_
      unfold gridTime
      rw [before_times hf X hn, before_times hf X hn]
      unfold p gridTime massErr at hu
      rw [sampleMass_eq X (grid_le G (Nat.le_succ i))] at hu
      linarith

end OracleCount.GridH1
