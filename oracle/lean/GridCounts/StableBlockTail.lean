module
public import GridCounts.StableBlockMass
import Mathlib.Tactic

/-! # Controlling the positive contact levels simultaneously

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every optimal route supplies witnesses for all its own contact sites.
Markov's inequality on their aggregate count with multiplicity d
therefore gives a single exceptional set for all optimal routes.
-/

open Finset MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.BlockSpec
open OracleCount.Penalised.Local

theorem levels_tail {P : BlockSpec} {k : ℕ} {b q : ℝ} (hb : 0 < b)
    (h : (P.d:ℝ) * (∑ r ∈ range P.B, P.mass k (r+1) P.H) ≤ q*b) :
    ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
      Route (latticeSites 0 P.u) 0 (P.u*k) x j →
      BestPath (latticeSites 0 P.u) (fee (linePath p) id 0) x j →
      (∑ r ∈ range P.B, ((P.level (linePath p) x j (r+1)).card:ℝ)) ≤ b := by
  let N r p := ((activeSites k P.hu (P.event k (r+1) P.H) p).card:ℝ)
  let F p := (P.d:ℝ) * ∑ r ∈ range P.B, N r p
  have hi (r) (_ : r ∈ range P.B) : Integrable (N r) lineLaw :=
    (P.mass_integral k (r+1) P.H).1
  have hn (p) : 0 ≤ F p :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  refine ⟨{p | b ≤ F p},?_,?_⟩
  · refine le_of_mul_le_mul_left ?_ hb
    refine (mul_meas_ge_le_integral_of_nonneg (.of_forall hn)
      ((integrable_finsetSum _ hi).const_mul _) b).trans ?_
    rw [integral_const_mul,integral_finsetSum _ hi,mul_comm b]
    exact (congrArg ((P.d:ℝ) * ·) (sum_congr rfl fun r _ =>
      (P.mass_integral k (r+1) P.H).2)).trans_le h
  intro p hp x j hx hbest
  refine le_trans ?_ (not_le.mp hp).le
  unfold F
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  have hs := (level_le hx (linePath p) r).trans (Nat.mul_le_mul_left _
    (card_le_card (P.sites_subset_active hx hbest (r+1) P.H)))
  unfold N
  exact_mod_cast hs

end OracleCount.GridCone.BlockSpec
