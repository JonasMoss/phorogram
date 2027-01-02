module
public import GridCounts.StableThinTurn
import Mathlib.Tactic

/-! # A lower bound on each turn in a refinement

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Suppose no single split of a coarse edge is profitable. The refinement
excess then bounds the energy of the surplus above the two break-even
parabolas. The two incident surplus slopes bound the shortfall of
a turn from half the sum of its incident widths.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r γ u : ℝ} {W : ℝ → ℝ} {y : ℕ → ℝ} {m c d i : ℕ}

theorem Route.run_surplus_slope (hy : Route S l r y m) (hu : 0 < u)
    (hw : ∀ n < m, u ≤ y (n+1)-y n) (hi : i ∈ Finset.Ico c d) (hd : d ≤ m)
    (he : ∀ n ∈ Finset.Icc c d, 0 ≤ splitSurplus W (y c) (y d) (y n)) (hg : 0 ≤ γ)
    (hcost : pathCost (fee W id 0) y c d - fee W id 0 (y c) (y d) ≤ γ) :
    |(splitSurplus W (y c) (y d) (y (i+1)) - splitSurplus W (y c) (y d) (y i)) /
      (y (i+1)-y i)| ≤ √(γ/u) := by
  let e (n : ℕ) := splitSurplus W (y c) (y d) (y n)
  have hcd := (Finset.mem_Ico.mp hi).1.trans_lt (Finset.mem_Ico.mp hi).2
  have hinc (n) (hn : n ∈ Finset.Ico c d) := hy.inc n ((Finset.mem_Ico.mp hn).2.trans_le hd)
  have h₁ (n) (hn : n ∈ Finset.Ico c d) :
      0 ≤ (y (n+1)-y n)*(e n+e (n+1)) := by
    obtain ⟨hcn,hnd⟩ := Finset.mem_Ico.mp hn
    exact mul_nonneg (sub_nonneg.mpr (hinc n hn).le)
      (add_nonneg (he n (Finset.mem_Icc.mpr ⟨hcn,hnd.le⟩))
        (he (n+1) (Finset.mem_Icc.mpr ⟨by omega,hnd⟩)))
  have h₂ : (e (i+1)-e i)^2/(y (i+1)-y i) ≤ γ := by
    refine le_trans ?_ ((splitSurplus_path hcd.le W hinc rfl rfl
      (hy.mono (hcd.le.trans hd) hd hcd)).trans hcost)
    refine (le_add_of_nonneg_left (h₁ i hi)).trans (Finset.single_le_sum
      (f := fun k => (y (k+1)-y k)*(e k+e (k+1)) + (e (k+1)-e k)^2/(y (k+1)-y k)) ?_ hi)
    exact fun n hn => add_nonneg (h₁ n hn)
      (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hinc n hn).le))
  have h₃ := hw i ((Finset.mem_Ico.mp hi).2.trans_le hd)
  apply le_sqrt_of_sq_le
  rw [sq_abs,div_pow,sq (y (i+1)-y i),div_mul_eq_div_div]
  exact (div_le_div_of_nonneg_right h₂ (hu.trans_le h₃).le).trans
    (div_le_div_of_nonneg_left hg hu h₃)

theorem Route.run_turn (hy : Route S l r y m) (hu : 0 < u)
    (hw : ∀ n < m, u ≤ y (n+1)-y n) (hc : c ≤ i) (hi : i+2 ≤ d) (hd : d ≤ m)
    (he : ∀ n ∈ Finset.Icc c d, 0 ≤ splitSurplus W (y c) (y d) (y n)) (hg : 0 ≤ γ)
    (hcost : pathCost (fee W id 0) y c d - fee W id 0 (y c) (y d) ≤ γ) :
    (y (i+2)-y i)/2 ≤ |edgeTurn W (y i) (y (i+1)) (y (i+2))| + 2*√(γ/u) := by
  have h₁ := hy.run_surplus_slope hu hw (Finset.mem_Ico.mpr ⟨hc,by omega⟩) hd he hg hcost
  have h₂ := hy.run_surplus_slope hu hw (i := i+1)
    (Finset.mem_Ico.mpr ⟨by omega,hi⟩) hd he hg hcost
  rw [← abs_neg,← neg_div,neg_sub] at h₁
  rw [← sub_le_iff_le_add']
  refine (thin_div (W := W) (a := y c) (b := y d) (hy.inc i (by omega)) (hy.inc (i+1) (by omega))
    (by ring_nf; exact le_rfl)).trans ?_
  rw [two_mul]
  exact add_le_add (le_trans (le_abs_self _) h₁) (le_trans (le_abs_self _) h₂)

end OracleCount.GridCone
