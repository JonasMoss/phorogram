module
public import GridCounts.StableRunEdge
public import GridCounts.TieMinimum
import Mathlib.Tactic

/-! # Slopes inside an unprofitable refinement

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. When no single insertion pays, the excess over the
coarse edge controls the squared difference between each absolute
slope relative to the chord and the corresponding parabola slope.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset

variable {W : ℝ → ℝ} {a b u : ℝ} {y : ℕ → ℝ} {i j k : ℕ}

theorem run_slope_energy (hij : i ≤ j) (hinc : ∀ n ∈ Ico i j, y n < y (n+1))
    (hi : y i = a) (hj : y j = b) (hab : a < b)
    (hs : ∀ n ∈ Icc i j, 0 ≤ splitSurplus W a b (y n)) :
    (∑ n ∈ Ico i j, (y (n+1)-y n) *
      (|edgeSlope W (y n) (y (n+1)) - edgeSlope W a b| - |(a+b-y n-y (n+1))/2|)^2) ≤
      pathCost (fee W id 0) y i j - fee W id 0 a b := by
  have he (n) (hn : n ∈ Ico i j) :
      (y (n+1)-y n) *
        (|edgeSlope W (y n) (y (n+1)) - edgeSlope W a b| - |(a+b-y n-y (n+1))/2|)^2 ≤
        fee W id 0 (y n) (y (n+1)) -
          (splitPotential W a b (y (n+1)) - splitPotential W a b (y n)) := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
    refine le_trans ?_ (run_edge W a b (hinc n hn))
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hinc n hn).le)
    exact (le_add_of_nonneg_right (hs _ (mem_Icc.mpr ⟨h₁,h₂.le⟩))).trans
      (le_add_of_nonneg_right (hs _ (mem_Icc.mpr ⟨by omega,h₂⟩)))
  have h := sum_le_sum he
  rw [sum_sub_distrib,sum_Ico_sub (fun n => splitPotential W a b (y n)) hij,hj,hi,
    splitPotential_ends W hab] at h
  exact h

theorem run_slope_sharp (hij : i ≤ j) (hinc : ∀ n ∈ Ico i j, y n < y (n+1))
    (hi : y i = a) (hj : y j = b) (hab : a < b)
    (hs : ∀ n ∈ Icc i j, 0 ≤ splitSurplus W a b (y n))
    (hk : k ∈ Ico i j) (hu : 0 < u) (hw : u ≤ y (k+1)-y k) :
    abs (|edgeSlope W (y k) (y (k+1)) - edgeSlope W a b| - |(a+b-y k-y (k+1))/2|) ≤
      √((pathCost (fee W id 0) y i j - fee W id 0 a b)/u) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ hu,mul_comm]
  refine (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans ?_
  refine le_trans ?_ (run_slope_energy hij hinc hi hj hab hs)
  refine single_le_sum (f := fun n => (y (n+1)-y n) *
    (|edgeSlope W (y n) (y (n+1)) - edgeSlope W a b| - |(a+b-y n-y (n+1))/2|)^2) ?_ hk
  exact fun n hn => mul_nonneg (sub_nonneg.mpr (hinc n hn).le) (sq_nonneg _)

theorem run_slope (hij : i ≤ j) (hinc : ∀ n ∈ Ico i j, y n < y (n+1))
    (hi : y i = a) (hj : y j = b) (hab : a < b)
    (hs : ∀ n ∈ Icc i j, 0 ≤ splitSurplus W a b (y n))
    (hk : k ∈ Ico i j) (hu : 0 < u) (hw : u ≤ y (k+1)-y k) :
    |edgeSlope W (y k) (y (k+1)) - edgeSlope W a b| ≤
      (b-a)/2 + √((pathCost (fee W id 0) y i j - fee W id 0 a b)/u) := by
  have mono (c d : ℕ) (hc : i ≤ c) (hcd : c ≤ d) (hd : d ≤ j) : y c ≤ y d := by
    rw [← sub_nonneg,← sum_Ico_sub y hcd]
    apply sum_nonneg
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
    exact sub_nonneg.mpr (hinc n (mem_Ico.mpr ⟨hc.trans h₁,h₂.trans_le hd⟩)).le
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  have hl := hi.symm.le.trans (mono i k le_rfl h₁ h₂.le)
  have hr := (mono (k+1) j (by omega) h₂ le_rfl).trans hj.le
  have hm : |(a+b-y k-y (k+1))/2| ≤ (b-a)/2 := by
    rw [abs_le]
    constructor <;> linarith only [hl,hr,hinc k hk]
  linarith only [hm,(abs_le.mp (run_slope_sharp hij hinc hi hj hab hs hk hu hw)).2]

theorem Route.run_slope {S : Set ℝ} {l r γ : ℝ} {m : ℕ} (hy : Route S l r y m)
    (hu : 0 < u) (hw : ∀ n < m, u ≤ y (n+1)-y n)
    (hk : k ∈ Ico i j) (hj : j ≤ m)
    (hs : ∀ n ∈ Icc i j, 0 ≤ splitSurplus W (y i) (y j) (y n))
    (hcost : pathCost (fee W id 0) y i j - fee W id 0 (y i) (y j) ≤ γ) :
    |edgeSlope W (y k) (y (k+1)) - edgeSlope W (y i) (y j)| ≤
      (y j-y i)/2 + √(γ/u) := by
  have hij := (mem_Ico.mp hk).1.trans_lt (mem_Ico.mp hk).2
  have hinc (n) (hn : n ∈ Ico i j) := hy.inc n ((mem_Ico.mp hn).2.trans_le hj)
  exact (GridCone.run_slope hij.le hinc rfl rfl (hy.mono (hij.le.trans hj) hj hij)
    hs hk hu (hw _ ((mem_Ico.mp hk).2.trans_le hj))).trans (add_le_add_right
      (sqrt_le_sqrt (div_le_div_of_nonneg_right hcost hu.le)) _)

end OracleCount.GridCone
