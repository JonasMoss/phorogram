module
public import GridCounts.JumpTruncate
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Controlling all small signed prices by one negative price

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
At a strict price increase all optimal counts decrease weakly.
The same count bound applies to both a signed optimizer and its
zero-price competitor, so it also bounds the zero-price excess.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

variable {u t K h β : ℝ} {k j : ℕ} {p : Path × Path} {x : ℕ → ℝ}

private theorem signed_count (hk : 0 < k) (hu : 0 < u) (hβ : -1 < β)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hb : BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j) :
    j ≤ lineBins k u (-1) p := by
  obtain ⟨z,h₀,h₁,hz⟩ := lineBins_attained hk hu (-1) p
  exact hz.count_antitone hb (h₀.trans hx.left.symm) (h₁.trans hx.right.symm)
    (mul_lt_mul_of_pos_right hβ (by positivity))

theorem signed_cost (hk : 0 < k) (hu : 0 < u) (ht : t = (1/u)^((1:ℝ)/5))
    (hh : h < 1) (hβ : |β| ≤ h) (hn : (lineBins k u (-1) p : ℝ) ≤ K*t)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hb : BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j) :
    (j:ℝ) ≤ K*t ∧ turnNear (latticeSites 0 u) 0 (u*k) (K*h*u) (linePath p) x j := by
  have hj := (Nat.cast_le.mpr (signed_count hk hu
    (lt_of_lt_of_le (neg_lt_neg hh) (abs_le.mp hβ).1) hx hb)).trans hn
  refine ⟨hj,hx,?_⟩
  obtain ⟨y,h₀,h₁,hy⟩ := lineBins_attained hk hu 0 p
  have hm := (Nat.cast_le.mpr (signed_count hk hu (by norm_num : (-1:ℝ) < 0)
    (hy.route h₀ h₁) hy)).trans hn
  have hcost := hb.best y _ (h₀.trans hx.left.symm) (h₁.trans hx.right.symm) hy.mem hy.inc
  rw [fee_path_price,fee_path_price _ _ (linePrice u β)] at hcost
  have hmin := hx.minimum (P := fun _ _ => True) trivial
    (sampleSites_finite _ _ _ hu) (fee (linePath p) id 0)
  obtain ⟨z,m,hz,_,he⟩ := mem_routeCosts.mp hmin.1
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hy
  have hyz := hy.best z m (hz.left.trans h₀.symm) (hz.right.trans h₁.symm) hz.mem hz.inc
  rw [he] at hyz
  have hd : |(lineBins k u 0 p:ℝ)-j| ≤ K*t :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans hm,
      (sub_le_self _ (Nat.cast_nonneg _)).trans hj⟩
  have hc : ((lineBins k u 0 p:ℝ)-j)*linePrice u β ≤ K*h*u := by
    unfold linePrice
    rw [← mul_assoc]
    have h₁ := (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul hd hβ (abs_nonneg _) ((abs_nonneg _).trans hd)))
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (u^3)^((2:ℝ)/5))).trans_eq ?_
    rw [show K*t*h*(u^3)^((2:ℝ)/5) = K*h*(t*(u^3)^((2:ℝ)/5)) by ring,(jump_units hu ht).2.1]
  linarith only [hcost,hyz,hc]

end OracleCount.GridCone
