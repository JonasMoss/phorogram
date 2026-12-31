module
public import GridCounts.StableTollSlideSum
public import GridCounts.StableSigned
import Mathlib.Tactic

/-! # Terminal savings at a small signed price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both the reference count and the signed count are bounded by the count
at normalized price minus one.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

theorem Route.toll_gain_bound {u t B β : ℝ} {k : ℕ} {p : Path × Path}
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (hu : 0 < u) (hk : 0 < k) (ht : t = (1/u)^((1:ℝ)/5))
    (hβ : |β| < 1) (hn : (lineBins k u (-1) p:ℝ) ≤ B*t) :
    tollGain (latticeSites 0 u) 0 x (fee (linePath p) id (linePrice u β)) j ≤ B*|β| *u := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have h₀ : BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u 0)) x j := by
    simpa only [linePrice,zero_mul] using ox
  have hj := (signed_cost hk hu ht hβ (show |(0:ℝ)| ≤ |β| by simp) hn hx h₀).1
  obtain ⟨y,hl,hr,oy⟩ := lineBins_attained hk hu β p
  have hy := oy.route hl hr
  have hm := (signed_cost hk hu ht hβ le_rfl hn hy oy).1
  have hc := ox.best y _ (hl.trans hx.left.symm) (hr.trans hx.right.symm) oy.mem oy.inc
  have hd : |(j:ℝ) - lineBins k u β p| ≤ B*t :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans hj,
      (sub_le_self _ (Nat.cast_nonneg _)).trans hm⟩
  have he : ((j:ℝ)-lineBins k u β p)*linePrice u β ≤ B*|β| *u := by
    unfold linePrice
    rw [← mul_assoc]
    have h₁ := (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right hd (abs_nonneg β)))
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (u^3)^((2:ℝ)/5))).trans_eq ?_
    rw [show B*t*|β| *(u^3)^((2:ℝ)/5) = B*|β| *(t*(u^3)^((2:ℝ)/5)) by ring,(jump_units hu ht).2.1]
  rw [tollGain,hx.right,← hy.optimum_cost hs oy,fee_path_price,fee_path_price _ _ (linePrice u β)]
  linarith only [he,hc]

end OracleCount.GridCone
