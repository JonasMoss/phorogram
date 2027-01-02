module
public import GridCounts.JumpPath
public import GridCounts.JumpMoment
import Mathlib.Tactic

/-! # Truncating large counts in the signed finite window

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
On the truncated event the near-tie tolerance is Khu. A square
moment at the negative price controls the complementary event.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h R K A t : ℝ} {k : ℕ}

theorem jump_units (hu : 0 < u) (hut : t = (1/u)^((1:ℝ)/5)) :
    u*t^5 = 1 ∧ t*(u^3)^((2:ℝ)/5) = u ∧ (u^3)^(-(4:ℝ)/15) = t^4 := by
  rw [hut,one_div,inv_rpow hu.le,← rpow_neg hu.le]
  refine ⟨?_,?_,?_⟩
  · rw [← rpow_mul_natCast hu.le,show -((1:ℝ)/5)*↑(5:ℕ) = -1 by norm_num,
      rpow_neg_one,mul_inv_cancel₀ hu.ne']
  · rw [← rpow_natCast_mul hu.le,← rpow_add hu]
    norm_num
  · rw [← rpow_natCast_mul hu.le,← rpow_mul_natCast hu.le]
    norm_num

theorem jump_truncate (hu : 0 < u) (hut : t = (1/u)^((1:ℝ)/5))
    (hR : 0 < R) (hK : 0 < K) (hA : 0 < A) (hk : 0 < k) (hku : (k:ℝ)*u ≤ 2*R)
    (hh : 0 ≤ h) (p : Path × Path) :
    (lineBins k u (-h) p:ℝ) - lineBins k u h p ≤
      jumpTies k hu (A/t) (K*h*u) p + (8*R/A)*t + (lineBins k u (-h) p:ℝ)^2/(K*t) := by
  have ht : 0 < t := by rw [hut]; positivity
  have hn := jumpTies_nonneg k hu (A/t) (K*h*u) p
  by_cases hc : (lineBins k u (-h) p:ℝ) ≤ K*t
  · obtain ⟨x,hxl,hxr,hx⟩ := lineBins_attained hk hu (-h) p
    obtain ⟨y,hyl,hyr,hy⟩ := lineBins_attained hk hu h p
    rw [show linePrice u (-h) = -linePrice u h by simp [linePrice]] at hx
    have hp : 0 ≤ linePrice u h := by unfold linePrice; positivity
    have he : (lineBins k u (-h) p:ℝ) * linePrice u h ≤ K*h*u := by
      refine (mul_le_mul_of_nonneg_right hc hp).trans_eq ?_
      unfold linePrice
      conv => rhs; rw [← (jump_units hu hut).2.1]
      ring
    have hb := jump_path (sampleSites_finite 0 0 (u*k) hu) hp he hx hy hxl hxr hyl hyr
      (div_pos hA ht)
    refine (le_abs_self _).trans (hb.trans (le_add_of_le_of_nonneg (add_le_add le_rfl ?_)
      (by positivity)))
    rw [sub_zero,mul_comm u,div_div_eq_mul_div]
    field_simp
    linarith only [hku]
  · have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge hc) (Nat.cast_nonneg (α := ℝ)
      (lineBins k u (-h) p))
    refine (sub_le_self _ (Nat.cast_nonneg _)).trans (le_add_of_nonneg_of_le (by positivity)
      ((le_div_iff₀ (by positivity)).mpr ?_))
    rw [sq]
    exact h1

end OracleCount.GridCone
