module
public import Penalised.FastRigidityTheorem
import Mathlib.Tactic

/-! Count complete bins in an arbitrary real window. Clamping the telescoping potential at the window ends leaves at most two partially covered bins. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityTrim
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid SurvivalMenu SurvivalWindow RigidityMass RigidityTheorem
open scoped Classical

variable {m k : ℕ} {G : Grid m} {M x y : ℝ} {D : Bins}

def clamp (x y u : ℝ) := min y (max x u)
def straddle (x : ℝ) (e : ℝ × ℝ) : ℝ := if e.1 < x ∧ x < e.2 then 2 else 0

theorem charge (hd : legal G D) (x : ℝ) :
    (∑ e ∈ D, straddle x e) ≤ 2 := by
  let S := D.filter fun e => e.1 < x ∧ x < e.2
  have hc : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha,h₁,h₂⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,h₃,h₄⟩ := Finset.mem_filter.mp hb
    exact (hd.1.sep a ha b hb).resolve_right (fun h => h.elim
      (fun h => h₂.not_ge (h.trans h₃.le)) (fun h => h₄.not_ge (h.trans h₁.le)))
  have h : (S.card:ℝ) ≤ 1 := by exact_mod_cast hc
  unfold straddle
  rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (by norm_num) h

theorem clipped {e : ℝ × ℝ} (he : e.1 < e.2) (hs : e.2-e.1 ≤ 2) :
    |clamp x y e.2 - clamp x y e.1 -
      (if x ≤ e.1 ∧ e.2 ≤ y then e.2-e.1 else 0)| ≤ straddle x e + straddle y e := by
  have hn (a) : 0 ≤ straddle a e := by unfold straddle; split <;> norm_num
  have hc : clamp x y e.1 ≤ clamp x y e.2 := min_le_min le_rfl (max_le_max le_rfl he.le)
  have hr : clamp x y e.2 ≤ clamp x y e.1 + 2 := by
    unfold clamp
    rw [← min_add_add_right,← max_add_add_right]
    exact min_le_min (by linarith) (max_le_max (by linarith) (by linarith))
  split_ifs with hh
  · rw [clamp,clamp,max_eq_right (hh.1.trans he.le),max_eq_right hh.1,
      min_eq_right hh.2,min_eq_right (he.le.trans hh.2),sub_self,abs_zero]
    exact add_nonneg (hn x) (hn y)
  rw [sub_zero,abs_of_nonneg (sub_nonneg.mpr hc)]
  by_cases h₁ : e.2 ≤ x
  · rw [clamp,clamp,max_eq_left h₁,max_eq_left (he.le.trans h₁),sub_self]
    exact add_nonneg (hn x) (hn y)
  by_cases h₂ : y ≤ e.1
  · rw [clamp,clamp,min_eq_left (h₂.trans (he.le.trans (le_max_right ..))),
      min_eq_left (h₂.trans (le_max_right ..)),sub_self]
    exact add_nonneg (hn x) (hn y)
  have h : clamp x y e.2 - clamp x y e.1 ≤ 2 := by linarith
  rcases lt_or_ge e.1 x with h'|h'
  · rw [show straddle x e = 2 from ite_eq_left ⟨h',lt_of_not_ge h₁⟩]
    exact h.trans (le_add_of_nonneg_right (hn y))
  rw [show straddle y e = 2 from ite_eq_left ⟨lt_of_not_ge h₂,lt_of_not_ge (fun h => hh ⟨h',h⟩)⟩]
  exact h.trans (le_add_of_nonneg_left (hn x))

theorem trimmed (hd : legal G D) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ m*G.step) :
    |y-x-∑ e ∈ insideBins D x y, (e.2-e.1)| ≤ 4 := by
  have h₀ := mul_pos (Nat.cast_pos.mpr G.size) G.pos
  have hs := (Finset.abs_sum_le_sum_abs _ D).trans (Finset.sum_le_sum fun e he =>
    clipped (x := x) (y := y) (hd.1.proper _ he).2.1 (hd.2 _ he).2)
  rw [Finset.sum_sub_distrib,ShapePatch.sum_sub hd.1 h₀ (clamp x y),
    ← Finset.sum_filter,Finset.sum_add_distrib] at hs
  rw [show clamp x y (m*G.step) = y from min_eq_left (hy.trans (le_max_right ..)),
    show clamp x y 0 = x by simp [clamp,max_eq_left hx,min_eq_right hxy]] at hs
  exact hs.trans (by linarith [charge hd x,charge hd y])

theorem count (h : Rigid G D k M) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ m*G.step)
    (hw : y-x ≤ 2*k) : |y-x-(insideBins D x y).card| ≤ 4 + 10000*M^2 := by
  have hc := h.control (B := insideBins D x y) (Finset.filter_subset _ _)
    (fun e he => (Finset.mem_filter.mp he).2) hw
  have ha := (Finset.abs_sum_le_sum_abs (fun e => e.2-e.1-1) (insideBins D x y)).trans hc.1
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at ha
  exact abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp ha,abs_le.mp (trimmed h.valid hx hxy hy)])

end OracleCount.Penalised.Extreme.Fast.RigidityTrim
