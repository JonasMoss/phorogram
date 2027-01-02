module
public import Penalised.FastRigidityClass
import Mathlib.Tactic

/-! A common telescoping correction makes both endpoint coefficients positive and bounded, even for a nonoptimal candidate. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityShift
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid SurvivalMenu RigidityHeight RigidityLabels RigidityClass
open scoped Classical

def left (a : Heights) (e : ℝ × ℝ) := 2*(a e-√6*e.1)
def right (a : Heights) (e : ℝ × ℝ) := 2*(√6*e.2-a e)
def changeAt (a : Heights) (U : ℝ → ℝ) (e : ℝ × ℝ) := left a e * U e.1 + right a e * U e.2

variable {m : ℕ} {G : Grid m} {D : Bins} {a : Heights} {U Y Z : ℝ → ℝ}
  {x y b w : ℝ}

theorem coefficients (hn : narrow D) (ha : close D a) {e} (he : e ∈ D) :
    left a e ∈ Icc (1:ℝ) 4 ∧ right a e ∈ Icc (1:ℝ) 4 := by
  have h := abs_le.mp (ha e he)
  have h₁ := mul_le_mul (show 2 ≤ √6 from (le_sqrt (by norm_num) (by norm_num)).mpr
    (by norm_num)) (hn _ he).1 (by norm_num) (sqrt_nonneg _)
  have h₂ := mul_le_mul (show √6 ≤ 3 from sqrt_le_iff.mpr (by norm_num)) (hn _ he).2
    (by linarith [(hn _ he).1]) (by norm_num)
  unfold RigidityHeight.midpoint at h
  unfold left right
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem identity (hd : legal G D) (h₀ : U 0 = 0) (hH : U (m*G.step) = 0)
    (hs : ∀ u, Y u - Z u = U u) (a : Heights) :
    RigidityHeight.score Z D a - RigidityHeight.score Y D a = ∑ e ∈ D, changeAt a U e := by
  have ht := ShapePatch.sum_sub hd.1 (mul_pos (Nat.cast_pos.mpr G.size) G.pos)
    (fun u => 2*√6*u*U u)
  simp only [h₀,hH,mul_zero,sub_zero] at ht
  unfold RigidityHeight.score
  rw [← Finset.sum_sub_distrib,← sub_zero (∑ e ∈ D, changeAt a U e),← ht,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold changeAt left right
  rw [← hs,← hs]
  ring

theorem endpoints (hd : legal G D) {e} (he : e ∈ D) :
    IsKnot D e.1 ∧ IsKnot D e.2 := by
  constructor <;> intro f hf h <;> rcases hd.1.sep f hf e he with rfl|hs|hs
  · exact (lt_irrefl _ h).elim
  · exact hs
  · exact (h.not_ge ((hd.1.proper _ he).2.1.le.trans hs)).elim
  · exact le_rfl
  · exact hs.trans (hd.1.proper _ he).2.1.le
  exact (h.not_ge hs).elim

theorem data (hf : Full G) (c : Candidate G x y b w) :
    legal G c.bins ∧ narrow c.bins ∧ Fits c.bins x y b w := by
  obtain ⟨hd,h⟩ := Finset.mem_filter.mp c.member
  exact ⟨(hf _).mp hd,h⟩

theorem compare (hf : Full G) (hm : (menu G x y b w).Nonempty) {d : ℝ}
    (h : ∀ c : Candidate G x y b w, d ≤ objective Z c - objective Y c) :
    d ≤ value hm Z - value hm Y := by
  obtain ⟨c,hc⟩ := (attained hf hm Y).2
  exact (h c).trans (sub_le_sub ((attained hf hm Z).1 c) hc.ge)

end OracleCount.Penalised.Extreme.Fast.RigidityShift
