module
public import Penalised.FastSurvivalMoment
import Mathlib.Tactic

/-! Uniform survival for a discrete linear barrier, with the intercept and total drift in their own standard deviation units. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalTail
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalEvents SurvivalLaw SurvivalMoment
open scoped Classical

variable {x h u b A B : ℝ} {n : ℕ}

def factor (A B : ℝ) := 2*(1+A)*(1+(2*amplitude+B)/chance)

theorem factor_lower (ha : 0 ≤ A) (hb : 0 ≤ B) : 2*(1+A) ≤ factor A B :=
  le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (div_nonneg
    (by have := amplitude_nonneg; positivity) chance_pos.le))

theorem factor_ge_one (ha : 0 ≤ A) (hb : 0 ≤ B) : 1 ≤ factor A B :=
  le_trans (by linarith) (factor_lower ha hb)

theorem factor_order (ha : 0 ≤ A) (hb : 0 ≤ B) :
    factor A B ≤ factor 0 1 * (1+A)*(1+B) := by
  have hc := chance_pos
  have hm := amplitude_nonneg
  unfold factor
  field_simp
  nlinarith [show 0 ≤ (1+A)*(1+(chance+2*amplitude)*B) by positivity]

theorem budget (ha : 0 ≤ A) :
    ∃ l : ℕ, 0 < l ∧ A ≤ √l ∧ (l:ℝ) ≤ 2*(1+A)^2 := by
  let l := ⌈(1+A)^2⌉₊
  have he : (1+A)^2 ≤ l := Nat.le_ceil _
  refine ⟨l,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · exact (le_sqrt ha (by positivity)).mpr (by nlinarith)
  have h : (l:ℝ) < (1+A)^2+1 := Nat.ceil_lt_add_one (by positivity)
  nlinarith

theorem blocks {l k : ℕ} (ha : 0 ≤ A) (hl : (l:ℝ) ≤ 2*(1+A)^2) (hk : 0 < k)
    (hn : n < l*(k+1)) : √n ≤ 2*(1+A)*√k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (n:ℝ) < l*((k:ℝ)+1) := by exact_mod_cast hn
  rw [sqrt_le_iff]
  refine ⟨by positivity, hn'.le.trans ?_⟩
  calc
    _ ≤ 2*(1+A)^2*(2*k) := mul_le_mul hl (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]; ring

theorem tail (hh : 0 < h) (ha : 0 ≤ A) (hb : 0 ≤ b)
    (hu : u ≤ A * √h) (hd : b * √(n*h) ≤ B) :
    √n * wiener.real (right 0 h n u b) ≤ factor A B := by
  have hB := (show 0 ≤ b * √(n*h) by positivity).trans hd
  obtain ⟨l,hl,ha',hl'⟩ := budget ha
  let k := n / l
  have hk : n < l*(k+1) := Nat.lt_mul_div_succ n hl
  by_cases hk0 : k = 0
  · rw [hk0,zero_add,mul_one] at hk
    have hnk : (n:ℝ) ≤ l := Nat.cast_le.mpr hk.le
    apply (mul_le_of_le_one_right (sqrt_nonneg _) measureReal_le_one).trans
    apply le_trans _ (factor_lower ha hB)
    exact (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have hkn : k*l ≤ n := Nat.div_mul_le_self _ _
  have he : u ≤ √(l*h) := by
    rw [sqrt_mul (Nat.cast_nonneg _)]
    exact hu.trans (mul_le_mul_of_nonneg_right ha' (sqrt_nonneg _))
  have hT : (k:ℝ)*(l*h) ≤ n*h := by
    rw [← mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hh.le
  have ht := block_bound he hb (by positivity) hh rfl (Nat.pos_of_ne_zero hk0) hkn
  refine (mul_le_mul_of_nonneg_right (blocks ha hl' (Nat.pos_of_ne_zero hk0) hk)
    measureReal_nonneg).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ht.trans ((div_le_div_of_nonneg_right (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hT) hb).trans hd)) chance_pos.le).trans
      (le_add_of_nonneg_left zero_le_one))

theorem right_bound (hx : 0 ≤ x) (hh : 0 < h) (ha : 0 ≤ A) (hb : 0 ≤ b)
    (hu : u ≤ A * √h) (hd : b * √(n*h) ≤ B) :
    √n * wiener.real (right x h n u b) ≤ factor A B := by
  rw [right_law hx hh.le]
  exact tail hh ha hb hu hd

theorem left_bound (hx : n*h ≤ x) (hn : 0 < n) (hh : 0 < h) (ha : 0 ≤ A) (hb : 0 ≤ b)
    (hu : u ≤ A * √h) (hd : b * √(n*h) ≤ B) :
    √n * wiener.real (left x h n u b) ≤ factor A B := by
  rw [left_law hx hh hn]
  exact tail hh ha hb hu hd

end OracleCount.Penalised.Extreme.Fast.SurvivalTail
