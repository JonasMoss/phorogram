module
public import Penalised.FastSurvivalCell
import Mathlib.Tactic

/-! The pruning radius is n grid steps. The cut barrier from the deterministic optimization gives both one-sided tests, with exactly the constants used in the counting theorem. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalPrune
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalPair SurvivalGrid PressureGrid PressureGaussian RefreshCut
open scoped Classical

variable {a h M : ℝ} {n : ℕ}

def barrier (hh : 0 < h) (hn : 0 < n) (hm : 0 ≤ M) (ha : n*h ≤ a) : Barrier where
  h := h
  n := n
  u := 7*M*√h
  b := 7*M/√a
  A := 7*M
  B := 7*M
  mesh := hh
  steps := hn
  slope := by positivity
  intercept := by positivity
  small := le_rfl
  drift := by
    have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ha)
      (by positivity : 0 ≤ 7*M/√a)).trans_eq (div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne')

variable {m : ℕ} {G : Grid m} {z : Vec m} {l c r t x : ℝ}

theorem pass_of_barrier (hh : 0 < h) (hn : 0 < n) (hm : 0 ≤ M) (ha : n*h ≤ a)
    (H : ∀ y ∈ {y : ℝ | ∃ j : ℕ, j ≤ n ∧ (y = x-j*h ∨ y = x+j*h)},
      -(7*M*(√h + |y-x|/√a)) ≤ RefreshPrune.noise G z y - RefreshPrune.noise G z x) :
    z ∈ pass G (barrier hh hn hm ha) x := by
  intro j hj
  have h₁ := H (x-j*h) ⟨j,hj,Or.inl rfl⟩
  have h₂ := H (x+j*h) ⟨j,hj,Or.inr rfl⟩
  rw [show x-j*h-x = -(j*h) by ring,abs_neg,abs_of_nonneg (by positivity)] at h₁
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)] at h₂
  simp only [barrier]
  rw [show 7*M*√h+7*M/√a*(j*h) = 7*M*(√h+j*h/√a) by ring]
  exact ⟨h₁,h₂⟩

theorem cut_passes (hh : 0 < h) (hn : 0 < n) (hM : 0 ≤ M) (ha : n*h ≤ a)
    (ht : 0 < t) (hx : |x-c| ≤ h) (hs : √6/2*a^2 ≤ t*(M*√a))
    (hl : 1/2 ≤ c-l) (hr : 1/2 ≤ r-c)
    (hl' : |t*(RefreshPrune.noise G z c - RefreshPrune.noise G z l)| ≤ 1/8)
    (hr' : |t*(RefreshPrune.noise G z r - RefreshPrune.noise G z c)| ≤ 1/8)
    (hm : Move G (t • z) l c r (c-a)) (hp : Move G (t • z) l c r (c+a))
    (hy : ∀ j : ℕ, j ≤ n → Move G (t • z) l c r (x-j*h) ∧ Move G (t • z) l c r (x+j*h))
    (h₁ : RefreshPrune.noise G z (c-a)-RefreshPrune.noise G z c ≤ M*√a)
    (h₂ : RefreshPrune.noise G z (c+a)-RefreshPrune.noise G z c ≤ M*√a)
    (h₃ : RefreshPrune.noise G z x-RefreshPrune.noise G z c ≤ M*√h) :
    z ∈ pass G (barrier hh hn hM ha) x := by
  have hh' : h ≤ a := (le_mul_of_one_le_left hh.le (by exact_mod_cast hn)).trans ha
  apply pass_of_barrier
  rintro y ⟨j,hj,hj'⟩
  have hd := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le).trans ha
  refine RefreshPrune.test (hh.trans_le hh') ht hM hh' hx ?_ hs hl hr hl' hr' hm hp ?_ h₁ h₂ h₃
  · rcases hj' with rfl|rfl
    · simpa [show x-j*h-x = -(j*h) by ring,abs_of_nonneg (by positivity : 0 ≤ j*h)] using hd
    · simpa [abs_of_nonneg (by positivity : 0 ≤ j*h)] using hd
  rcases hj' with rfl|rfl
  · exact (hy j hj).1
  · exact (hy j hj).2

end OracleCount.Penalised.Extreme.Fast.SurvivalPrune
