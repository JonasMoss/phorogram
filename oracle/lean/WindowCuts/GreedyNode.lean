import WindowCuts.CartMean

/-! # One cut of greedy splitting with known f

The cut has the least noise² - bias. So the cost is at most that of any fixed allowed cut, and a fixed cut
costs as much as the middle up to second order. The gain is again of the order of the movement in the window.
`stepCost h B s y` is the cost of a bin whose cut has noise y and lowers the bias by h², with cost s below. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts

variable {m h A η low w B D t y ζ : ℝ} {κ α : ℝ → ℝ} {S : Set ℝ} {i j k : ℝ} {s : ℝ → ℝ}

/-- The cost of a bin with bias B: cut if the noise y² is below the fall h² of the bias. -/
def stepCost (h B t y : ℝ) : ℝ := if y^2 < h^2 then y^2+t else B

theorem step_meas {f : ℝ → ℝ} (hf : Measurable f) {g : ℝ → ℝ} (hg : Measurable g) (B t : ℝ) :
    Measurable fun z => stepCost (g z) B t (f z) :=
  Measurable.ite (measurableSet_lt (hf.pow_const 2) (hg.pow_const 2)) ((hf.pow_const 2).add_const _) measurable_const

theorem step_mem (ht : 0 ≤ t) (hB : 0 ≤ B) (hD : t+h^2 ≤ B+D) (h0 : 0 ≤ D) (y : ℝ) :
    0 ≤ stepCost h B t y ∧ stepCost h B t y ≤ B+D := by
  unfold stepCost
  split_ifs with hy
  · exact ⟨by positivity, by linarith⟩
  · exact ⟨hB, by linarith⟩

variable (N : Node m h A η low κ α S)
include N

theorem Node.known_up (hk : k ∈ S) (k1 : κ k = 1) (hi : i ∈ S) (hj : j ∈ S) (ht : t+h^2 ≤ B+D)
    (sel : ∀ p ∈ S, (κ i*(m*ζ+α i))^2 - (h/κ i)^2 ≤ (κ p*(m*ζ+α p))^2 - (h/κ p)^2) :
    stepCost (h/κ i) B t (κ i*(m*ζ+α i)) + (if (m*ζ+α k)^2 < h^2 then
      max 0 ((m*ζ+α k)^2 - (κ j*(m*ζ+α j))^2 - 2*h^2*η) else 0) ≤ stepCost h B t (m*ζ+α k) + max D 0 := by
  have bi := N.bias hi
  have bj := N.bias hj
  have h0 := N.h0
  have e0 := N.η0
  have e1 := N.η1
  have q0 : 0 ≤ h - h*η := by nlinarith
  have hi2 : (h/κ i)^2 ≤ h^2 := pow_le_pow_left₀ (q0.trans bi.1) bi.2 2
  have hj2 : h^2 - 2*h^2*η ≤ (h/κ j)^2 := by
    have := pow_le_pow_left₀ q0 bj.1 2
    nlinarith [sq_nonneg (h*η)]
  have s1 := sel k hk
  have s2 := sel j hj
  rw [k1, one_mul, div_one] at s1
  have D0 := le_max_right D 0
  have D1 := le_max_left D 0
  unfold stepCost
  by_cases hz : (m*ζ+α k)^2 < h^2
  · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left (by linarith)]
    rcases max_choice 0 ((m*ζ+α k)^2 - (κ j*(m*ζ+α j))^2 - 2*h^2*η) with e | e <;> rw [e] <;> linarith
  · rw [ite_eq_right hz, ite_eq_right hz, add_zero]
    split_ifs <;> linarith

theorem Node.known_low (hi : i ∈ S) (ht0 : 0 ≤ t) (hB : 0 ≤ B) (ht : t+h^2 ≤ B+D) :
    stepCost h B t ζ ≤ stepCost (h/κ i) B t (κ i*(m*ζ+α i)) + max D 0 +
      (if |ζ| ≤ h then 2*h*(A+2*|m-1| * (h+A)) else 0) +
        ((if |1*ζ-h| ≤ A+2*|m-1| * (h+A) then B else 0) + (if |1*ζ-(-h)| ≤ A+2*|m-1| * (h+A) then B else 0)) := by
  have bi := N.bias hi
  have h0 := N.h0
  have A0 := N.A0
  have e0 := N.η0
  have e1 := N.η1
  have mm := abs_le.mp N.m1
  have M0 := abs_nonneg (m-1)
  have z0 := abs_nonneg ζ
  have q0 : 0 ≤ h - h*η := by nlinarith
  have D0 := le_max_right D 0
  have D1 := le_max_left D 0
  set A' := A+2*|m-1| * (h+A) with hA'
  have A0' : 0 ≤ A' := by positivity
  have n1 : 0 ≤ (if |ζ| ≤ h then 2*h*A' else 0) := by split_ifs <;> positivity
  have n2 (x : ℝ) : 0 ≤ (if |1*ζ-x| ≤ A' then B else 0) := by split_ifs <;> [exact hB; exact le_rfl]
  have sq (x : ℝ) : (x^2 < h^2) ↔ |x| < h := by rw [sq_lt_sq, abs_of_nonneg h0]
  by_cases hc : (κ i*(m*ζ+α i))^2 < (h/κ i)^2
  · have low : |ζ| ≤ |κ i*(m*ζ+α i)| + A' := by
      have hh : |κ i*(m*ζ+α i)| < h := by
        rw [sq_lt_sq, abs_of_nonneg (q0.trans bi.1)] at hc; exact hc.trans_le bi.2
      have k := N.k1 i hi
      have g1 : |m*ζ+α i| ≤ |κ i*(m*ζ+α i)| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ κ i)]; exact le_mul_of_one_le_left (abs_nonneg _) k
      have g2 : m * |ζ| ≤ |m*ζ+α i| + A := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ m), ← abs_mul, abs_of_nonneg (by linarith : 0 ≤ m)]
        have : m*ζ = (m*ζ+α i) + -α i := by ring
        calc |m*ζ| = |(m*ζ+α i) + -α i| := by rw [← this]
          _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg]; linarith [N.al i hi])
      have g3 : |ζ| ≤ 2*(h+A) := by nlinarith
      have g4 : (1-m) * |ζ| ≤ |m-1| * (2*(h+A)) := by
        have : 1-m ≤ |m-1| := by rw [abs_sub_comm]; exact le_abs_self _
        exact mul_le_mul this g3 z0 M0
      rw [hA']; linarith
    have r : stepCost (h/κ i) B t (κ i*(m*ζ+α i)) = (κ i*(m*ζ+α i))^2 + t := by unfold stepCost; rw [ite_eq_left hc]
    rw [r]
    have v0 := abs_nonneg (κ i*(m*ζ+α i))
    have hh : |κ i*(m*ζ+α i)| < h := by
      rw [sq_lt_sq, abs_of_nonneg (q0.trans bi.1)] at hc; exact hc.trans_le bi.2
    unfold stepCost
    by_cases hz : |ζ| < h
    · rw [ite_eq_left ((sq ζ).mpr hz)]
      rw [ite_eq_left hz.le] at n1 ⊢
      rw [← sq_abs ζ, ← sq_abs (κ i*(m*ζ+α i))]
      have : |ζ|^2 - |κ i*(m*ζ+α i)|^2 ≤ 2*h*A' := by
        rcases le_total |ζ| |κ i*(m*ζ+α i)| with g | g
        · have := pow_le_pow_left₀ z0 g 2; nlinarith
        · nlinarith
      linarith [n2 h, n2 (-h)]
    · rw [ite_eq_right fun h' => hz ((sq ζ).mp h')]
      have := sq_nonneg (κ i*(m*ζ+α i))
      have g : B ≤ (if |1*ζ-h| ≤ A' then B else 0) + (if |1*ζ-(-h)| ≤ A' then B else 0) := by
        rcases le_total 0 ζ with z | z
        · rw [abs_of_nonneg z] at hz low
          have : |1*ζ-h| ≤ A' := by rw [one_mul, abs_of_nonneg (by linarith)]; linarith
          rw [ite_eq_left this]; linarith [n2 (-h)]
        · rw [abs_of_nonpos z] at hz low
          have : |1*ζ-(-h)| ≤ A' := by rw [one_mul, abs_of_nonpos (by linarith)]; linarith
          rw [ite_eq_left this]; linarith [n2 h]
      linarith
  · have r : stepCost (h/κ i) B t (κ i*(m*ζ+α i)) = B := by unfold stepCost; rw [ite_eq_right hc]
    rw [r]
    have r1 := (n2 h)
    have r2 := (n2 (-h))
    have : stepCost h B t ζ ≤ B + max D 0 := by unfold stepCost; split_ifs with hz <;> linarith
    linarith

end OracleCount.RandomCuts.WindowCuts
