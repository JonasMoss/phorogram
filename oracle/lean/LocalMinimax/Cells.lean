import LocalMinimax.Ramp

/-! # Integrals over one block

A function that is constant on the cores of the four cells of a block has nearly the integral of the step
function with these values. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.LocalMinimax

variable {δ a l W : ℝ}

/-- The edge of the cell c in the block [a, a+l]. -/
def edge (δ a l : ℝ) (c : ℕ) : ℝ := a + l * start δ c

theorem edge_succ (c : ℕ) : edge δ a l (c+1) = edge δ a l c + l*((1-δ)/4) := by
  simp only [edge, start]; push_cast; ring

theorem cell_near {φ : ℝ → ℝ} (hl : 0 < l) (h0 : 0 < δ) (h1 : δ ≤ 1/10) (hW : 0 ≤ W)
    (hφ : Continuous φ) (hb : ∀ x ∈ Icc a (a+l), φ x ∈ Icc 0 W) {e : Fin 4 → ℝ}
    (he : ∀ c, e c ∈ Icc (0:ℝ) 1)
    (hc : ∀ c : Fin 4, ∀ x ∈ Icc (edge δ a l c + l*δ) (edge δ a l (c+1)), φ x = W * e c) :
    |(∫ x in a..(a+l), φ x) - W*l*((∑ c, e c)/4)| ≤ 10*δ*(W*l) := by
  have hi (p q : ℝ) : IntervalIntegrable φ volume p q := hφ.intervalIntegrable _ _
  have small (p : ℝ) (hp : a ≤ p) (hq : p + l*δ ≤ a+l) :
      0 ≤ ∫ x in p..(p+l*δ), φ x ∧ (∫ x in p..(p+l*δ), φ x) ≤ W*l*δ := by
    have hpq : p ≤ p + l*δ := by nlinarith
    have hin : ∀ x ∈ Icc p (p+l*δ), φ x ∈ Icc 0 W := fun x hx => hb x ⟨hp.trans hx.1, hx.2.trans hq⟩
    refine ⟨intervalIntegral.integral_nonneg hpq fun x hx => (hin x hx).1, ?_⟩
    refine (intervalIntegral.integral_mono_on hpq (hi _ _) (by simp) fun x hx => (hin x hx).2).trans ?_
    simp; linarith
  have one (c : Fin 4) : |(∫ x in (edge δ a l c)..(edge δ a l (c+1)), φ x) - W*l*(e c/4)| ≤
      2*δ*(W*l) := by
    have hc3 : ((c:ℕ):ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ c.2
    have hc0 : (0:ℝ) ≤ ((c:ℕ):ℝ) := Nat.cast_nonneg _
    have e1 : a ≤ edge δ a l c := by unfold edge start; nlinarith [mul_nonneg hl.le (mul_nonneg hc0 (by linarith : (0:ℝ) ≤ (1-δ)/4))]
    have e2 : edge δ a l c + l*δ ≤ edge δ a l (c+1) := by rw [edge_succ]; nlinarith
    have e3 : edge δ a l (c+1) ≤ a + l := by
      have : start δ (c+1) ≤ 1 := by unfold start; push_cast; nlinarith
      unfold edge; nlinarith
    obtain ⟨s1, s2⟩ := small _ e1 (e2.trans e3)
    have core : ∫ x in (edge δ a l c + l*δ)..(edge δ a l (c+1)), φ x =
        W*e c*(l*((1-δ)/4) - l*δ) := by
      rw [intervalIntegral.integral_congr (g := fun _ => W*e c) fun x hx => by
        rw [uIcc_of_le e2] at hx; exact hc c x hx]
      rw [intervalIntegral.integral_const, edge_succ]; simp; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (edge δ a l c + l*δ)) (hi _ _), core]
    have hWl : 0 ≤ W*l*δ := by positivity
    obtain ⟨p0, p1⟩ := he c
    have q1 : W*l*δ*e c ≤ W*l*δ := by nlinarith
    have q0 : 0 ≤ W*l*δ*e c := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := φ) (μ := volume)
    (a := edge δ a l) (n := 4) fun k _ => hi _ _
  have e0 : edge δ a l 0 = a := by simp [edge, start]
  have e4 : edge δ a l 4 = a + l - l*δ := by simp only [edge, start]; push_cast; ring
  have last := small (edge δ a l 4) (by rw [e4]; nlinarith) (by rw [e4]; linarith)
  have htot : ∫ x in a..(a+l), φ x = (∑ c : Fin 4, ∫ x in (edge δ a l c)..(edge δ a l (c+1)), φ x) +
      ∫ x in (edge δ a l 4)..(edge δ a l 4 + l*δ), φ x := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ∫ x in (edge δ a l k)..(edge δ a l (k+1)), φ x) 4, hsum,
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _), e0]
    congr 1; rw [e4]; ring
  rw [htot, Fin.sum_univ_four, Fin.sum_univ_four]
  have o0 := abs_le.mp (one 0)
  have o1 := abs_le.mp (one 1)
  have o2 := abs_le.mp (one 2)
  have o3 := abs_le.mp (one 3)
  rw [abs_le]
  constructor <;> linarith [o0.1, o0.2, o1.1, o1.2, o2.1, o2.2, o3.1, o3.2, last.1, last.2]

/-- Two functions of the prior differ on |k-j| cells. -/
theorem tgt_diff (j k : Fin 5) : ∑ c, (tgt c j - tgt c k)^2 = ((((j:ℕ):ℤ) - (k:ℕ)).natAbs : ℝ) := by
  fin_cases j <;> fin_cases k <;> simp [tgt, Fin.sum_univ_four] <;> norm_num

end OracleCount.LocalMinimax
