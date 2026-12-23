module

public import MeshExcess.LowerCost

/-! # Numerical inequalities for one peak

The inequalities between numbers in section 3 of `oracle/notes/wip/mesh-lower.md`. The least values
in x are found with tangents. -/

noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess

/-- Tangent to 1/y at c. -/
theorem inv_tangent {y c : ℝ} (hy : 0 < y) (hc : 0 < c) : 2/c - y/c^2 ≤ 1/y := by
  rw [div_sub_div _ _ hc.ne' (by positivity), div_le_div_iff₀ (by positivity) hy]
  nlinarith [mul_nonneg hc.le (sq_nonneg (y - c))]

/-- Tangent to x³ at a. -/
theorem cube_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) : 3*a^2*x - 2*a^3 ≤ x^3 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ x + 2*a) (sq_nonneg (x - a))]

/-- Extra cost of the partition with a knot at the peak, if the last knot before it is at distance
1+x. -/
def tail (x : ℝ) : ℝ := if x ≤ 15 then 0 else (x-14)^3/12 + x

theorem tail_nonneg (x : ℝ) : 0 ≤ tail x := by
  unfold tail; split_ifs with h
  · exact le_rfl
  · have : 0 ≤ x - 14 := by linarith
    have : 0 ≤ (x-14)^3 := by positivity
    linarith

/-- A long first bin is too expensive. -/
theorem tail_gain {x : ℝ} (hx : 0 ≤ x) : tail x ≤ x^3/12 ∧ (15 < x → tail x + 200 ≤ x^3/12) := by
  have h1 : 0 ≤ x^3 := by positivity
  unfold tail; split_ifs with h
  · exact ⟨by linarith, fun h' => absurd h (not_le.2 h')⟩
  · have h2 : (x-14)^3/12 + x + 200 ≤ x^3/12 := by nlinarith [not_le.1 h]
    exact ⟨by linarith, fun _ => h2⟩

theorem near_cost {L D : ℝ} (h1 : 9999/10000 ≤ L) (h2 : L ≤ 1.0051) (h3 : |D| ≤ 0.2001) :
    L^3/12 + D^2/L ≤ 0.1247 := by
  have h0 : 0 < L := by linarith
  have e1 : L^3 ≤ 1.0051^3 := pow_le_pow_left₀ h0.le h2 3
  have e2 : D^2 ≤ 0.2001^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have e3 : D^2/L ≤ 0.04005 := by rw [div_le_iff₀ h0]; nlinarith
  norm_num at e1; linarith

theorem far_cost {L D x : ℝ} (h0 : 0 < L) (h1 : L ≤ x - 14) (h2 : |D| ≤ L) :
    L^3/12 + D^2/L ≤ (x-14)^3/12 + x := by
  have e1 : L^3 ≤ (x-14)^3 := pow_le_pow_left₀ h0.le h1 3
  have e2 : D^2 ≤ L^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have e3 : D^2/L ≤ L := by rw [div_le_iff₀ h0]; nlinarith
  linarith

/-- (b): a high knot is too expensive. -/
theorem high_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hyx : y ≤ 1 + x) :
    1 < x^3/12 + 5^2/y := by
  have h1 : 5^2/(1+x) ≤ 5^2/y := by gcongr
  refine lt_of_lt_of_le ?_ (add_le_add_right h1 _)
  rcases le_total x 10 with h | h
  · have : (2:ℝ) ≤ 5^2/(1+x) := by rw [le_div_iff₀ (by linarith)]; linarith
    have : 0 ≤ x^3 := by positivity
    linarith
  · have : (10:ℝ)^3 ≤ x^3 := pow_le_pow_left₀ (by norm_num) h 3
    have : 0 ≤ 5^2/(1+x) := by positivity
    linarith

/-- (3.2) and its consequence for x. -/
theorem side_low {x T : ℝ} (hx : 0 ≤ x)
    (hT : (x^3 + (998/1000)^3)/12 + 0.0399996/(x + 1.001) ≤ T) :
    0.1156 ≤ T ∧ (T ≤ 0.1350 → x ≤ 0.8) := by
  have key {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
      (3*a^2*x - 2*a^3 + (998/1000)^3)/12 + 0.0399996 * (2/c - (x+1.001)/c^2) ≤ T := by
    have h1 := cube_tangent hx ha
    have h2 := inv_tangent (y := x + 1.001) (by linarith) hc
    have h3 : 0.0399996/(x + 1.001) = 0.0399996 * (1/(x + 1.001)) := by ring
    linarith
  constructor
  · have := key (a := 0.307) (c := 1.307) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  · intro h
    by_contra hc
    have := key (a := 0.8) (c := 1.801) (by norm_num) (by norm_num)
    norm_num at this h hc; linarith

/-- (d): a high neighbour is too expensive. -/
theorem neighbour_low {x T : ℝ} (hx : 0 ≤ x)
    (hT : (x^3 + (998/1000)^3)/12 + 0.0224/(x + 0.001) ≤ T) : 0.1370 ≤ T := by
  have h1 := cube_tangent (a := 0.5475) hx (by norm_num)
  have h2 := inv_tangent (y := x + 0.001) (c := 0.5476) (by linarith) (by norm_num)
  have h3 : 0.0224/(x + 0.001) = 0.0224 * (1/(x + 0.001)) := by ring
  rw [h3] at hT
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 0.0224 by norm_num)
  norm_num at h1 h4 hT ⊢; linarith

/-- (e): moving the end of a bin to the peak saves at least 0.026 √r. -/
theorem move_gain {α β s q h k : ℝ} (h1 : 0.998 ≤ α) (h2 : α ≤ 1.9) (hs : s ≤ 0.001)
    (hd : |β - α| ≤ s) (hq : 0 ≤ q) (hh : q/2 + 40*s ≤ h) (hk1 : -0.2001 ≤ k)
    (hk2 : k ≤ -0.05) : β^3/12 + k^2/β + 0.026*q ≤ α^3/12 + (h - k)^2/α := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hd
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hα : 0 < α := by linarith
  have hβ : 0 < β := by linarith
  have hh0 : 0 ≤ h := by linarith
  have e1 : β^3/12 ≤ α^3/12 + s := by
    have p1 : β^3 - α^3 = (β - α) * (β^2 + α*β + α^2) := by ring
    have p2 : 0 ≤ β^2 + α*β + α^2 := by positivity
    have p3 : β^2 + α*β + α^2 ≤ 12 := by nlinarith
    have p4 : (β - α) * (β^2 + α*β + α^2) ≤ s * 12 :=
      (mul_le_mul_of_nonneg_right d2 p2).trans (mul_le_mul_of_nonneg_left p3 hs0)
    linarith
  have e2 : k^2/β ≤ k^2/α + 0.05*s := by
    have p1 : k^2 ≤ 0.0401 := by nlinarith
    have p2 : k^2/β - k^2/α = k^2 * (α - β)/(α*β) := by field_simp
    have p3 : k^2 * (α - β)/(α*β) ≤ 0.05*s := by
      rw [div_le_iff₀ (by positivity)]
      have p4 : k^2 * (α - β) ≤ 0.0401 * s :=
        (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg k)).trans
          (mul_le_mul_of_nonneg_right p1 hs0)
      have p5 : 0.99 ≤ α*β := by nlinarith
      nlinarith
    linarith
  have e3 : k^2/α + 0.052*h ≤ (h - k)^2/α := by
    rw [div_add' _ _ _ hα.ne', div_le_div_iff_of_pos_right hα]
    nlinarith
  linarith

end OracleCount.MeshExcess
