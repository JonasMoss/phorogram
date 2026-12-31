module

public import BrownianRange.Couple
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-! # The best split of a slope

For x, y > 0 the least value of x²/d² + y²/(1-d)² over 0 < d < 1 is (x^{2/3}+y^{2/3})³. A grid of n
points comes within the factor (1-2/n)^{-2}, and x² + y² + 6xy is a lower bound for every d. -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

/-- The points i/n, 0 < i < n. -/
def grid (n : ℕ) : Finset ℝ := (Finset.Ioo 0 n).image fun i : ℕ => (i:ℝ)/n

theorem grid_mem {n : ℕ} (d : ℝ) (hd : d ∈ grid n) : 0 < d ∧ d < 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨h0, h1⟩ := Finset.mem_Ioo.1 hi
  have h0' : (0:ℝ) < i := by exact_mod_cast h0
  have h1' : (i:ℝ) < n := by exact_mod_cast h1
  have hn := h0'.trans h1'
  exact ⟨by positivity, (div_lt_one hn).2 h1'⟩

theorem grid_nonempty {n : ℕ} (hn : 2 ≤ n) : (grid n).Nonempty :=
  Finset.Nonempty.image (⟨1, Finset.mem_Ioo.2 ⟨one_pos, by omega⟩⟩ : (Finset.Ioo 0 n).Nonempty) _

private theorem grid_symm {n : ℕ} {d : ℝ} (hd : d ∈ grid n) : 1 - d ∈ grid n := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨h0, h1⟩ := Finset.mem_Ioo.1 hi
  refine Finset.mem_image.2 ⟨n-i, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
  have hn : (n:ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                            exact_mod_cast this
  rw [Nat.cast_sub h1.le]; field_simp

private theorem grid_opt_aux {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ d ∈ grid n, a^3/d^2 + b^3/(1-d)^2 ≤ (a+b)^3/(1-2/n)^2 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hb := ha.trans_le hab
  set e := a/(a+b) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1/2 := by rw [he, div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hr : 0 < 1 - 2/(n:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hr1 : 1 - 2/(n:ℝ) ≤ 1 := by have : 0 ≤ 2/(n:ℝ) := by positivity
                                   linarith
  set i := ⌈n*e⌉₊ with hi
  have h1 : (n:ℝ)*e ≤ i := Nat.le_ceil _
  have h2 : (i:ℝ) < n*e + 1 := Nat.ceil_lt_add_one (by positivity)
  have hi0 : 0 < i := Nat.ceil_pos.2 (by positivity)
  have hin : (i:ℝ) < n := by nlinarith
  refine ⟨i/n, Finset.mem_image.2 ⟨i, Finset.mem_Ioo.2 ⟨hi0, by exact_mod_cast hin⟩, rfl⟩, ?_⟩
  have h3 : e ≤ (i:ℝ)/n := by rw [le_div_iff₀ (by linarith)]; linarith
  have h4 : (1-e)*(1-2/n) ≤ 1 - (i:ℝ)/n := by
    have h5 : (i:ℝ)/n ≤ e + 1/n := by rw [div_le_iff₀ (by linarith)]; field_simp; linarith
    have h6 : 0 < 1/(n:ℝ) := by positivity
    have h7 : (2:ℝ)/n = 2*(1/n) := by ring
    rw [h7]
    nlinarith
  have h8 : 0 < (1-e)*(1-2/(n:ℝ)) := mul_pos (by linarith) hr
  have h9 : e*(1-2/(n:ℝ)) ≤ i/n := (mul_le_of_le_one_right he0.le hr1).trans h3
  calc a^3/((i:ℝ)/n)^2 + b^3/(1-(i:ℝ)/n)^2
      ≤ a^3/(e*(1-2/(n:ℝ)))^2 + b^3/((1-e)*(1-2/(n:ℝ)))^2 := by gcongr
    _ = (a+b)^3/(1-2/n)^2 := by
        have h10 : 1 - e = b/(a+b) := by rw [he]; field_simp; ring
        rw [h10, he]
        field_simp

theorem grid_opt {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ d ∈ grid n, a^3/d^2 + b^3/(1-d)^2 ≤ (a+b)^3/(1-2/n)^2 := by
  rcases le_total a b with h | h
  · exact grid_opt_aux hn ha h
  · obtain ⟨d, hd, h1⟩ := grid_opt_aux hn hb h
    refine ⟨1-d, grid_symm hd, ?_⟩
    rw [sub_sub_cancel, add_comm, add_comm a b]; exact h1

theorem split_lower {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d) (hd1 : d < 1) :
    x^2 + y^2 + 6*(x*y) ≤ x^2/d^2 + y^2/(1-d)^2 := by
  have he := sub_pos.2 hd1
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  set e := 1-d with he'
  have hde : d + e = 1 := by rw [he']; ring
  have h1 : 0 ≤ x*y := mul_nonneg hx hy
  have h2 : d*e ≤ 1/4 := by nlinarith [sq_nonneg (d-e)]
  have hp : 0 < d*e := mul_pos hd he
  set α := e^2*(1-d^2) with hα
  set β := d^2*(1-e^2) with hβ
  have hαp : 0 < α := mul_pos (by positivity) (by nlinarith)
  have h3 : 9*(d*e)^4 ≤ α*β := by
    have : α*β = (d*e)^3*(2+d*e) := by
      have hd2 : d = 1 - e := by linarith
      rw [hα, hβ, hd2]; ring
    rw [this]
    have := mul_nonneg (pow_pos hp 3).le (show 0 ≤ 2 - 8*(d*e) by linarith)
    nlinarith
  have h4 : 0 ≤ α*(α*x^2 + β*y^2 - 6*(d*e)^2*(x*y)) := by
    have : α*(α*x^2 + β*y^2 - 6*(d*e)^2*(x*y)) =
        (α*x - 3*(d*e)^2*y)^2 + (α*β - 9*(d*e)^4)*y^2 := by ring
    rw [this]
    have := mul_nonneg (sub_nonneg.2 h3) (sq_nonneg y)
    positivity
  have h5 := nonneg_of_mul_nonneg_right h4 hαp
  rw [← sub_nonneg]
  refine h5.trans_eq ?_
  rw [hα, hβ]; ring

end OracleCount.BrownianRange
