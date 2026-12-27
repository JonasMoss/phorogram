module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A deterministic certificate for CART on a block of length twice the optimal
equal-bin width. The noise sign is chosen so positive noise adds to the signal. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart
open Real

/-- Twice the standard deviation of the unit bridge. -/
def scale (p : ℝ) := √(4*p*(1-p))

theorem scale_bounds {p : ℝ} (hl : 1/4 ≤ p) (hr : p ≤ 3/4) :
    0.866 ≤ scale p ∧ scale p ≤ 1 := by
  have h : 3/4 ≤ 4*p*(1-p) := by nlinarith
  unfold scale
  constructor
  · exact (le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  · exact (sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg (p-1/2)]⟩

/-- If twice the bridge crosses this level, the normalized empirical
contrast beats the midpoint signal by at least √u. -/
theorem barrier {s u T : ℝ} (hs : 0.866 ≤ s) (hs' : s ≤ 1)
    (hu : 0 ≤ u) (hT : √(u+1/6) ≤ T) :
    √3 + √u ≤ √3*s + T/s := by
  have hp : 0 < s := by linarith
  have haux : 0 ≤ (1+s)/6 - 3*s^2*(1-s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (s - 0.866)),
      sq_nonneg (s - 0.866)]
  have hc : (s*√u + s*(1-s)*√3)^2 ≤ u+1/6 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+s by positivity)
    have h := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg ((1+s)*√u-s^2*√3))
    calc
      _ ≤ (1+s)*(s*√u+s*(1-s)*√3)^2 +
          ((1-s)*((1+s)*√u-s^2*√3)^2 + ((1+s)/6-3*s^2*(1-s))) :=
        le_add_of_nonneg_right (add_nonneg h haux)
      _ = _ := by
        linear_combination (1+s) * (sq_sqrt hu) +
          s^2*(1-s) * (sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))
  have hb := (le_sqrt_of_sq_le hc).trans hT
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  linarith

/-- Remainder over root noise plus one unit of bias, after perfect pruning.
Here s is the selected scale, z the selected signed standardized noise. -/
def remainder (s z : ℝ) := min 3 (3 - 3*s^2 + z^2)

theorem remainder_range {s z : ℝ} (hs : 0.866 ≤ s) (hs' : s ≤ 1) :
    0 ≤ remainder s z ∧ remainder s z ≤ 3 := by
  exact ⟨le_min (by norm_num) (by nlinarith [sq_nonneg z]), min_le_left _ _⟩

theorem charge {s z u : ℝ} (hs : 0.866 ≤ s) (hs' : s ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 3)
    (h : (√3 + √u)^2 ≤ (√3*s+z)^2) : u ≤ remainder s z := by
  apply le_min hu'
  have hn := sqrt_nonneg (3:ℝ)
  have he : 0 ≤ √3*s := mul_nonneg hn (by linarith)
  have hv : √3 + √u ≤ |√3*s+z| := by
    rw [← sqrt_sq (show 0 ≤ √3 + √u by positivity), ← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt h
  have hz : √u ≤ |z| := by
    have h' := abs_add_le (√3*s) z
    rw [abs_of_nonneg he] at h'
    nlinarith
  have := pow_le_pow_left₀ (sqrt_nonneg u) hz 2
  rw [sq_sqrt hu, sq_abs] at this
  nlinarith

end OracleCount.Cart
