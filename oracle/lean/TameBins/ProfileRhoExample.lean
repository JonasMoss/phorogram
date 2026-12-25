module

public import TameBins.ProfileLawInterface
public import TameBins.ExampleIndex
import Mathlib.Tactic

/-!
# Example densities for the functions `ρ`

`ex s x = (s - 1) / (x log^s x)` for `x ≥ e`. With `z = 0` the strength is `n (s - 1) / log^s x`,
and `n` times the mass to the right of `x` is `amp s n * strength ^ (1 - 1 / s)`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Rho
open Real (exp log)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place Frame)

variable {s x y lam lam₀ lam₁ M : ℝ} {n : ℕ}

/-- The density `(s - 1) / (x log^s x)` on `[e, ∞)`. -/
def ex (s : ℝ) : ℝ → ℝ := (Ici (exp 1)).indicator fun x => (s - 1) / (x * log x ^ s)

/-- `n` times the mass of the places with strength less than one. -/
def amp (s : ℝ) (n : ℕ) : ℝ := n * (n * (s - 1)) ^ (-(1 - 1 / s))

/-- The place with strength `lam`. -/
def spot (s : ℝ) (n : ℕ) (lam : ℝ) : ℝ := exp ((n * (s - 1) / lam) ^ (1 / s))

theorem facts (hx : exp 1 ≤ x) : 0 < x ∧ 1 ≤ log x ∧ 0 < log x := by
  have h1 : 1 ≤ log x := one_le_log hx
  exact ⟨(Real.exp_pos 1).trans_le hx, h1, one_pos.trans_le h1⟩

theorem ex_of_mem (hx : exp 1 ≤ x) : ex s x = (s - 1) / (x * log x ^ s) := indicator_of_mem hx _

theorem ex_primitive (hx : exp 1 ≤ x) :
    HasDerivAt (fun x => -(log x ^ (1 - s))) ((s - 1) / (x * log x ^ s)) x := by
  obtain ⟨h0, -, h2⟩ := facts hx
  refine (((Real.hasDerivAt_log h0.ne').rpow_const (.inl h2.ne')).neg).congr_deriv ?_
  rw [show 1 - s - 1 = -s by ring, Real.rpow_neg h2.le]
  field_simp
  ring

theorem lim_primitive (hs : 1 < s) : Tendsto (fun x => -(log x ^ (1 - s))) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (sub_pos.2 hs)).comp Real.tendsto_log_atTop).neg
  simpa [Function.comp_def] using h

theorem density_ex (hs : 1 < s) : Density (ex s) := by
  refine density_of_primitive (G := fun x => -(log x ^ (1 - s))) (m := 0) (by fun_prop)
    (fun x hx => ex_primitive hx) (fun x hx => ?_) (lim_primitive hs) (by simp)
  obtain ⟨h0, -, h2⟩ := facts hx
  have := sub_pos.2 hs
  positivity

theorem ex_pos (hs : 1 < s) (hx : exp 1 ≤ x) : 0 < ex s x := by
  obtain ⟨h0, -, h2⟩ := facts hx
  have := sub_pos.2 hs
  rw [ex_of_mem hx]; positivity

theorem ex_smooth : ContDiffOn ℝ 1 (ex s) (Ioi (exp 1)) := by
  refine ContDiffOn.congr (f := fun x => (s - 1) / (x * log x ^ s)) (fun x hx => ?_)
    fun x hx => ex_of_mem (le_of_lt hx)
  obtain ⟨h0, -, h2⟩ := facts (le_of_lt hx)
  refine ContDiffAt.contDiffWithinAt (contDiffAt_const.div (contDiffAt_id.mul
    ((Real.contDiffAt_log.2 h0.ne').rpow_const_of_ne h2.ne')) ?_)
  have := Real.rpow_pos_of_pos h2 s
  positivity

theorem ex_anti (hs : 1 < s) : AntitoneOn (ex s) (Ici (exp 1)) := fun x hx y hy hxy => by
  obtain ⟨h0, -, h2⟩ := facts hx
  have := sub_pos.2 hs
  rw [ex_of_mem hx, ex_of_mem hy]
  have h3 := Real.log_le_log h0 hxy
  have h4 : log x ^ s ≤ log y ^ s := Real.rpow_le_rpow h2.le h3 (by linarith)
  have := Real.rpow_pos_of_pos h2 s
  have h5 := h0.trans_le hxy
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)

theorem strength_ex (hx : exp 1 ≤ x) : strength (ex s) n 0 x = n * (s - 1) / log x ^ s := by
  obtain ⟨h0, -, h2⟩ := facts hx
  have := Real.rpow_pos_of_pos h2 s
  rw [strength, ex_of_mem hx, sub_zero]
  field_simp

theorem strength_lt (hs : 1 < s) (hn : 1 ≤ n) (hx : exp 1 ≤ x) (hxy : x < y) :
    strength (ex s) n 0 y < strength (ex s) n 0 x := by
  obtain ⟨h0, -, h2⟩ := facts hx
  rw [strength_ex hx, strength_ex (hx.trans hxy.le)]
  have h3 := Real.rpow_lt_rpow h2.le (Real.log_lt_log h0 hxy) (by linarith : 0 < s)
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have := sub_pos.2 hs
  exact div_lt_div_of_pos_left (by positivity) (Real.rpow_pos_of_pos h2 s) h3

theorem strength_lt_iff (hs : 1 < s) (hn : 1 ≤ n) (hx : exp 1 ≤ x) (hy : exp 1 ≤ y) :
    strength (ex s) n 0 y < strength (ex s) n 0 x ↔ x < y := by
  refine ⟨fun h => ?_, strength_lt hs hn hx⟩
  by_contra! h1
  rcases h1.eq_or_lt with h2 | h2
  · rw [h2] at h; exact h.false
  · exact h.not_gt (strength_lt hs hn hy h2)

theorem strength_pos (hs : 1 < s) (hn : 1 ≤ n) (hx : exp 1 ≤ x) : 0 < strength (ex s) n 0 x := by
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have := (facts hx).1
  have := ex_pos hs hx
  rw [strength, sub_zero]; positivity

theorem le_spot (hs : 1 < s) (hl : 0 < lam) (h : lam ≤ n * (s - 1)) : exp 1 ≤ spot s n lam :=
  Real.exp_le_exp.2 (Real.one_le_rpow ((one_le_div hl).2 h) (by positivity))

theorem strength_spot (hs : 1 < s) (hl : 0 < lam) (h : lam ≤ n * (s - 1)) :
    strength (ex s) n 0 (spot s n lam) = lam := by
  have h0 : 0 < n * (s - 1) := hl.trans_le h
  rw [strength_ex (le_spot hs hl h), spot, Real.log_exp, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel (by linarith), Real.rpow_one, div_div_cancel₀ h0.ne']

theorem spot_strength (hs : 1 < s) (hn : 1 ≤ n) (hx : exp 1 ≤ x) :
    spot s n (strength (ex s) n 0 x) = x := by
  obtain ⟨h0, -, h2⟩ := facts hx
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have := sub_pos.2 hs
  rw [strength_ex hx, spot, div_div_cancel₀ (by positivity), ← Real.rpow_mul h2.le,
    mul_one_div_cancel (by linarith), Real.rpow_one, Real.exp_log h0]

theorem amp_pos (hs : 1 < s) (hn : 1 ≤ n) : 0 < amp s n := by
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have := sub_pos.2 hs
  unfold amp; positivity

/-- The mass to the right of `x`. -/
theorem amp_eq (hs : 1 < s) (hn : 1 ≤ n) (hx : exp 1 ≤ x) :
    n * log x ^ (1 - s) = amp s n * strength (ex s) n 0 x ^ (1 - 1 / s) := by
  obtain ⟨h0, -, h2⟩ := facts hx
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have := sub_pos.2 hs
  have h5 : 0 < n * (s - 1) := by positivity
  have h6 := Real.rpow_pos_of_pos h5 (1 - 1 / s)
  rw [strength_ex hx, amp, Real.div_rpow h5.le (by positivity), ← Real.rpow_mul h2.le,
    Real.rpow_neg h5.le, show s * (1 - 1 / s) = -(1 - s) by field_simp; ring, Real.rpow_neg h2.le]
  field_simp

theorem amp_growth (hs : 1 < s) (n : ℕ) :
    amp s n = (s - 1) ^ (-(1 - 1 / s)) * (n : ℝ) ^ (1 / s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [amp, Nat.cast_zero, zero_mul, Real.zero_rpow (by positivity), mul_zero]
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have := sub_pos.2 hs
  rw [amp, Real.mul_rpow h4.le this.le, ← mul_assoc, mul_comm]
  congr 1
  nth_rw 1 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add h4]; congr 1; ring

theorem place_ex (hs : 1 < s) (hn : 1 ≤ n) (hy : exp 1 ≤ y) (hx : exp 1 ≤ x) :
    place (ex s) n y x = amp s n * strength (ex s) n 0 y ^ (1 - 1 / s) -
      amp s n * strength (ex s) n 0 x ^ (1 - 1 / s) := by
  have hsub : uIcc y x ⊆ Ici (exp 1) := fun t ht => (le_min hy hx).trans ht.1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x)
    (f := fun x => -(log x ^ (1 - s))) (f' := ex s)
    (fun t ht => by rw [ex_of_mem (hsub ht)]; exact ex_primitive (hsub ht))
    (density_ex hs).integrable.intervalIntegrable
  rw [place, h, ← amp_eq hs hn hy, ← amp_eq hs hn hx]; ring

theorem total_ex (hs : 1 < s) (hn : 1 ≤ n) (hy : exp 1 ≤ y) :
    n * ∫ x in seg y ⊤, ex s x = amp s n * strength (ex s) n 0 y ^ (1 - 1 / s) := by
  have h2 : seg y ⊤ = Ioi y := by ext x; simp [seg]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := y)
    (f := fun x => -(log x ^ (1 - s))) (f' := ex s)
    (fun t ht => by rw [ex_of_mem (hy.trans ht)]; exact ex_primitive (hy.trans ht))
    (density_ex hs).integrable.integrableOn (lim_primitive hs)
  rw [h2, h, ← amp_eq hs hn hy]; ring

end TameBins.Profile.Rho
