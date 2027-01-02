module
public import Penalised.FastRareRate
import Mathlib.Tactic

/-! Long-bin response on a slope. The cell coordinate is length divided
by the reference spacing. Stochastic regularity is a separate input. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse
open Filter Topology

def defect (z : ℝ) := (z - 1)^2 * (z + 2) / 2

theorem defect_lower {z : ℝ} (hz : 0 ≤ z) : (z - 1)^2 ≤ defect z := by
  unfold defect
  nlinarith [mul_nonneg (sq_nonneg (z-1)) hz]

/-- At target width ratio t the price ratio is t³. -/
theorem cell (t z : ℝ) :
    z^3 / 2 + t^3 = 3 * t^2 * z / 2 + (z-t)^2 * (z+2*t) / 2 := by ring

theorem weighted_identity {ι : Type*} (S : Finset ι) (w z : ι → ℝ) :
    (∑ i ∈ S, w i * (z i ^ 3 / 2)) =
      3 / 2 * (∑ i ∈ S, w i * z i) - (∑ i ∈ S, w i) +
        ∑ i ∈ S, w i * defect (z i) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold defect
  ring

/-- Absorb a quarter-power stochastic gain. Here y is the fourth root of
the mean squared spacing error, and a³ bounds the gain coefficient. -/
theorem absorb {y a : ℝ} (ha : 0 < a) (h : y^4 ≤ a^3*y + a^4) :
    y ≤ 2*a := by
  by_contra! hy
  have h1 : (2*a)^3 ≤ y^3 := by gcongr
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ y by linarith)
  have h3 := mul_lt_mul_of_pos_left hy (show 0 < a^3 by positivity)
  nlinarith [show 0 < a^4 by positivity]

/-- The weighted mean displacement is controlled by the cubic defect. -/
theorem count_bound {ι : Type*} (S : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 ≤ z i) :
    ((∑ i ∈ S, w i * z i) - ∑ i ∈ S, w i)^2 ≤
    (∑ i ∈ S, w i) * ∑ i ∈ S, w i * defect (z i) := by
  let u := fun i => Real.sqrt (w i)
  let v := fun i => u i * (z i - 1)
  have h := Finset.sum_mul_sq_le_sq_mul_sq S u v
  have hu (i) (hi : i ∈ S) : u i ^ 2 = w i := Real.sq_sqrt (hw i hi)
  rw [← Finset.sum_sub_distrib]
  have he : (∑ i ∈ S, (w i * z i - w i)) = ∑ i ∈ S, u i * v i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [v]
    rw [← mul_assoc, ← sq, hu i hi]
    ring
  rw [he]
  refine h.trans ?_
  rw [Finset.sum_congr (s₂ := S) rfl hu]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Finset.sum_nonneg hw)
  intro i hi
  dsimp [v]
  rw [mul_pow, hu i hi]
  exact mul_le_mul_of_nonneg_left (defect_lower (hz i hi)) (hw i hi)

/-- H is scaled long risk, N weighted count, D cubic defect, and e the
centred approximation error after removing the common variance term. -/
theorem response_iff {L s H H₀ N N₀ D D₀ e e₀ : ℕ → ℝ} {T b : ℝ}
    (h : ∀ n, L n * H n = L n * (3/2*T - N n + D n) + T + e n)
    (h₀ : ∀ n, L n * H₀ n = L n * (3/2*T - N₀ n + D₀ n) + T + e₀ n)
    (he : Tendsto e atTop (𝓝 0)) (he₀ : Tendsto e₀ atTop (𝓝 0)) :
    Tendsto (fun n => (L n * (H n - H₀ n) - b * s n) / (1 + |s n|)) atTop (𝓝 0) ↔
    Tendsto (fun n => (L n * ((N₀ n - D₀ n) - (N n - D n)) - b * s n) /
      (1 + |s n|)) atTop (𝓝 0) := by
  have herr : Tendsto (fun n => (e n - e₀ n) / (1 + |s n|)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n => |e n - e₀ n|) atTop
      (𝓝 0) by simpa using (he.sub he₀).abs)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + |s n| by positivity)]
    exact div_le_self (abs_nonneg _) (by simp)
  constructor
  · intro hh
    have ht := hh.sub herr
    rw [sub_zero] at ht
    refine ht.congr (fun n => ?_)
    rw [mul_sub, h n, h₀ n]
    ring
  · intro hh
    have ht := hh.add herr
    rw [add_zero] at ht
    refine ht.congr (fun n => ?_)
    rw [mul_sub (L n) (H n), h n, h₀ n]
    ring

/-- If the rare exponential is bounded by K times the spacing error,
the price is above the 7/3 logarithmic threshold with explicit losses. -/
theorem lower_window {L price K : ℝ} (hl : 0 < Real.log L) (hk : 0 < K)
    (h : Real.exp (-(price - (L + 5/3 * Real.log L)) / 2) ≤
      K * Real.log L * Real.exp (-Real.log L / 3)) :
    L + 7/3 * Real.log L - 2 * Real.log (Real.log L) - 2 * Real.log K ≤ price := by
  have hm := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hk.ne' hl.ne', Real.log_exp] at hm
  linarith

/-- Sum the costs of translating right children at one depth. The weight
is node size, y bounds cost per item in units of the modulus coefficient,
and a is a positive upper bound on the global fourth root error. -/
theorem translation_level {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {a : ℝ} (ha : 0 < a)
    (h : ∑ i ∈ S, w i * (y i)^4 ≤ a^4 * ∑ i ∈ S, w i) :
    ∑ i ∈ S, w i * y i ≤ a * ∑ i ∈ S, w i := by
  have hb : 4*a^3 * (∑ i ∈ S, w i * y i) ≤
      (∑ i ∈ S, w i * (y i)^4) + 3*a^4 * ∑ i ∈ S, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hp := mul_nonneg (hw i hi)
      (mul_nonneg (sq_nonneg (y i - a)) (add_nonneg (sq_nonneg (y i + a))
        (show 0 ≤ 2*a^2 by positivity)))
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 4*a^3 by positivity)
  linarith

end OracleCount.Penalised.Extreme.Fast.LongResponse
