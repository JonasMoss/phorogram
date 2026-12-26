module
public import Penalised.FastRareTransfer
import Mathlib.Tactic

/-! Aggregation after averaging the grid phase and minimisation of the
limiting offset profile. The stochastic tile bounds remain hypotheses. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CurveAudit
open Filter Topology Real

/-- The upper estimate trims the selected marks. The lower estimate trims
the competing interfaces. Errors are relative to the rare probability. -/
theorem rare_rate {M ρ θ : ℕ → ℝ} {A : ℝ}
    (hr : ∀ᶠ n in atTop, 0 < ρ n) (ht : Tendsto θ atTop (𝓝 1))
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, θ n * M n ≤ (A + ε) * ρ n)
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, θ n * (A - ε) * ρ n ≤ M n) :
    Tendsto (fun n => M n / ρ n) atTop (𝓝 A) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · let ε := (A - a) / 2
    have h : a < 1 * (A - ε) := by dsimp [ε]; linarith
    filter_upwards [hr, lower ε (by dsimp [ε]; linarith),
      (ht.mul_const (A - ε)).eventually (lt_mem_nhds h)] with n hn hl hx
    exact lt_of_lt_of_le hx ((le_div_iff₀ hn).2 hl)
  · let ε := (b - A) / 2
    have h : A + ε < 1 * b := by dsimp [ε]; linarith
    filter_upwards [hr, upper ε (by dsimp [ε]; linarith),
      (ht.mul_const b).eventually (lt_mem_nhds h), ht.eventually (lt_mem_nhds zero_lt_one)]
      with n hn hu hx hp
    apply lt_of_mul_lt_mul_left _ (le_of_lt hp)
    rw [← mul_div_assoc]
    exact lt_of_le_of_lt ((div_le_iff₀ hn).2 hu) hx

def offsetRisk (A b s : ℝ) := b * s + A * (exp (-s / 2) - 1)

/-- Strict global minimum of the proposed second-order risk difference. -/
theorem offset_min {A b s : ℝ} (ha : 0 < A) (hb : 0 < b)
    (hs : s ≠ 2 * log (A / (2*b))) :
    offsetRisk A b (2 * log (A / (2*b))) < offsetRisk A b s := by
  let t := 2 * log (A / (2*b))
  have ht : A * exp (-t / 2) = 2*b := by
    rw [show -t / 2 = -log (A / (2*b)) by dsimp [t]; ring, exp_neg,
      exp_log (by positivity)]
    field_simp
  have h := mul_lt_mul_of_pos_left
    (add_one_lt_exp (show (t-s)/2 ≠ 0 by intro he; apply hs; change s = t; linarith))
    (show 0 < 2*b by positivity)
  have he : A * exp (-s / 2) = 2*b * exp ((t-s)/2) := by
    rw [← ht, mul_assoc, ← exp_add]
    congr 2
    ring
  change offsetRisk A b t < _
  unfold offsetRisk
  linarith

/-- Linear long-bin increment plus the exponentially rare short contribution.
This is the surrogate risk, with the constant long-bin term removed. -/
def priceRisk (L A b price : ℝ) :=
  b * (price - L) / L + A * exp (-(price - (L + 5/3 * log L)) / 2)

theorem priceRisk_center {L : ℝ} (hL : 0 < L) (A b s : ℝ) :
    L * priceRisk L A b (L + 11/3 * log L + s) =
      b * (11/3 * log L) + A + offsetRisk A b s := by
  unfold priceRisk offsetRisk
  rw [show -((L + 11/3 * log L + s) - (L + 5/3 * log L)) / 2 =
      -log L + -s / 2 by ring, exp_add, exp_neg, exp_log hL]
  field_simp
  ring

/-- Exact price optimum of the surrogate on the doubled score scale. -/
theorem priceRisk_min {L A b price : ℝ} (hL : 0 < L) (ha : 0 < A) (hb : 0 < b)
    (hp : price ≠ L + 11/3 * log L + 2 * log (A / (2*b))) :
    priceRisk L A b (L + 11/3 * log L + 2 * log (A / (2*b))) <
      priceRisk L A b price := by
  let s := price - (L + 11/3 * log L)
  have eq : price = L + 11/3 * log L + s := by dsimp [s]; ring
  have hs : s ≠ 2 * log (A / (2*b)) := by
    intro h
    apply hp
    exact eq.trans (by rw [h])
  apply lt_of_mul_lt_mul_left _ hL.le
  rw [eq, priceRisk_center hL, priceRisk_center hL]
  exact add_lt_add_right (offset_min ha hb hs) _

end OracleCount.Penalised.Extreme.Fast.CurveAudit
