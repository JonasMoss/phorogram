import Mathlib
import Oracle

/-! Grid selection from a deterministic risk envelope. p = 2 min(s,k+1). -/
namespace Phorograms
open Real

noncomputable section
def envelope (A B n p x : ℝ) := A * x ^ (-p) + B * x / n
def optimum (A B n p : ℝ) := (p * A * n / B) ^ (1 / (p + 1))
def cells (n p : ℝ) := ⌈n ^ (1 / (p + 1))⌉₊

variable {A B n p x : ℝ}

private lemma tangent {t : ℝ} (ht : 0 < t) (hx : 0 < x) (q : ℝ) :
    t ^ q * (1 + (log x - log t) * q) ≤ x ^ q := by
  rw [rpow_def_of_pos ht, rpow_def_of_pos hx]
  calc
    _ ≤ exp (log t * q) * exp ((log x - log t) * q) := by
      gcongr
      rw [add_comm]
      exact add_one_le_exp _
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Strict global minimum of the continuous upper bound. -/
theorem optimum_strict (ha : 0 < A) (hb : 0 < B) (hn : 0 < n) (hp : 0 < p)
    (hx : 0 < x) (hne : x ≠ optimum A B n p) :
    envelope A B n p (optimum A B n p) < envelope A B n p x := by
  let t := optimum A B n p
  have ht : 0 < t := by unfold t optimum; positivity
  have root : t ^ (p + 1) = p * A * n / B := by
    unfold t optimum
    rw [← rpow_mul (by positivity), one_div, inv_mul_cancel₀ (by positivity), rpow_one]
  have balance : B * t / n = p * A * t ^ (-p) := by
    rw [rpow_add ht, rpow_one] at root
    rw [rpow_neg ht.le]
    have htp : 0 < t ^ p := by positivity
    field_simp at root ⊢
    nlinarith
  have hlog : log x - log t ≠ 0 := by
    intro he
    apply hne
    change x = t
    simpa [exp_log hx, exp_log ht] using congrArg exp (sub_eq_zero.mp he)
  have step : t * (1 + (log x - log t)) < x := by
    rw [add_comm]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (add_one_lt_exp hlog) ht)
    rw [exp_sub, exp_log hx, exp_log ht]
    field_simp
  unfold envelope
  change A * t ^ (-p) + B * t / n < _
  calc
    _ = A * (t ^ (-p) * (1 + (log x - log t) * (-p))) +
        B * (t * (1 + (log x - log t))) / n := by
          rw [← mul_assoc B, mul_div_right_comm (B * t), balance]
          ring
    _ < _ := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (tangent ht hx (-p)) ha.le)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left step hb) hn)

/-- Round the unit-scale grid up. No asymptotic rounding convention is needed. -/
theorem grid_rate (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : 1 ≤ n) (hp : 0 < p)
    (risk : ℕ → ℝ)
    (bound : ∀ m : ℕ, 1 ≤ m → risk m ≤ envelope A B n p m) :
    risk (cells n p) ≤ (A + 2 * B) * n ^ (-p / (p + 1)) := by
  let a := 1 / (p + 1)
  let y := n ^ a
  let m := cells n p
  have hn' : 0 < n := by linarith
  have hy : 1 ≤ y := Real.one_le_rpow hn (by unfold a; positivity)
  have hm : y ≤ (m : ℝ) := Nat.le_ceil y
  have hm1 : 1 ≤ (m : ℝ) := hy.trans hm
  have hm2 : (m : ℝ) ≤ 2 * y := by
    have h : (m : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ y)
    linarith
  have he : y ^ (-p) = n ^ (-p / (p + 1)) := by
    unfold y a
    rw [← rpow_mul hn'.le]
    congr 1
    ring
  have hf : y / n = n ^ (-p / (p + 1)) := by
    unfold y a
    rw [← Real.rpow_sub_one hn'.ne']
    congr 1
    field_simp
    ring
  apply (bound m (by exact_mod_cast hm1)).trans
  unfold envelope
  calc
    _ ≤ A * y ^ (-p) + B * (2 * y) / n := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_nonpos (by linarith) hm (by linarith)) ha
      · gcongr
    _ = _ := by rw [he, mul_left_comm B, mul_div_assoc, mul_div_assoc B, hf]; ring

/-- For a fixed sample size, assume the squared bias and variance bounds
from the analytic theorem. The grid uses m cells, hence m+1 endpoints. -/
theorem phorogram_rate (k : ℕ) {s : ℝ} (hs : 0 < s)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : 1 ≤ n)
    (risk biasSq variance : ℕ → ℝ)
    (oracle : ∀ m, 1 ≤ m → risk m ≤ biasSq m + variance m)
    (approximation : ∀ m : ℕ, 1 ≤ m →
      biasSq m ≤ A * (m : ℝ) ^ (-(2 * min s ((k : ℝ) + 1))))
    (estimation : ∀ m : ℕ, 1 ≤ m → variance m ≤ B * m / n) :
    let β := min s ((k : ℝ) + 1)
    risk (cells n (2 * β)) ≤ (A + 2 * B) * n ^ (-(2 * β) / (2 * β + 1)) := by
  dsimp only
  apply grid_rate ha hb hn (by positivity) risk
  intro m hm
  exact (oracle m hm).trans (add_le_add (approximation m hm) (estimation m hm))

open MeasureTheory ProbabilityTheory

/-- Risk at the selected grid. Only one model, at that grid size, is needed.
The two approximation-theoretic inputs are a feasible competitor and a
bound on the sum of squared coordinate evaluations. -/
theorem selected_risk {E Ω ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {N : ℕ} (hn : 0 < N) (hp : 0 < p) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {e : ι → E} (he : Orthonormal ℝ e) {X : ι → Fin N → Ω → ℝ}
    (h : ∀ j i, MemLp (X j i) 2 μ)
    (hi : ∀ j, Pairwise fun i l => IndepFun (X j i) (X j l) μ)
    (lev : ∀ i, ∀ᵐ ω ∂μ, ∑ j, (X j i ω)^2 ≤ B * (cells N p : ℝ))
    {K : Set E} (hK : Convex ℝ K) (hc : IsComplete K)
    {g f : E} (hg : g ∈ K) (bias : ‖g-f‖ ^ 2 ≤ A * (cells N p : ℝ) ^ (-p))
    (est : Ω → E) (hv : ∀ ω, est ω ∈ K)
    (fit : ∀ ω, IsMinOn (contrast (f + noise μ e X ω)) K (est ω)) :
    (∫ ω, ‖est ω - f‖ ^ 2 ∂μ) ≤ (A + 2 * B) * (N : ℝ) ^ (-p / (p + 1)) := by
  have meas := fit_loss_measurable h hK hc hg est hv fit
  have risk := (risk_oracle he h hi hn _ (variance_from_leverage h _ lev)
    hK hg est hv fit meas).2
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  exact (risk.trans (add_le_add_left bias _)).trans
    (grid_rate ha hb hn' hp (fun m => envelope A B N p m) (fun _ _ => le_rfl))

end
end Phorograms
