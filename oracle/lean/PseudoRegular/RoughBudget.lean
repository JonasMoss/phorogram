module

public import PseudoRegular.PhaseNet
import Mathlib.Tactic

open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- Probability budget for all counts. The weight telescopes as the
count increases, even with no bound on the number of grid atoms. -/
theorem rough_budget :
    ∀ᶠ L : ℝ in atTop, ∀ q t : ℝ, 0 ≤ q → 1 ≤ t →
      let B := 1+binRate+q/L
      let u := 100*(log (L+q)+t)
      1 ≤ u ∧ (phaseNetSize B L ^ 2 + phaseNetSize B L) * exp (-u) ≤
        exp (-t) * (1/(q+1)-1/(q+2)) := by
  let D := phaseNetSize (1+binRate) 1
  have hv := binRate_pos
  have hc : 0 < D := by unfold D phaseNetSize; positivity
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (D^2+D)] with L hL hD
  intro q t hq ht
  let x := L + q
  let B := 1+binRate+q/L
  let N := phaseNetSize B L
  have h0 : 0 < L := by linarith
  have hx : 1 ≤ x := by unfold x; linarith
  have hx' := zero_lt_one.trans_le hx
  have hn : 0 < N := by unfold N phaseNetSize B; positivity
  have hb : B*L ≤ (1+binRate)*x := by
    unfold B x
    rw [add_mul,div_mul_cancel₀ _ h0.ne']
    nlinarith
  have hn' : N ≤ D*x^5 := by
    unfold N phaseNetSize
    rw [mul_assoc 100, mul_assoc 110]
    calc
      _ ≤ 100*((1+binRate)*x)*(110*((1+binRate)*x))^4 := by gcongr
      _ = D*x^5 := by unfold D phaseNetSize; ring
  have hn'' : N^2 + N ≤ (D^2+D)*x^10 := by
    rw [add_mul]
    refine add_le_add ?_ (hn'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (by decide : 5 ≤ 10)) hc.le))
    exact (pow_le_pow_left₀ hn.le hn' 2).trans_eq (by ring)
  have hpoly : (N^2+N)*((q+1)*(q+2)) ≤ x^100 := by
    have h1 : D^2+D ≤ x := by unfold x; linarith
    have h2 : q+1 ≤ x := by unfold x; linarith
    have h3 : q+2 ≤ x := by unfold x; linarith
    calc
      _ ≤ ((D^2+D)*x^10)*((q+1)*(q+2)) := by gcongr
      _ ≤ (x*x^10)*(x*x) := by gcongr
      _ = x^13 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  refine ⟨by change 1 ≤ 100*(log x+t); linarith [log_nonneg hx],?_⟩
  change (N^2+N)*exp (-(100*(log x+t))) ≤ _
  have he : exp (100*log x) = x^100 := by
    simpa [exp_log hx'] using exp_natCast_mul 100 (log x)
  rw [show 1/(q+1)-1/(q+2) = 1/((q+1)*(q+2)) by field_simp; ring]
  calc
    _ ≤ (N^2+N) * exp (-t + -(100*log x)) := by
      gcongr
      linarith
    _ = exp (-t) * ((N^2+N) / x^100) := by
      rw [exp_add,exp_neg (100*log x),he,div_eq_mul_inv,mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact hpoly

end OracleCount.PseudoRegular
