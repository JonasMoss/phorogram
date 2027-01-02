module
public import GridCounts.CostRatePrice
import Mathlib.Tactic

/-! # From a bound on the bin count to the window cost rate

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
The constant is independent of the number of bins, mesh, window
length, price, and the two error tolerances.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {D R C β₀ L w K β ω u : ℝ} {n : ℕ}

private theorem step_target_rate {a : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w) (hw' : w ≤ 2*R)
    (hK : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ β₀*K) (hω : 0 ≤ ω) (hω' : ω ≤ 1) :
    ω*w*(D^2*w^3+a+w)+w*(ω*w)^2 ≤ (2*R*(D^2*(2*R)^3+β₀+2*R)+(2*R)^3)*K*ω := by
  have hk := zero_lt_one.trans_le hK
  have hc : D^2*w^3+a+w ≤ (D^2*(2*R)^3+β₀+2*R)*K := by
    rw [add_mul,add_mul]
    refine add_le_add (add_le_add ?_ ha') (hw'.trans (le_mul_of_one_le_right (by positivity) hK))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hw' 3) (sq_nonneg D)).trans
      (le_mul_of_one_le_right (by positivity) hK)
  calc
    _ = ω*w*(D^2*w^3+a+w)+w^3*ω^2 := by ring
    _ ≤ ω*(2*R)*((D^2*(2*R)^3+β₀+2*R)*K)+((2*R)^3*K)*ω := by
      refine add_le_add (mul_le_mul (by gcongr) hc (by positivity) (by positivity)) ?_
      exact mul_le_mul ((pow_le_pow_left₀ hw hw' 3).trans
        (le_mul_of_one_le_right (by positivity) hK)) (sq_le hω hω') (by positivity) (by positivity)
    _ = _ := by ring

private theorem step_path_rate {a b : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hw' : w ≤ 2*R) (hK : 1 ≤ K) (hu : 0 ≤ u) (hb : 0 ≤ b) (ha : a ≤ √(2*β₀)*K*b) :
    4*(C*u)*(6*D*w+a) ≤ (4*C*(6*D*(2*R)+√(2*β₀)))*K*(u*(1+b)) := by
  have hk := zero_lt_one.trans_le hK
  have hkb : 1 ≤ K*(1+b) := one_le_mul_of_one_le_of_one_le hK (le_add_of_nonneg_right hb)
  calc
    _ ≤ 4*(C*u)*(6*D*(2*R)*(K*(1+b))+√(2*β₀)*K*(1+b)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hkb))
        (ha.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)))
    _ = _ := by ring

theorem stepError_rate (hD : 0 ≤ D) (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 0 ≤ β₀) :
    ∃ H > (0:ℝ), ∀ {L w K β ω u : ℝ} {n : ℕ},
      1 ≤ L → 0 ≤ w → w ≤ 2*R → 1 ≤ K → (n:ℝ) ≤ K*L^((1:ℝ)/5) →
      |β| ≤ β₀ → 0 ≤ ω → ω ≤ 1 → 0 ≤ u →
      stepError D w (β*L^(-(6:ℝ)/5)) L (C*u) ω n ≤ H*K*stepRate L β u ω := by
  let A := 2*R*(D^2*(2*R)^3+β₀+2*R)+(2*R)^3
  let B := 4*C*(6*D*(2*R)+√(2*β₀))
  let H := A+B+16*C^2+1
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨H,by unfold H; positivity,?_⟩
  intro L w K β ω u n hL hw hw' hK hn hβ hω hω' hu
  have hl := zero_lt_one.trans_le hL
  have hk := zero_lt_one.trans_le hK
  have hδ : 0 ≤ if β = 0 then (0:ℝ) else L^((1:ℝ)/10) := by split <;> positivity
  have ht := step_target_rate (D := D) hR hw hw' hK (by positivity)
    (step_price_cost hL hK hn hβ) hω hω'
  have hp := step_path_rate hD hR hC hw' hK hu hδ (step_price_variation hL hK hn hβ)
  have hq : 16*(C*u)^2*L*n ≤ (16*C^2)*K*(L^((6:ℝ)/5)*u^2) := by
    rw [mul_assoc _ L]
    exact (mul_le_mul_of_nonneg_left (step_count_mesh hL hn) (by positivity)).trans_eq (by ring)
  have ha : A ≤ H := by unfold H; linarith [sq_nonneg C]
  have hb' : B ≤ H := by unfold H; linarith [sq_nonneg C]
  have hc : 16*C^2 ≤ H := by unfold H; linarith
  unfold stepError stepRate
  rw [mul_add (H*K),mul_add (H*K) ω,add_comm (H*K*ω),add_right_comm (H*K*_) (H*K*ω)]
  exact add_le_add (add_le_add
    (hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hk.le) (by positivity)))
    (hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hk.le) (by positivity))))
    (ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hk.le) hω))

end OracleCount.GridCone
