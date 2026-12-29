module
public import GridCounts.StableSlideReach
import Mathlib.Tactic

/-! # Comparing long runs and endpoint slides at two depths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Look for an edge at depth 17d and test rises in width at depth 16d.
Converting the time bound to the smaller unit multiplies the number
of slope predictions by 2^(8d), leaving exponential decay 2^(-4d)
before the polynomial factors.
-/

open Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def riseRange (d : ℕ) : ℝ := slideRange (17*d)*2^(8*d)

def riseLength (d : ℕ) : ℕ := 2*(4*(17*d)+1)^12

theorem riseRange_pos (d : ℕ) : 0 < riseRange d :=
  mul_pos (slideRange_pos _) (by positivity)

theorem riseLength_pos (d : ℕ) : 0 < riseLength d := by unfold riseLength; positivity

private theorem rise_poly {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (4*(17*(d:ℝ))+1)^16/2^d*K ≤ ε := by
  let A : ℝ := 69^16*K
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 16 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (div_pos hε hA))] with d hd h
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hl : 4*(17*(d:ℝ))+1 ≤ 69*d := by linarith only [hd']
  calc
    _ ≤ (69*(d:ℝ))^16/2^d*K := by gcongr
    _ = (d:ℝ)^16/2^d*A := by unfold A; rw [mul_pow]; ring
    _ ≤ ε := (le_div_iff₀ hA).mp h

theorem riseRange_span {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      (longSpan (17*d):ℝ)*(K*((slideLabels (riseRange d)).card+1))/2^(5*(16*d)) ≤ ε := by
  filter_upwards [rise_poly (by positivity : 0 < 200*K) hε] with d h
  let a := 4*(17*(d:ℝ))+1
  have ha : 1 ≤ a := by unfold a; linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hc : ((slideLabels (riseRange d)).card:ℝ)+1 ≤ 200*a^12*2^(8*d) := by
    refine (slideLabels_card (riseRange_pos d)).trans ?_
    have hm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=12) ha)
      (one_le_pow₀ (n:=8*d) (by norm_num : (1:ℝ) ≤ 2))
    unfold riseRange slideRange
    push_cast
    unfold a at *
    linarith only [hm]
  unfold longSpan
  push_cast
  change 2^(4*(17*d))*a^4*(K*((slideLabels (riseRange d)).card+1))/2^(5*(16*d)) ≤ ε
  calc
    _ ≤ (2:ℝ)^(4*(17*d))*a^4*(K*(200*a^12*2^(8*d)))/2^(4*(17*d)+8*d+d) := by
      gcongr
      · norm_num
      · omega
    _ = a^16/2^d*(200*K) := by rw [pow_add,pow_add _ (4*(17*d))]; field_simp
    _ ≤ ε := h

private theorem riseLength_small :
    ∀ᶠ d : ℕ in atTop, (riseLength d:ℝ)+1 ≤ 2^(8*d)/2 := by
  filter_upwards [rise_poly (by norm_num : (0:ℝ) < 6) zero_lt_one] with d h
  let a := 4*(17*(d:ℝ))+1
  have ha : 1 ≤ a := by unfold a; linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hm : a^16*6 ≤ 2^d := by
    rw [div_mul_eq_mul_div] at h
    exact (div_le_one (by positivity)).mp h
  unfold riseLength
  push_cast
  change 2*a^12+1 ≤ (2:ℝ)^(8*d)/2
  linarith only [hm,one_le_pow₀ (n:=12) ha,pow_le_pow_right₀ ha (show 12 ≤ 16 by decide),
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show d ≤ 8*d by omega)]

theorem riseLength_le_longSpan : ∀ᶠ d : ℕ in atTop, riseLength d ≤ longSpan (17*d) := by
  filter_upwards [riseLength_small] with d h
  have hm : (riseLength d:ℝ) ≤ 2^(8*d) := by linarith only [h,Nat.cast_nonneg (α:=ℝ) (riseLength d)]
  have hn : riseLength d ≤ 2^(8*d) := by exact_mod_cast hm
  exact hn.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 8*d ≤ 4*(17*d) by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem riseLength_gap :
    ∀ᶠ d : ℕ in atTop, 2^(8*(16*d))*((riseLength d:ℝ)+1) ≤ (2:ℝ)^(8*(17*d))/2 := by
  filter_upwards [riseLength_small] with d h
  rw [show 8*(17*d) = 8*(16*d)+8*d by omega,pow_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end OracleCount.GridCone
