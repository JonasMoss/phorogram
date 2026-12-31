module
public import RegularSecond.AIC.Linear

/-! # Scaling the uniform concentration bounds
See oracle/notes/regular-ranking.md section 15.3. -/
open Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ}

def tiltRate (f f' : ℝ → ℝ) (n : ℕ) :=
  unitScale f f' n * n / bestCount f' n

theorem rate_small (hf : UnitH1 f f') {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < tiltRate f f' n ∧ tiltRate f f' n ≤ ε := by
  filter_upwards [unitScale_pos hf, eventually_gt_atTop 0,
    scale_small hf (show 0 < ε/2 by positivity)] with n hg hn h
  have a := bestCount_pos hf.nonuniform hn
  unfold tiltRate
  refine ⟨by positivity, (div_le_iff₀ a).mpr ?_⟩
  unfold floorRisk at h
  have b := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [mul_assoc (ε/2), div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at b
  nlinarith

theorem prices (hf : UnitH1 f f') : ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ n : ℕ in atTop,
    let x := 20*log n
    let q := unitScale f f' n * n
    let a := tiltRate f f' n
    1 ≤ x ∧ x^3 ≤ q ∧ x ≤ H*a*q ∧ q ≤ a*n ∧ 1 ≤ q := by
  let z := √(∫ x in (0:ℝ)..1, f x ^ 2)
  have hz : 0 < z := norm_pos_of hf
  have ha : 0 < slopeEnergy f' := hf.nonuniform
  refine ⟨1 + 80/z^2,by simpa using (show 0 ≤ 80/z^2 by positivity),?_⟩
  filter_upwards [log_le_bestCount ha,Noise.log_ge 1, eventually_gt_atTop 0,
    (tendsto_bestCount ha).eventually_ge_atTop (max (exp 1) (slopeEnergy f')),
    Noise.log_pow_le 6 (80^6/z^2 / (slopeEnergy f'/6)^(1/3:ℝ)) (by norm_num : (0:ℝ)<1/3)]
    with n hl hx hn hm h
  dsimp only
  set M := bestCount f' n
  have p := bestCount_pos ha hn
  have h1 : 1 ≤ log M := (le_log_iff_exp_le p).mpr ((le_max_left _ _).trans hm)
  have h2 : slopeEnergy f' ≤ M := (le_max_right _ _).trans hm
  have h3 : 1 ≤ M := (one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans ((le_max_left _ _).trans hm)
  have hm' : M ≤ n := by
    have hc : M^3 = slopeEnergy f' * n / 6 := bestCount_cube ha n
    apply le_of_mul_le_mul_left _ p
    nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n),pow_le_pow_right₀ h3
      (by decide : 2 ≤ 3)]
  let q := unitScale f f' n * n
  have eq : q = z * √(M * log M) := div_mul_cancel₀ _ (by positivity)
  have eq' : q^2 = z^2*(M*log M) := by rw [eq,mul_pow,sq_sqrt (by positivity : 0 ≤ M*log M)]
  have hq : 0 < q := by rw [eq]; positivity
  have h4 : (20*log n)^3 ≤ q := by
    have he : 80^6 * log n ^ 6 ≤ z^2*M := by
      rw [show M = _ from bestCount_eq ha n]
      field_simp at h
      linarith
    apply le_of_sq_le_sq _ hq.le
    rw [eq',← pow_mul,mul_pow]
    have u := mul_le_mul_of_nonneg_left h1 (show 0 ≤ z^2*M by positivity)
    norm_num at he ⊢
    linarith [pow_nonneg (log_natCast_nonneg n) 6]
  have hx' : 1 ≤ 20*log n := by linarith
  refine ⟨hx',h4,?_,?_,(one_le_pow₀ hx').trans h4⟩
  · change 20*log n ≤ (1+80/z^2)*(q/M)*q
    have e : (80/z^2)*(q/M)*q = 80*log M := by
      rw [show (80/z^2)*(q/M)*q = 80*q^2/(z^2*M) by ring,eq']
      field_simp
    rw [add_mul,add_mul, e]
    linarith [show 0 < 1*(q/M)*q by positivity]
  · change q ≤ q/M*n
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    exact mul_le_mul_of_nonneg_left hm' hq.le

theorem radius_le {x a q F H : ℝ} {m n : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hF : 1 ≤ F) (hH : 1 ≤ H) (hx : 1 ≤ x) (ha : 0 < a) (hq : 0 < q)
    (h1 : x^3 ≤ q) (h2 : x ≤ H*a*q) (h3 : q ≤ a*n) :
    (m:ℝ)/n^2 * radius F x n m ≤
      (2*(6*F+2)*H+8*F+32)*(q/n+a*(m/n)) := by
  let K := (6*F+2)*H
  have hk : 1 ≤ K := by unfold K; nlinarith
  have hj : x ≤ H*a^2*n := by
    refine h2.trans ?_
    convert mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ H*a) using 1
    ring
  have a1 : 6*F*m*x ≤ 6*F*H*(a*m*q) := by
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6*F*m)]
  have a2 : 2*m^2*x/n ≤ 2*H*(a*m)^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2*(m:ℝ)^2)]
  have s : (m:ℝ)/n*√((6*F*n^2/m+2*n)*x) ≤ K*(q+a*m) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    calc
      _ = 6*F*m*x + 2*m^2*x/n := by field_simp
      _ ≤ 6*F*H*(a*m*q) + 2*H*(a*m)^2 := add_le_add a1 a2
      _ ≤ K*(q+a*m)^2 := by
        unfold K
        nlinarith only [mul_nonneg (by positivity : 0 ≤ 6*F*H)
          (show 0 ≤ (q+a*m)^2-a*m*q by nlinarith [show 0 ≤ a*m*q by positivity]),
          mul_nonneg (by positivity : 0 ≤ 2*H)
          (show 0 ≤ (q+a*m)^2-(a*m)^2 by nlinarith [show 0 ≤ a*m*q by positivity])]
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_self_pow₀ hk (by decide)
  have b : (m:ℝ)/n * (x*cap F x n m) ≤ 4*F*q + 16*(a*m) := by
    have h4 : x^2 ≤ q := (pow_le_pow_right₀ hx (by decide : 2 ≤ 3)).trans h1
    have h5 : x^3*m/n ≤ a*m := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (h1.trans h3) (Nat.cast_nonneg m)]
    calc
      _ = 4*F*x^2 + 16*(x^3*m/n) := by unfold cap; field_simp; ring
      _ ≤ _ := by gcongr
  have e : (m:ℝ)/n*radius F x n m ≤ (2*K+8*F+32)*(q+a*m) := by
    unfold radius
    linarith only [s,b,show 0 ≤ F*(a*m) by positivity,hq]
  convert div_le_div_of_nonneg_right e (Nat.cast_nonneg n) using 1 <;> (try unfold K) <;> ring

end OracleCount.RegularSecond.AIC
