module

public import LineUpper.Shells
public import LineUpper.Sublinear
public import RateLadder.Ladder
public import RateLadder.Regular
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Upper bounds that match the lower bounds of `TailCounts.Examples` and `RateLadder.Ladder`. The
number of shells is n^{1/p} for the power tails and n^{1/4} for the slower tails. -/

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {g g' Ψ : ℝ → ℝ} {f : ℝ → ℝ} {C p s : ℝ}

theorem shell_level (j : ℕ) : ((j:ℝ)+1)/2 ≤ Real.exp 1 + j*Real.log 2 := by
  have h1 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h3 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem shell_level_ge (j : ℕ) : Real.exp 1 ≤ Real.exp 1 + j*Real.log 2 :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by norm_num)))

theorem ceil_le_double {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

/-- Partial sums of j^{s-1} for 0 < s < 1. -/
theorem power_sum_le (hs : 0 < s) (hs1 : s < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, ((j:ℝ)+1)^(s-1) ≤ (J:ℝ)^s/s := by
  induction J with
  | zero => simp [Real.zero_rpow hs.ne']
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have h0 : (0:ℝ) < J+1 := by positivity
    have h1 : (1+(-1/((J:ℝ)+1)))^s ≤ 1+s*(-1/((J:ℝ)+1)) :=
      rpow_one_add_le_one_add_mul_self (by
        rw [le_div_iff₀ h0]; linarith [Nat.cast_nonneg (α := ℝ) J]) hs.le hs1.le
    have h2 : 1+(-1/((J:ℝ)+1)) = J/(J+1) := by field_simp; ring
    rw [h2, Real.div_rpow (Nat.cast_nonneg J) h0.le, div_le_iff₀ (by positivity)] at h1
    have h3 : ((J:ℝ)+1)^(s-1) = ((J:ℝ)+1)^s/(J+1) := by rw [Real.rpow_sub h0, Real.rpow_one]
    have h4 : (J:ℝ)^s + s*((J:ℝ)+1)^(s-1) ≤ ((J:ℝ)+1)^s := by
      rw [h3]
      calc _ ≤ (1+s*(-1/((J:ℝ)+1)))*((J:ℝ)+1)^s + s*(((J:ℝ)+1)^s/(J+1)) := by gcongr
        _ = _ := by ring
    push_cast
    calc _ ≤ (J:ℝ)^s/s + ((J:ℝ)+1)^(s-1) := by gcongr
      _ = ((J:ℝ)^s + s*((J:ℝ)+1)^(s-1))/s := by field_simp
      _ ≤ _ := by gcongr

theorem power_rate {n : ℝ} (hn : 1 ≤ n) (hp : 1 < p) (hp2 : p < 3/2) {J : ℕ}
    (hJ : n^(1/p) ≤ J) (hJ2 : (J:ℝ) ≤ 2*n^(1/p)) :
    (1+n^(2/3:ℝ)) + ∑ j ∈ Finset.range J, (1+(n*(Real.exp 1+j*Real.log 2)^(-p))^(2/3:ℝ)) +
      n*((Real.exp 1+J*Real.log 2)^(1-p)/(p-1)) ≤
        (4 + 4/(1-2*p/3) + 2/(p-1))*n^(1/p) := by
  have hn0 : 0 < n := by linarith
  have hp0 : 0 < p := by linarith
  set R := n^(1/p)
  have hR1 : 1 ≤ R := Real.one_le_rpow hn (by positivity)
  have hR0 : 0 < R := by linarith
  set s := 1-2*p/3
  have hs : 0 < s := by unfold s; linarith
  have hs1 : s < 1 := by unfold s; linarith
  have h1 : n^(2/3:ℝ) ≤ R := by
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    rw [div_le_div_iff₀ (by norm_num) hp0]; linarith
  have hRs : n^(2/3:ℝ)*R^s = R := by
    unfold R; rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1; unfold s; field_simp; ring
  have two {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : (2:ℝ)^a ≤ 2 := by
    calc (2:ℝ)^a ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 2 := Real.rpow_one 2
  have half {y b : ℝ} (hy : 0 < y) (h0 : 0 ≤ b) (h1 : b ≤ 1) : (y/2)^(-b) ≤ 2*y^(-b) := by
    rw [Real.div_rpow hy.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (two h0 h1) (by positivity)
  have h2 : ∑ j ∈ Finset.range J, (1+(n*(Real.exp 1+j*Real.log 2)^(-p))^(2/3:ℝ)) ≤
      2*R + 4/s*R := by
    have h3 (j : ℕ) : 1+(n*(Real.exp 1+j*Real.log 2)^(-p))^(2/3:ℝ) ≤
        1 + 2*n^(2/3:ℝ)*((j:ℝ)+1)^(s-1) := by
      have h4 := shell_level j
      have h5 : (0:ℝ) < j+1 := by positivity
      have h6 : 0 < Real.exp 1+j*Real.log 2 := by linarith
      rw [Real.mul_rpow hn0.le (by positivity), ← Real.rpow_mul h6.le,
        show -p*(2/3) = -(2*p/3) by ring, show s-1 = -(2*p/3) by unfold s; ring]
      have h7 : (Real.exp 1+j*Real.log 2)^(-(2*p/3)) ≤ 2*((j:ℝ)+1)^(-(2*p/3)) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)).trans
          (half h5 (by positivity) (by linarith))
      have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ n^(2/3:ℝ))
      linarith
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h4 := power_sum_le hs hs1 J
    have h5 : (J:ℝ)^s ≤ 2*R^s := by
      calc (J:ℝ)^s ≤ (2*R)^s := Real.rpow_le_rpow (Nat.cast_nonneg J) hJ2 hs.le
        _ = 2^s*R^s := Real.mul_rpow (by norm_num) hR0.le
        _ ≤ _ := by gcongr; exact two hs.le hs1.le
    have h6 : 2*n^(2/3:ℝ)*∑ j ∈ Finset.range J, ((j:ℝ)+1)^(s-1) ≤ 4/s*R := by
      calc _ ≤ 2*n^(2/3:ℝ)*(2*R^s/s) := by gcongr; exact h4.trans (by gcongr)
        _ = 4/s*(n^(2/3:ℝ)*R^s) := by ring
        _ = _ := by rw [hRs]
    linarith
  have h3 : n*((Real.exp 1+J*Real.log 2)^(1-p)/(p-1)) ≤ 2/(p-1)*R := by
    have h4 := shell_level J
    have h5 : (Real.exp 1+J*Real.log 2)^(1-p) ≤ 2*R^(-(p-1)) := by
      rw [show 1-p = -(p-1) by ring]
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)).trans
        (half hR0 (by linarith) (by linarith))
    have h6 : n*R^(-(p-1)) = R := by
      unfold R; rw [← Real.rpow_mul hn0.le]
      nth_rw 1 [← Real.rpow_one n]
      rw [← Real.rpow_add hn0]
      congr 1; field_simp; ring
    have hp1 : 0 < p-1 := by linarith
    calc _ ≤ n*(2*R^(-(p-1))/(p-1)) := by gcongr
      _ = 2/(p-1)*(n*R^(-(p-1))) := by ring
      _ = _ := by rw [h6]
  have h4 : (4 + 4/s + 2/(p-1))*R = R+R+2*R+4/s*R+2/(p-1)*R := by ring
  rw [h4]
  linarith

/-- **Upper bound of order n^{1/p}** for the density 1/(s (log s)^p), 1 < p < 3/2. -/
theorem power_upper (hp : 1 < p) (hp2 : p < 3/2) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    CountBound (powerDensity p) n univ (C*(n:ℝ)^(1/p)) := by
  have he {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y := (Real.exp_pos 1).trans_le hy
  have he1 {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ y := (Real.one_le_exp zero_le_one).trans hy
  obtain ⟨D, hD, h⟩ := (powerGen hp).upper (g' := fun y => -p*y^(-p-1)) (C := p)
    (fun y hy => Real.hasDerivAt_rpow_const (Or.inl (he hy).ne'))
    (fun y hy => ((Real.continuousAt_rpow_const _ _ (Or.inl (he hy).ne')).const_mul _).continuousWithinAt)
    (fun y hy => by
      have h1 : 0 < y^(-p-1) := Real.rpow_pos_of_pos (he hy) _
      rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < p), abs_of_pos h1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (he1 hy) (by linarith))
        (by linarith))
  have h1 : 0 < 1-2*p/3 := by linarith
  have h2 : 0 < p-1 := by linarith
  refine ⟨D*(4+4/(1-2*p/3)+2/(p-1)), by positivity, fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · exact (CountBound.zero (powerDensity_density hp) MeasurableSet.univ).mono subset_rfl (by positivity)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [powerDensity_eq]
  refine (h n ⌈(n:ℝ)^(1/p)⌉₊).mono subset_rfl ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_rate hn' hp hp2 (Nat.le_ceil _)
    (ceil_le_double (Real.one_le_rpow hn' (by positivity)))) hD.le

/-- Slow tails: observations beyond shell n^{1/4} dominate. -/
theorem TailGen.slow_upper (h : TailGen g Ψ) (hd : ∀ y ≥ Real.exp 1, HasDerivAt g (g' y) y)
    (hc : ContinuousOn g' (Ici (Real.exp 1))) (hC : ∀ y ≥ Real.exp 1, |g' y| ≤ C * g y)
    {r : ℕ → ℝ} {M : ℝ} (h1 : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(11/12:ℝ) ≤ r n)
    (h2 : ∀ᶠ n : ℕ in atTop, n*Ψ ((n:ℝ)^(1/4:ℝ)/2) ≤ M*r n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, CountBound (tailDensity g) n univ (K*r n) := by
  obtain ⟨D, hD, hu⟩ := h.upper hd hc hC
  let G := (g (Real.exp 1))^(2/3:ℝ)
  have hG : 0 ≤ G := Real.rpow_nonneg (h.pos _ le_rfl).le _
  have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨D*(4+2*G+|M|), by positivity, ?_⟩
  filter_upwards [h1, h2, h3.eventually_ge_atTop (2*Real.exp 1), eventually_ge_atTop 1] with n a1 a2 a3 hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine (hu n ⌈(n:ℝ)^(1/4:ℝ)⌉₊).mono subset_rfl ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  set J := ⌈(n:ℝ)^(1/4:ℝ)⌉₊
  have hJ1 : (n:ℝ)^(1/4:ℝ) ≤ J := Nat.le_ceil _
  have hJ2 : (J:ℝ) ≤ 2*(n:ℝ)^(1/4:ℝ) := ceil_le_double (Real.one_le_rpow hn' (by norm_num))
  set N := (n:ℝ)^(2/3:ℝ)
  have hN1 : 1 ≤ N := Real.one_le_rpow hn' (by norm_num)
  have hNr : N ≤ (n:ℝ)^(11/12:ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have hprod : (n:ℝ)^(1/4:ℝ)*N = (n:ℝ)^(11/12:ℝ) := by unfold N; rw [← Real.rpow_add hn0]; norm_num
  have b1 : ∑ j ∈ Finset.range J, (1+(n*g (Real.exp 1+j*Real.log 2))^(2/3:ℝ)) ≤
      (2+2*G)*(n:ℝ)^(11/12:ℝ) := by
    calc _ ≤ ∑ _j ∈ Finset.range J, (1+N*G) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := shell_level_ge j
          have h4 := h.anti (show Real.exp 1 ∈ Ici (Real.exp 1) from le_rfl) hj hj
          have h5 := (h.pos _ hj).le
          have h6 : (n*g (Real.exp 1+j*Real.log 2))^(2/3:ℝ) ≤ (n*g (Real.exp 1))^(2/3:ℝ) :=
            Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
          rw [Real.mul_rpow hn0.le (h.pos _ le_rfl).le] at h6
          exact add_le_add le_rfl h6
      _ = J*(1+N*G) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2*(n:ℝ)^(1/4:ℝ))*(N*(1+G)) := by gcongr; linarith
      _ = (2+2*G)*((n:ℝ)^(1/4:ℝ)*N) := by ring
      _ = _ := by rw [hprod]
  have b2 : n*Ψ (Real.exp 1+J*Real.log 2) ≤ |M| * r n := by
    have h4 := shell_level J
    have hr : 0 ≤ r n := le_trans (by positivity) a1
    have h5 := h.psi_anti (show Real.exp 1 ≤ (n:ℝ)^(1/4:ℝ)/2 by linarith) (shell_level_ge J)
      (by linarith)
    calc _ ≤ n*Ψ ((n:ℝ)^(1/4:ℝ)/2) := by gcongr
      _ ≤ M*r n := a2
      _ ≤ _ := by gcongr; exact le_abs_self M
  have b3 : (2+2*G)*(n:ℝ)^(11/12:ℝ) ≤ (2+2*G)*r n := by gcongr
  linarith

theorem log_le_root : ∀ᶠ n : ℕ in atTop, 1+Real.log n ≤ (n:ℝ)^(1/12:ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/12 by norm_num)).bound (show (0:ℝ) < 1/2 by norm_num)
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, h2.eventually_ge_atTop 2] with n h3 h4
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h3
  linarith [le_abs_self (Real.log n)]

theorem root_le_div {n l : ℝ} (hn : 1 ≤ n) (hl : 0 < l) (h : l ≤ n^(1/12:ℝ)) :
    n^(11/12:ℝ) ≤ n/l := by
  rw [le_div_iff₀ hl]
  calc _ ≤ n^(11/12:ℝ)*n^(1/12:ℝ) := by gcongr
    _ = n := by rw [← Real.rpow_add (by linarith)]; norm_num

theorem log_quarter : ∀ᶠ n : ℕ in atTop, Real.log n ≤ 8*Real.log ((n:ℝ)^(1/4:ℝ)/2) := by
  have h2 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually_ge_atTop 8, eventually_ge_atTop 1] with n h3 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hn0]
  linarith [Real.log_two_lt_d9]

/-- **Upper bound of order n/log n** for the density 1/(s log s (log log s)²). -/
theorem log_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    CountBound logDensity n univ (C*(n/Real.log n)) := by
  have he {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y := (Real.exp_pos 1).trans_le hy
  have he1 {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ y := (Real.one_le_exp zero_le_one).trans hy
  have hl {y : ℝ} (hy : Real.exp 1 ≤ y) : 1 ≤ Real.log y := (Real.le_log_iff_exp_le (he hy)).mpr hy
  have hpos {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y*Real.log y^2 :=
    mul_pos (he hy) (pow_pos (one_pos.trans_le (hl hy)) 2)
  rw [logDensity_eq]
  refine logGen.slow_upper (g' := fun y => -(Real.log y^2+2*Real.log y)/(y*Real.log y^2)^2)
    (C := 3) (M := 8) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) ?_ ?_
  · have h0 := he hy
    have h1 := ((hasDerivAt_id y).mul ((Real.hasDerivAt_log h0.ne').pow 2)).inv (hpos hy).ne'
    have : (fun y : ℝ => 1/(y*Real.log y^2)) = fun y => (y*Real.log y^2)⁻¹ :=
      funext fun y => one_div _
    rw [this]
    refine h1.congr_deriv ?_
    have h2 : Real.log y ≠ 0 := by linarith [hl hy]
    simp only [Pi.mul_apply, Pi.pow_apply, id, Nat.cast_ofNat, show 2-1 = 1 from rfl, pow_one]
    field_simp
  · have h1 := Real.continuousAt_log (he hy).ne'
    exact ((((h1.pow 2).add (h1.const_mul 2)).neg).div
      ((continuousAt_id.mul (h1.pow 2)).pow 2) (pow_pos (hpos hy) 2).ne').continuousWithinAt
  · have h0 := hpos hy
    have h1 := hl hy
    have h2 := he1 hy
    have h3 : 0 ≤ Real.log y^2+2*Real.log y := by positivity
    rw [abs_div, abs_neg, abs_of_nonneg h3, abs_of_pos (pow_pos h0 2), mul_one_div,
      div_le_div_iff₀ (pow_pos h0 2) h0]
    have h4 : Real.log y^2+2*Real.log y ≤ 3*(y*Real.log y^2) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log y))]
    nlinarith [mul_le_mul_of_nonneg_right h4 h0.le]
  · filter_upwards [log_le_root, eventually_ge_atTop 3] with n h1 hn
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    exact root_le_div (by linarith) (Real.log_pos (by linarith)) (by linarith)
  · filter_upwards [log_quarter, eventually_ge_atTop 3] with n h1 hn
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 < Real.log n := Real.log_pos (by linarith)
    have h3 : 0 < Real.log ((n:ℝ)^(1/4:ℝ)/2) := by linarith
    have h4 : 1/Real.log ((n:ℝ)^(1/4:ℝ)/2) ≤ 8/Real.log n := by
      rw [div_le_div_iff₀ h3 h2]; linarith
    calc _ ≤ n*(8/Real.log n) := by gcongr
      _ = _ := by ring

theorem iterate_le_shiftLog : ∀ k : ℕ, ∀ᶠ y : ℝ in atTop, Real.log^[k] y ≤ shiftLog k y
  | 0 => Eventually.of_forall fun _ => le_rfl
  | k+1 => by
    filter_upwards [iterate_le_shiftLog k, (iterate_log_lim k).eventually_gt_atTop 0] with y h1 h2
    rw [Function.iterate_succ', Function.comp]
    change _ ≤ 1+Real.log (shiftLog k y)
    linarith [Real.log_le_log h2 h1]

theorem iterate_quarter : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    Real.log^[k+1] n ≤ 8*shiftLog (k+1) ((n:ℝ)^(1/4:ℝ)/2) := by
  have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  intro k
  induction k with
  | zero =>
    filter_upwards [log_quarter] with n h1
    change Real.log n ≤ 8*(1+Real.log ((n:ℝ)^(1/4:ℝ)/2))
    linarith
  | succ k ih =>
    filter_upwards [ih, h3.eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually
      ((iterate_log_lim (k+1)).eventually_gt_atTop 0)] with n h1 h2 h4
    have h5 := shiftLog_ge (show 1 ≤ (n:ℝ)^(1/4:ℝ)/2 by linarith) (k+1)
    have h6 := Real.log_le_log h4 h1
    rw [Real.log_mul (by norm_num) (by linarith)] at h6
    have h7 := Real.log_nonneg h5
    have h8 : Real.log 8 ≤ 3 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    rw [Function.iterate_succ', Function.comp]
    change _ ≤ 8*(1+Real.log (shiftLog (k+1) _))
    linarith

/-- **Upper bound of order n/log_k n** for the k-th ladder density, k ≥ 1. -/
theorem ladder_upper {k : ℕ} (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    CountBound (ladderDensity k) n univ (C*(n/Real.log^[k] n)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hit := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    ((iterate_log_lim (j+1)).eventually_gt_atTop 0)
  have hp {y : ℝ} (hy : 1 ≤ y) : 0 < ladderGen (j+1) y := one_div_pos.mpr
    (mul_pos (one_pos.trans_le (shiftProd_ge hy _)) (pow_pos (one_pos.trans_le (shiftLog_ge hy _)) 2))
  rw [ladderDensity_eq]
  refine (ladder_tailGen (j+1)).slow_upper (C := ((j+1:ℕ):ℝ)+2) (M := 8)
    (fun y hy => ladderGen_deriv (one_le_of_exp hy) _) (fun y hy => ?_) (fun y hy => ?_) ?_ ?_
  · have h1 := one_le_of_exp hy
    have h2 (i) := (shiftProd_deriv h1 i).continuousAt
    have h3 (i) : shiftProd i y ≠ 0 := (one_pos.trans_le (shiftProd_ge h1 i)).ne'
    refine ContinuousAt.continuousWithinAt ?_
    refine ((ContinuousAt.add ?_ (continuousAt_const.div (h2 _) (h3 _))).mul
      (ladderGen_deriv h1 _).continuousAt).neg
    exact tendsto_finsetSum _ fun i _ => continuousAt_const.div (h2 _) (h3 _)
  · have h1 := one_le_of_exp hy
    have h2 := ladderRate_mem h1 (j+1)
    have h3 := hp h1
    rw [abs_neg, abs_of_nonneg (mul_nonneg h2.1 h3.le)]
    exact mul_le_mul_of_nonneg_right h2.2 h3.le
  · filter_upwards [log_le_root, eventually_ge_atTop 1, hit,
      tendsto_natCast_atTop_atTop.eventually (iterate_le_shiftLog (j+1))] with n h1 hn h2 h4
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact root_le_div hn' h2 (h4.trans ((shiftLog_le_one hn' hk).trans h1))
  · filter_upwards [iterate_quarter j, hit, h3.eventually_ge_atTop 2] with n h1 h2 h4
    have h5 := one_pos.trans_le (shiftLog_ge (show 1 ≤ (n:ℝ)^(1/4:ℝ)/2 by linarith) (j+1))
    have h6 : 1/shiftLog (j+1) ((n:ℝ)^(1/4:ℝ)/2) ≤ 8/Real.log^[j+1] n := by
      rw [div_le_div_iff₀ h5 h2]; linarith
    calc _ ≤ n*(8/Real.log^[j+1] n) := by gcongr
      _ = _ := by ring

end OracleCount
