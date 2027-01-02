import NoFloor.Short
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The scales: short bins have width at most n^(-3/4), and log n / C cuts are enough to reach
them. A high price makes the factor in front of the random sum beat every fixed power of n. -/
open Set Real Filter Topology
noncomputable section
namespace OracleCount.NoFloor

/-- How fast the number of bins that can be reached grows, as a power of n. -/
def growth (η : ℝ) (N : ℕ) : ℝ := log (1+2*N)/log (1/(1-η))

theorem scales {η E : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (hE : 0 ≤ E) {N A : ℕ}
    (hA : 8*(growth η N+3) ≤ A) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ (δ ω : ℝ) (d : ℕ),
      0 < δ ∧ 0 < ω ∧ 0 < log n/n ∧ log n/n ≤ δ ∧ η*δ ≤ 1 ∧ (1-η)^d ≤ δ ∧ δ*E ≤ ω^2 ∧ 2*n*ω*δ ≤ 1 ∧
      n*√n*factor η δ (log n/n) A*(1+2*N)^d ≤ K := by
  have hc : 0 < log (1/(1-η)) := log_pos (by rw [one_lt_div (by linarith)]; linarith)
  set c := log (1/(1-η)) with hcdef
  set K₀ := exp (base η A/4+1/4)
  have hN : (1:ℝ) ≤ 1+2*N := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  refine ⟨1/η*K₀*(1+2*N), by positivity, ?_⟩
  have t1 : Tendsto (fun n : ℕ => log n/(n:ℝ)^(1/8:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/8 by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => (n:ℝ)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [t1.eventually_le_const hη, t2.eventually_ge_atTop (2*√(E+1)),
    eventually_ge_atTop 2] with n h1 h2 hn
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hL : 0 < log n := log_pos hn1
  have pw (a b : ℝ) : (n:ℝ)^a*(n:ℝ)^b = (n:ℝ)^(a+b) := (rpow_add hn0 a b).symm
  have one (a : ℝ) (ha : a ≤ 0) : (n:ℝ)^a ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1.le ha
  have h8 : 0 < (n:ℝ)^(1/8:ℝ) := by positivity
  have hδ : 0 < (n:ℝ)^(-(3/4):ℝ) := by positivity
  -- the ratio of the least width to the width of the short bins
  have hv : log n/n ≤ η*((n:ℝ)^(-(3/4):ℝ)*(n:ℝ)^(-(1/8):ℝ)) := by
    rw [div_le_iff₀ h8] at h1
    calc log n/n = log n*(n:ℝ)^(-1:ℝ) := by rw [rpow_neg_one, div_eq_mul_inv]
      _ ≤ η*(n:ℝ)^(1/8:ℝ)*(n:ℝ)^(-1:ℝ) := by gcongr
      _ = _ := by rw [mul_assoc, pw, pw]; norm_num
  have hs : 0 < √(E+1) := sqrt_pos.2 (by linarith)
  refine ⟨(n:ℝ)^(-(3/4):ℝ), (n:ℝ)^(-(3/8):ℝ)*√(E+1), ⌈log n/c⌉₊, hδ, by positivity,
    div_pos hL hn0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hv.trans ?_
    calc _ ≤ 1*((n:ℝ)^(-(3/4):ℝ)*1) := by
          gcongr
          · linarith
          · exact one _ (by norm_num)
      _ = _ := by ring
  · have := one (-(3/4)) (by norm_num)
    nlinarith
  · have h3 : (1-η)^⌈log n/c⌉₊ = exp (-(⌈log n/c⌉₊*c)) := by
      rw [hcdef, one_div, log_inv, mul_neg, neg_neg, exp_natCast_mul, exp_log (by linarith)]
    have h4 : log n ≤ ⌈log n/c⌉₊*c := (div_le_iff₀ hc).1 (Nat.le_ceil _)
    calc _ ≤ exp (-log n) := by rw [h3, exp_le_exp]; linarith
      _ = (n:ℝ)^(-1:ℝ) := by rw [exp_neg, exp_log hn0, rpow_neg_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
  · rw [mul_pow, sq_sqrt (by linarith), ← rpow_mul_natCast hn0.le]
    norm_num
    nlinarith
  · have h3 : (n:ℝ)*((n:ℝ)^(-(3/8):ℝ)*(n:ℝ)^(-(3/4):ℝ)) = ((n:ℝ)^(1/8:ℝ))⁻¹ := by
      rw [pw, ← rpow_one_add' hn0.le (by norm_num), ← rpow_neg hn0.le]; norm_num
    calc _ = 2*√(E+1)*(n*((n:ℝ)^(-(3/8):ℝ)*(n:ℝ)^(-(3/4):ℝ))) := by ring
      _ = 2*√(E+1)/(n:ℝ)^(1/8:ℝ) := by rw [h3, ← div_eq_mul_inv]
      _ ≤ 1 := (div_le_one h8).2 h2
  · have h3 : log n/n/(η*(n:ℝ)^(-(3/4):ℝ)) ≤ (n:ℝ)^(-(1/8):ℝ) := by
      rw [div_le_iff₀ (by positivity)]; exact hv.trans (le_of_eq (by ring))
    have h4 : (1+2*(N:ℝ))^⌈log n/c⌉₊ ≤ (1+2*N)*(n:ℝ)^(growth η N) := by
      calc _ = (1+2*(N:ℝ))^((⌈log n/c⌉₊:ℕ):ℝ) := (rpow_natCast _ _).symm
        _ ≤ (1+2*(N:ℝ))^(1+log n/c) := by
            refine rpow_le_rpow_of_exponent_le hN ?_
            linarith [Nat.ceil_lt_add_one (show 0 ≤ log n/c by positivity)]
        _ = _ := by
            rw [rpow_add (by linarith), rpow_one, rpow_def_of_pos (by linarith), rpow_def_of_pos hn0,
              growth, ← hcdef]
            congr 2; ring
    have h5 : ((n:ℝ)^(-(1/8):ℝ))^A = (n:ℝ)^(-(1/8)*A:ℝ) := (rpow_mul_natCast hn0.le _ _).symm
    have h6 : 1/(η*(n:ℝ)^(-(3/4):ℝ)) = 1/η*(n:ℝ)^(3/4:ℝ) := by
      rw [rpow_neg hn0.le]; field_simp
    have h7 : 0 ≤ log n/n/(η*(n:ℝ)^(-(3/4):ℝ)) := by positivity
    unfold factor
    rw [h6]
    calc _ ≤ n*√n*(1/η*(n:ℝ)^(3/4:ℝ)*((n:ℝ)^(-(1/8):ℝ))^A*K₀)*((1+2*N)*(n:ℝ)^(growth η N)) := by
          gcongr
      _ = 1/η*K₀*(1+2*N)*((n:ℝ)^(1:ℝ)*(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(3/4:ℝ)*(n:ℝ)^(-(1/8)*A:ℝ)*(n:ℝ)^(growth η N)) := by
          rw [h5, sqrt_eq_rpow, rpow_one]; ring
      _ ≤ 1/η*K₀*(1+2*N)*1 := by
          gcongr
          rw [pw, pw, pw, pw]
          exact one _ (by linarith)
      _ = _ := mul_one _

end OracleCount.NoFloor
