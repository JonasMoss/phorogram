module
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-! The sizes in the counterexample for least widths far below log n / n. A cell of width u/n with
u = o(log n) holds more than A√(u log n) observations with probability n^(-o(1)). -/
open Real Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins

/-- The number of observations in a dense cell. -/
def denseCount (A u : ℝ) (n : ℕ) : ℕ := ⌈A*√(u*log n)⌉₊
/-- The number of blocks, about n^(1-δ). -/
def blocks (δ : ℝ) (n : ℕ) : ℕ := ⌈(n:ℝ)^(1-δ)⌉₊
/-- The number of cells of width u/n in half a block. -/
def cells (δ u : ℝ) (n : ℕ) : ℕ := ⌊1/(2*(blocks δ n*(u/n)))⌋₊

theorem log_top : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem pow_log (c : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, c*log n^j ≤ (n:ℝ)^a := by
  have h := ((isLittleO_log_rpow_rpow_atTop (j:ℝ) ha).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const one_pos, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  simp only [Function.comp_apply, rpow_natCast] at hn
  rwa [← mul_div_assoc, div_le_one (by positivity)] at hn

theorem small_tail {n : ℕ} {D K E : ℝ} (hn : (1:ℝ) ≤ n) (hD : 0 < D) (hD2 : 4*D ≤ n) (hK0 : 0 ≤ K)
    (hK : K ≤ 2*n) (hE : 4*log n ≤ E) : D*√n*(K*exp (-E)) ≤ 1/(2*n) := by
  have hn' : (0:ℝ) < n := by linarith
  have h1 : exp (-E) ≤ 1/(n:ℝ)^4 := by
    calc _ ≤ exp (-(4*log n)) := exp_le_exp.2 (by linarith)
      _ = _ := by
        rw [exp_neg, one_div, show 4*log (n:ℝ) = log ((n:ℝ)^4) by rw [log_pow]; norm_num,
          exp_log (by positivity)]
  have h2 : √(n:ℝ) ≤ n := by rw [sqrt_le_left hn'.le]; nlinarith
  calc _ ≤ D*n*(2*n*(1/(n:ℝ)^4)) := mul_le_mul (mul_le_mul_of_nonneg_left h2 hD.le)
        (mul_le_mul hK h1 (exp_pos _).le (by positivity)) (by positivity) (by positivity)
    _ = 4*D/(2*n^2) := by field_simp; norm_num
    _ ≤ n/(2*n^2) := div_le_div_of_nonneg_right hD2 (by positivity)
    _ = _ := by field_simp

theorem sparse_scales {m M A η δ b D : ℝ} (hm : 0 < m) (hM : 0 < M) (hA : 0 < A) (hη : 0 < η)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hb : 0 < b) (hD : 0 < D) {u : ℕ → ℝ} (hu1 : ∀ᶠ n in atTop, 1 ≤ u n)
    (hu : Tendsto (fun n : ℕ => u n/log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 0 < denseCount A (u n) n ∧ 2*b ≤ denseCount A (u n) n*η/(2*u n) ∧
      u n/n/η < 1/(2*blocks δ n) ∧
      2*(blocks δ n*(cells δ (u n) n*(u n/n))) ≤ 1 ∧
      D*√n*(blocks δ n*exp (-(cells δ (u n) n*(exp (-(M*u n))*
        (m*u n/denseCount A (u n) n)^denseCount A (u n) n)))) ≤ 1/(2*n) := by
  -- x = √(u/log n) tends to zero
  have hx0 : Tendsto (fun n : ℕ => √(u n/log n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_sqrt.tendsto 0).comp hu
  have hx1 : Tendsto (fun n : ℕ => 2*A*(√(u n/log n)*log (2*A/m) - √(u n/log n)*log √(u n/log n)))
      atTop (𝓝 0) := by
    have h1 := (continuous_mul_log.tendsto 0).comp hx0
    have h2 := ((hx0.mul_const (log (2*A/m))).sub h1).const_mul (2*A)
    simpa [Function.comp_def] using h2
  filter_upwards [hu1, eventually_ge_atTop 1, log_top.eventually_ge_atTop (max 1 (1/A^2)),
    hu.eventually_le_const (show 0 < min 1 (δ/(4*M)) by positivity),
    hx0.eventually_le_const (show 0 < A*η/(4*b) by positivity),
    hx1.eventually_le_const (show 0 < δ/4 by positivity),
    pow_log 1 (show 0 < δ/2 by positivity) 1, pow_log (8*4) (show 0 < δ/2 by positivity) 2,
    pow_log (4/η+16) hδ 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*D)] with
    n h1 hn hL hu2 hx2 hx3 hp1 hp2 hp3 hD2
  obtain ⟨hL1, hLA⟩ := max_le_iff.1 hL
  obtain ⟨hu3, hu4⟩ := le_min_iff.1 hu2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  rw [pow_one] at hp1 hp3
  rw [one_mul] at hp1
  set L := log n with hLdef
  have hL0 : 0 < L := by linarith
  set U := u n
  have hU0 : 0 < U := by linarith
  set x := √(U/L) with hx
  have hxp : 0 < x := sqrt_pos.2 (by positivity)
  have hxs : x^2 = U/L := sq_sqrt (by positivity)
  have hUx : U = x^2*L := by rw [hxs]; field_simp
  have hroot : √(U*L) = x*L := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hUx]; ring
  have hAL : 1 ≤ A*(x*L) := by
    rw [← hroot]
    have h2 : 1 ≤ A^2*(U*L) := by
      rw [div_le_iff₀ (by positivity)] at hLA
      have : A^2*L ≤ A^2*(U*L) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    calc (1:ℝ) = √1 := sqrt_one.symm
      _ ≤ √(A^2*(U*L)) := sqrt_le_sqrt h2
      _ = _ := by rw [sqrt_mul (by positivity), sqrt_sq hA.le]
  set k := denseCount A U n with hk
  have hk1 : A*(x*L) ≤ k := by rw [← hroot]; exact Nat.le_ceil _
  have hk2 : (k:ℝ) ≤ 2*A*(x*L) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ A*√(U*log n) by positivity)
    rw [← hLdef, hroot] at this
    rw [hk, denseCount, ← hLdef, hroot]; linarith
  have hk0 : (0:ℝ) < k := by linarith
  set K := blocks δ n with hK
  have hKp : 1 ≤ (n:ℝ)^(1-δ) := one_le_rpow hn1 (by linarith)
  have hK1 : (n:ℝ)^(1-δ) ≤ K := Nat.le_ceil _
  have hK2 : (K:ℝ) ≤ 2*(n:ℝ)^(1-δ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1-δ) by positivity)
    rw [hK, blocks]; linarith
  have hK0 : (0:ℝ) < K := by linarith
  have hKn : (n:ℝ)^(1-δ)*(n:ℝ)^δ = n := by rw [← rpow_add hn']; norm_num
  have hUL : U ≤ L := by rwa [div_le_one hL0] at hu3
  -- a block is much wider than a cell
  have hKv : K*(U/n)*(n:ℝ)^δ ≤ 2*L := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hn']
    calc K*U*(n:ℝ)^δ ≤ 2*(n:ℝ)^(1-δ)*L*(n:ℝ)^δ := by gcongr
      _ = 2*L*((n:ℝ)^(1-δ)*(n:ℝ)^δ) := by ring
      _ = _ := by rw [hKn]
  have hKv0 : 0 < K*(U/n) := by positivity
  refine ⟨by exact_mod_cast hk0, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hx2
    calc 2*b*(2*U) = x*(4*b)*(x*L) := by rw [hUx]; ring
      _ ≤ A*η*(x*L) := mul_le_mul_of_nonneg_right hx2 (by positivity)
      _ = A*(x*L)*η := by ring
      _ ≤ k*η := mul_le_mul_of_nonneg_right hk1 hη.le
  · have hnd : 0 < (n:ℝ)^δ := by positivity
    rw [div_lt_iff₀ hη, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), one_mul]
    have h2 : 4/η*L < (n:ℝ)^δ := by nlinarith
    have h3 : 4*L < η*(n:ℝ)^δ := by
      have := mul_lt_mul_of_pos_left h2 hη
      rwa [← mul_assoc, mul_div_cancel₀ _ hη.ne'] at this
    refine lt_of_mul_lt_mul_right ?_ hnd.le
    calc U/n*(2*K)*(n:ℝ)^δ = 2*(K*(U/n)*(n:ℝ)^δ) := by ring
      _ ≤ 2*(2*L) := by linarith
      _ < _ := by linarith
  · have h2 : (cells δ U n:ℝ) ≤ 1/(2*(K*(U/n))) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  · -- the probability of one dense cell
    have hq1 : (n:ℝ)^(-(δ/4)) ≤ exp (-(M*U)) := by
      rw [rpow_def_of_pos hn', exp_le_exp, ← hLdef]
      rw [div_le_div_iff₀ hL0 (by positivity)] at hu4
      linarith
    have hq2 : (n:ℝ)^(-(δ/4)) ≤ (m*U/k)^k := by
      have h2 : 0 < m*U/k := by positivity
      rw [rpow_def_of_pos hn', ← rpow_natCast, rpow_def_of_pos h2, exp_le_exp, ← hLdef]
      have h3 : m*x/(2*A) ≤ m*U/k := by
        rw [div_le_div_iff₀ (by positivity) hk0]
        calc m*x*k ≤ m*x*(2*A*(x*L)) := mul_le_mul_of_nonneg_left hk2 (by positivity)
          _ = _ := by rw [hUx]; ring
      have h4 := log_le_log (by positivity) h3
      have h5 : log (m*x/(2*A)) = log x - log (2*A/m) := by
        rw [← log_div hxp.ne' (by positivity)]; congr 1; field_simp
      rw [h5] at h4
      have h6 := mul_le_mul_of_nonneg_right hx3 hL0.le
      have hlogx : log x ≤ 0 := log_nonpos hxp.le ((sqrt_le_sqrt hu3).trans_eq sqrt_one)
      rcases le_total (log x - log (2*A/m)) 0 with h7 | h7
      · have h8 := mul_le_mul_of_nonpos_right hk2 h7
        have h9 := mul_le_mul_of_nonneg_right h4 hk0.le
        linarith
      · have h9 := mul_nonneg (h7.trans h4) hk0.le
        have : 0 ≤ L*(δ/4) := by positivity
        linarith
    have hq : (n:ℝ)^(-(δ/2)) ≤ exp (-(M*U))*(m*U/k)^k := by
      calc (n:ℝ)^(-(δ/2)) = (n:ℝ)^(-(δ/4))*(n:ℝ)^(-(δ/4)) := by rw [← rpow_add hn']; congr 1; ring
        _ ≤ _ := mul_le_mul hq1 hq2 (by positivity) (exp_pos _).le
    -- the number of cells
    have hJ : (n:ℝ)^δ/(8*L) ≤ cells δ U n := by
      have h2 : (n:ℝ)^δ/(4*L) ≤ 1/(2*(K*(U/n))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h3 := Nat.lt_floor_add_one (1/(2*(K*(U/n))))
      have h4 : 1 ≤ (n:ℝ)^δ/(8*L) := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 < 4/η := by positivity
        nlinarith
      have h5 : (n:ℝ)^δ/(4*L) = 2*((n:ℝ)^δ/(8*L)) := by field_simp; norm_num
      rw [cells]
      linarith
    have hE : 4*L ≤ cells δ U n*(exp (-(M*U))*(m*U/k)^k) := by
      refine le_trans ?_ (mul_le_mul hJ hq (by positivity) (Nat.cast_nonneg _))
      have h2 : (n:ℝ)^δ*(n:ℝ)^(-(δ/2)) = (n:ℝ)^(δ/2) := by rw [← rpow_add hn']; congr 1; ring
      rw [div_mul_eq_mul_div, h2, le_div_iff₀ (by positivity)]
      linarith
    have h3 : (n:ℝ)^(1-δ) ≤ n := by
      simpa using rpow_le_rpow_of_exponent_le hn1 (show 1-δ ≤ 1 by linarith)
    exact small_tail hn1 hD hD2 hK0.le (by linarith) hE

end OracleCount.AllowedBins
