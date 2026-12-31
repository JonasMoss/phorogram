import RandomCuts.CartLost
import RandomCuts.CartPlace

/-! # The sizes for M candidates

With M candidates the cells have length 1/√M, and bins shorter than `short N`, about (log log M)^(1/3),
count as short. -/

open MeasureTheory Set Filter GrownNoise
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts

/-- The length below which bins count as short, for cells of length 1/N. -/
def short (N : ℝ) : ℝ := (Real.log (Real.log N)/64)^(1/3:ℝ)

theorem big_short : ∀ᶠ N : ℝ in atTop, Big N (short N) := by
  obtain ⟨l₀, hsc⟩ := scales
  have t1 : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have t2 : Tendsto (fun N : ℝ => Real.log (Real.log N)) atTop atTop := t1.comp t1
  have t3 : ∀ᶠ x : ℝ in atTop, 40000*(1+x)^2 ≤ Real.exp x := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).eventually_le_const
      (show (0:ℝ) < 1/160000 by norm_num)
    filter_upwards [h, eventually_ge_atTop 1] with x hx h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hx
    nlinarith
  have t4 : ∀ᶠ N : ℝ in atTop, 81*Real.log N ≤ √N := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound (show (0:ℝ) < 1/81 by norm_num)
    filter_upwards [h, eventually_ge_atTop 1] with N hN h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hN
    linarith
  filter_upwards [t1.eventually_ge_atTop (max l₀ 300), t2.eventually_ge_atTop 64, t2.eventually t3, t4,
    eventually_ge_atTop 1] with N h1 h2 h3 h4 h5
  have hN : 0 < N := by linarith
  have hl : 300 ≤ Real.log N := (le_max_right _ _).trans h1
  obtain ⟨s1, s2, -, -, s5, -⟩ := hsc N ((le_max_left _ _).trans h1) hN
  have hx : 1 ≤ Real.log (Real.log N)/64 := by linarith
  have hL : 1 ≤ short N := Real.one_le_rpow hx (by norm_num)
  have hc : short N^3 = Real.log (Real.log N)/64 := by
    rw [short, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hu : short N ≤ 1 + Real.log (Real.log N) := by
    have : short N ≤ short N^3 := le_self_pow₀ hL (by norm_num)
    linarith
  refine ⟨hN, by linarith, by linarith, h4, ?_, hc, ?_, s1, s2, s5⟩
  · rw [Real.exp_log (by linarith)] at h3
    calc (200*short N)^2 = 40000*short N^2 := by ring
      _ ≤ 40000*(1+Real.log (Real.log N))^2 := by gcongr
      _ ≤ _ := h3
  · have a1 : (steps N:ℝ)/N ≤ 1/300 := by
      rw [div_le_iff₀ hN]
      refine s5.trans ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have a2 : 2/N ≤ 1/300 := by
      rw [div_le_iff₀ hN]
      have := Real.log_le_sub_one_of_pos hN
      have := Real.log_le_rpow_div hN.le (show (0:ℝ) < 1/2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      have h6 : 24300 ≤ √N := by linarith
      nlinarith [Real.mul_self_sqrt hN.le]
    rw [add_div]; linarith

theorem root_top : Tendsto (fun M : ℕ => √(M:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem gap_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, gapBound M (short √M) √M ≤ ε := by
  have t1 : Tendsto (fun M : ℕ => ((1:ℝ)/2)^M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (Real.tendsto_sqrt_atTop.comp root_top)).eventually_le_const (show 0 < ε/2 by positivity)
  filter_upwards [t1.eventually_le_const (show 0 < ε/2 by positivity), t2, root_top.eventually big_short]
    with M h1 h2 hB
  simp only [Function.comp] at h2
  set N := √(M:ℝ)
  set L := short N
  have hN := hB.N0
  have hL := hB.L0
  have hl := hB.log
  have hr : 0 < √N := Real.sqrt_pos.mpr hN
  have hrr : √N*√N = N := Real.mul_self_sqrt hN.le
  have hLl : 200*L ≤ Real.log N := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [hB.slope]
  have hroot := hB.root
  have hM : (M:ℝ) = N*N := (Real.mul_self_sqrt (Nat.cast_nonneg M)).symm
  have e1 : √N ≤ M/(100*L*N) := by
    rw [hM, le_div_iff₀ (by positivity)]
    have : √N*(100*L) ≤ √N*√N := by gcongr; linarith
    nlinarith
  have e2 : 100*L*N+1 ≤ √N^4 := by
    have a1 : √N^4 = N*N := by calc √N^4 = (√N*√N)*(√N*√N) := by ring
                                _ = _ := by rw [hrr]
    have a2 : 81 ≤ √N := by linarith
    have a3 : 81*√N ≤ N := by nlinarith
    rw [a1]; nlinarith
  have e3 : (100*L*N+1)*Real.exp (-(M/(100*L*N))) ≤ √N^4*Real.exp (-√N) := by gcongr
  unfold gapBound
  linarith

/-- In terms of M, the square of the short length is of order (log log M)^(2/3). -/
theorem short_size : ∀ᶠ M : ℕ in atTop, 2 ≤ Real.log (Real.log M) ∧
    Real.log (Real.log M)^(2/3:ℝ)/32 ≤ short √M^2 ∧ short √M < Real.log (Real.log M)^(1/3:ℝ) := by
  have t : Tendsto (fun M : ℕ => Real.log (Real.log M)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with M h1 h2
  simp only [Function.comp] at h2
  have hlog : Real.log √(M:ℝ) = Real.log M/2 := Real.log_sqrt (Nat.cast_nonneg _)
  set x := Real.log (Real.log M)
  have e : Real.log (Real.log √(M:ℝ)) = x - Real.log 2 := by
    rw [hlog, Real.log_div (by linarith) two_ne_zero]
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hs : short √M^2 = ((x-Real.log 2)/64)^(2/3:ℝ) := by
    rw [short, e, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  refine ⟨h1, ?_, ?_⟩
  · have a1 : (x/128)^(2/3:ℝ) ≤ short √M^2 := by
      rw [hs]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have a2 : (x/128)^(2/3:ℝ) = x^(2/3:ℝ)/(128:ℝ)^(2/3:ℝ) := Real.div_rpow (by linarith) (by norm_num) _
    have a3 : (128:ℝ)^(2/3:ℝ) ≤ 32 := by
      calc (128:ℝ)^(2/3:ℝ) = ((128:ℝ)^(2:ℝ))^(1/3:ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((32:ℝ)^(3:ℝ))^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
        _ = 32 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    refine le_trans ?_ a1
    rw [a2]; gcongr
  · rw [short, e]
    exact Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)

end OracleCount.RandomCuts
