module

public import RegularSecond.Counter.LineRegularBound

/-! # Short-wave envelopes and Hölder bounds for the derivative -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineValues

variable {g g' ψ : ℝ → ℝ}

variable {β : ℝ} {N : ℕ → ℕ}

private theorem weighted_env_sum (h16 : ∀ i, 16 ≤ N i)
    (hN : ∀ i, 16 * N i ≤ N (i+1)) (hu : β < 1/2) :
    Summable (fun i => (N i:ℝ) ^ β * env (N i)) := by
  let a := (1/2 - β)/2
  have ha : 0 < a := by unfold a; linarith
  have hn (i : ℕ) : 1 ≤ (N i:ℝ) := by exact_mod_cast (show 1 ≤ N i by have := h16 i; omega)
  have ht : Summable (fun i => (N i:ℝ) ^ (-a)) := by
    refine summable_of_ratio_norm_eventually_le
      (Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 16 by norm_num) (neg_neg_of_pos ha))
      (.of_forall fun i => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by have := hn i; positivity)
      (by exact_mod_cast hN i) (by linarith)
  refine Summable.of_norm_bounded (ht.mul_left (1/a + 4)) fun i => ?_
  let x := (N i:ℝ)
  have hx : 1 ≤ x := hn i
  have hp : 0 < x := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < x ^ a by positivity)
  rw [log_rpow hp] at hl
  have hx1 : 1 ≤ x ^ a := one_le_rpow hx ha.le
  have hlog : log x + 4 ≤ (1/a + 4) * x^a := by
    rw [add_mul, one_div a, inv_mul_eq_div]
    have : log x ≤ x^a / a := (le_div_iff₀ ha).mpr (by linarith)
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (env_pos hx).le), env, sqrt_eq_rpow]
  calc _ ≤ x^β * (((1/a+4)*x^a) / x^(1/2:ℝ)) := by gcongr
       _ = _ := by
         rw [show -a = β + (a - 1/2) by unfold a; ring, rpow_add hp, rpow_sub hp]
         ring

private theorem trig_holder {n : ℕ} (hn : 16 ≤ n) (hβ : 0 < β) (hu : β < 1/2)
    {q : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hq : (∀ x, |q x| ≤ M) ∧ (∀ x y, |q x - q y| ≤ M * |x-y|))
    {u : ℝ → ℝ} (hb : ∀ t, |u t| ≤ 1) (hl : ∀ t s, |u t - u s| ≤ |t-s|) (x y : ℝ) :
    |q x * u (π * ↑(2*n) * x) - q y * u (π * ↑(2*n) * y)| ≤
      9 * M * ((n:ℝ)^β * |x-y|^β) := by
  let T := π * ↑(2*n)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht : T ≤ 8 * (n:ℝ) := (size_coeff hn).2.2.1
  have ht0 : 0 < T := lt_of_lt_of_le zero_lt_one (size_coeff hn).2.1
  rw [← mul_rpow (by positivity) (by positivity)]
  by_cases h : (n:ℝ)*|x-y| ≤ 1
  · have hlin : (n:ℝ)*|x-y| ≤ ((n:ℝ)*|x-y|)^β := by
      by_cases hz : (n:ℝ)*|x-y| = 0
      · rw [hz]; positivity
      exact (Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (by positivity) (Ne.symm hz)) h (by linarith))
    have hh := hl (T*x) (T*y)
    rw [← mul_sub, abs_mul, abs_of_pos ht0] at hh
    have h1 := mul_le_mul (hq.2 x y) (hb (T*x)) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (hq.1 y) hh (abs_nonneg _) hM.le
    rw [← abs_mul, mul_one] at h1
    rw [← abs_mul] at h2
    calc
      _ = |(q x - q y) * u (T*x) + q y * (u (T*x) - u (T*y))| := by unfold T; ring_nf
      _ ≤ M * |x-y| + M * (T * |x-y|) := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ M * ((n:ℝ)*|x-y|) + M * (8 * n * |x-y|) := by
        gcongr; exact le_mul_of_one_le_left (abs_nonneg _) hn1
      _ = 9 * M * ((n:ℝ)*|x-y|) := by ring
      _ ≤ _ := by gcongr
  · have hh (z : ℝ) : |q z * u (T*z)| ≤ M := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hq.1 z)
    refine (abs_sub _ _).trans ((add_le_add (hh x) (hh y)).trans ?_)
    nlinarith [one_le_rpow (not_le.mp h).le hβ.le]

theorem Bump.inc_holder (hb : Bump ψ) (hβ : 0 < β) (hu : β < 1/2) :
    ∃ C > (0:ℝ), ∀ n : ℕ, 16 ≤ n → ∀ x y : ℝ,
      |incD ψ n x - incD ψ n y| ≤ C * ((n:ℝ)^β * env n) * |x-y|^β := by
  obtain ⟨M,hM,h⟩ := hb.bound_lip
  refine ⟨288 * M, by positivity, fun n hn x y => ?_⟩
  obtain ⟨hc, hT, -, he⟩ := size_coeff hn
  let T := π * ↑(2*n)
  let D := 9 * M * ((n:ℝ)^β * |x-y|^β)
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have ht' : T ≤ T^2 := le_self_pow₀ hT (by norm_num)
  have hd : 0 ≤ D := by unfold D; positivity
  have h1 : D ≤ T^2 * D := le_mul_of_one_le_left hd (hT.trans ht')
  have h2 : T * D ≤ T^2 * D := by gcongr
  have a := trig_holder hn hβ hu hM (h ψ (by simp)) abs_cos_le_one abs_cos_sub_cos_le x y
  have b := trig_holder hn hβ hu hM (h (deriv ψ) (by simp)) abs_sin_le_one abs_sin_sub_sin_le x y
  have c := trig_holder hn hβ hu hM (h (deriv (deriv ψ)) (by simp)) abs_cos_le_one abs_cos_sub_cos_le x y
  let U (z : ℝ) := deriv (deriv ψ) z * cos (T*z)
  let V (z : ℝ) := deriv ψ z * sin (T*z)
  let W (z : ℝ) := ψ z * cos (T*z)
  have eq : incD ψ n x - incD ψ n y =
      coeff n * ((U x - U y) - 2*T*(V x - V y) - T^2*(W x - W y)) := by
    unfold incD waveR' U V W T; ring
  rw [eq, abs_mul, abs_of_nonneg hc]
  have hb' : |(U x - U y) - 2*T*(V x - V y) - T^2*(W x - W y)| ≤ 4 * (T^2 * D) := by
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul (2*T), abs_of_pos (by positivity : 0 < 2*T),
      abs_mul (T^2), abs_of_nonneg (sq_nonneg T)]
    calc _ ≤ D + 2*T*D + T^2*D := add_le_add (add_le_add c
           (mul_le_mul_of_nonneg_left b (by positivity))) (mul_le_mul_of_nonneg_left a (by positivity))
         _ ≤ _ := by linarith
  calc _ ≤ coeff n * (4 * (T^2 * D)) := by gcongr
       _ = 4 * D * (coeff n * T^2) := by ring
       _ ≤ 4 * D * (8 * env n) := by gcongr
       _ = _ := by unfold D; ring

theorem line_holder (hg : Smooth g g') (hb : Bump ψ)
    (h16 : ∀ i, 16 ≤ N i) (hN : ∀ i, 16 * N i ≤ N (i+1)) (hβ : 0 < β) (hu : β < 1/2) :
    ∃ K : ℝ, ∀ x y, |lineD g' ψ N x - lineD g' ψ N y| ≤ K * |x-y| ^ β := by
  obtain ⟨C,hC,h⟩ := hb.inc_holder hβ hu
  obtain ⟨D,hD,hd⟩ := hb.inc_bound
  obtain ⟨M,hM,hg'⟩ := hg.bound
  obtain ⟨L,hL,hl⟩ := hg.lip
  have hw := weighted_env_sum h16 hN hu
  have hs (x : ℝ) : Summable (fun i => incD ψ (N i) x) :=
    Summable.of_norm_bounded ((env_sum h16 hN).mul_left D) fun i => by
      rw [Real.norm_eq_abs]; exact (hd _ (h16 i) x).2
  refine ⟨(L+2*M) + C * (∑' i, (N i:ℝ)^β * env (N i)), fun x y => ?_⟩
  have hbase : |g' x - g' y| ≤ (L+2*M) * |x-y|^β := by
    rcases lt_or_ge |x-y| 1 with h0|h0
    · have hlin : |x-y| ≤ |x-y|^β := by
        by_cases hz : |x-y| = 0
        · rw [hz]; positivity
        exact (rpow_one _).symm.le.trans
          (rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)) h0.le (by linarith))
      exact (hl x y).trans (mul_le_mul (by linarith) hlin (abs_nonneg _) (by positivity))
    · exact (abs_sub _ _).trans ((add_le_add (hg' x) (hg' y)).trans
        ((show M+M ≤ L+2*M by linarith).trans
          (le_mul_of_one_le_right (by positivity) (one_le_rpow h0 hβ.le))))
  rw [lineD, lineD, add_sub_add_comm, add_mul, ← (hs x).tsum_sub (hs y)]
  refine (abs_add_le _ _).trans (add_le_add hbase ?_)
  rw [← Real.norm_eq_abs, ← tsum_mul_left, ← tsum_mul_right]
  have hsum := (hs x).sub (hs y)
  refine (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum (fun i => ?_) ((hw.mul_left C).mul_right (|x-y| ^ β)))
  rw [Real.norm_eq_abs]; exact h _ (h16 i) x y

theorem line_compact (hg : Smooth g g') (hb : Bump ψ)
    (h16 : ∀ i, 16 ≤ N i) (hN : ∀ i, 16 * N i ≤ N (i+1)) :
    Continuous (lineD g' ψ N) ∧ ∃ R : ℝ, ∀ x, R < |x| → lineD g' ψ N x = 0 := by
  constructor
  · obtain ⟨D,hD,hd⟩ := hb.inc_bound
    have c1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hb.smooth).2
    have c2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp c1).2
    have c₀ := hb.smooth.continuous
    have c₁ := c1.continuous
    have c₂ := c2.continuous
    refine hg.cont'.add (continuous_tsum (fun i => ?_) ((env_sum h16 hN).mul_left D) (fun i x => ?_))
    · unfold incD waveR'; fun_prop
    · rw [Real.norm_eq_abs]; exact (hd _ (h16 i) x).2
  · obtain ⟨R,hR,hr⟩ := hg.supp
    refine ⟨R+1, fun x hx => ?_⟩
    have he : x ∉ Icc (1/4:ℝ) (1/2) := fun h => by
      rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ x)] at hx
      linarith [h.2]
    simp [lineD,hr x (by linarith),incD,waveR',hb.supp x he,hb.deriv_zero.1 x he,hb.deriv_zero.2 x he]

end OracleCount.RegularSecond.Counter
