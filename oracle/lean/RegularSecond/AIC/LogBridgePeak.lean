module
public import RegularSecond.AIC.LogPeak
public import RegularSecond.AIC.LogCenter

/-! # Transferring tilted likelihood extremes to the Gaussian bridge
See oracle/notes/regular-ranking.md sections 13.3 and 15.10. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {a : ℕ → ℝ} {R : ℕ → ℕ} {W : ℕ → Finset ℕ} {s t : ℝ}

theorem white_tail (hf : UnitH1 f f') (hn : 0 < n) (hm : 0 < M) (z : ℝ) :
    (normalLaw (Fin M)).real {w | z * √n ≤ |white f n M w M|} ≤ 2 * exp (1-z) := by
  let b (i : Fin M) := √n * √(pr f M i)
  have h (w : Fin M → ℝ) : white f n M w M = gForm 0 b w := by
    simp [white,gForm,b]
  have hv : gVar 0 b ≤ (n:ℝ) := by
    simp only [gVar,gCov,Matrix.zero_apply,sum_const_zero,mul_zero,zero_add]
    simp only [b, ← sq, mul_pow, sq_sqrt (Nat.cast_nonneg n),
      sq_sqrt (hf.pr_nonneg _ _), ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (pr f M),hf.sum_pr hm,mul_one]
  simp_rw [h]
  exact gauss_tail (by simp [Matrix.IsSymm]) (q := 0)
    (by simp [OpBound]) b (by positivity) (by simp) hv z

theorem bridge_error (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6)
    (hw : LocalWindow a W)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ∈ W n, ∀ k ∈ W n, ∀ z : ℝ,
      |z| ≤ √(log (a n)) * √n →
      |z/n * (bias f m - bias f k)| ≤ ε * gainScale a n := by
  set J := fisher f f' / 6
  have hj : 0 < J := div_pos (fisher_pos hf hc hb) (by norm_num)
  set d := ε*√J/8
  have hd : 0 < d := by positivity
  obtain ⟨T,_,hT⟩ := (nearF_basis a).eventually_iff.mp
    (((scaled_bias_zero hf hc hb).comp (nearF_m ha)).abs.eventually_lt_const
      (show |(0:ℝ)| < d by simpa using hd))
  filter_upwards [hw.close T,hw.close 2,ha.eventually_gt_atTop 1,eventually_gt_atTop 0]
    with n u v h hn m hm k hk z hz
  have ap : 0 < a n := by linarith
  have np : (0:ℝ) < n := by positivity
  have bd (i) (hi : i ∈ W n) : |bias f i| ≤ 2*d/a n := by
    have h1 : |(i:ℝ)*bias f i| < d := hT (u i hi)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h1
    have h2 := (v i hi).2
    simp only [Nat.cast_ofNat] at h2
    have h3 : a n ≤ 2*(i:ℝ) := by linarith [(abs_le.mp (show |(i:ℝ)-a n| ≤ a n/2 by linarith)).1]
    rw [le_div_iff₀ ap]
    nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (bias f i))]
  have eq : √J * √n = a n * √(a n) := by
    rw [← sqrt_mul hj.le,show J*n = a n ^ 3 by rw [cube]; unfold J; ring,
      pow_succ, sqrt_mul (sq_nonneg _), sqrt_sq ap.le]
  rw [abs_mul,abs_div,abs_of_pos np]
  calc
    _ ≤ (√(log (a n)) * √n / n) * (2*d/a n + 2*d/a n) :=
      mul_le_mul (div_le_div_of_nonneg_right hz np.le)
        ((abs_sub _ _).trans (add_le_add (bd m hm) (bd k hk))) (abs_nonneg _) (by positivity)
    _ = _ := by
      unfold gainScale d
      rw [sqrt_mul ap.le]
      field_simp
      linear_combination 8 * √(log (a n)) * eq

def drift (f : ℝ → ℝ) (n m k : ℕ) (t : ℝ) :=
  (1-t)*((bias f m + m/(2*n:ℝ)) - (bias f k + k/(2*n:ℝ)))

theorem bridge_peak (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hs : s ^ 2 = 1) (t : ℝ) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, k n ∈ band a p n) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | ¬ Peak (band a p n) (fun m => s * (tiltedGap f n (R n) m (k n) t
        (gcum f n (R n) w) - drift f n m (k n) t)) (height a p t n) (ε * gainScale a n)})
      atTop (𝓝 0) := by
  have hw := band_local ha hp hp1
  obtain ⟨L, -, hL⟩ := (nearF_basis _).eventually_iff.mp
    (hr.and ((nearF_m ha).eventually_gt_atTop 0))
  have tail : Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | √(log (a n)) * √n ≤ |white f n (R n) w (R n)|}) atTop (𝓝 0) := by
    have hz := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp ha)
    have lim := (tendsto_exp_atBot.comp ((tendsto_const_nhds (x := (1:ℝ))).add_atBot
      (tendsto_neg_atTop_atBot.comp hz))).const_mul 2
    rw [mul_zero] at lim
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ lim
    filter_upwards [hw.close L,hk,eventually_gt_atTop 0] with n u v hn
    simpa only [Function.comp_apply,sub_eq_add_neg] using
      white_tail hf hn (hn.trans_le (hL (u _ v)).1.1) (√(log (a n)))
  refine combine (anchored_peak hf hc hb ha cube hr hp hp1 hs t hk (half_pos he)) tail ?_
  filter_upwards [hw.close L,hk,eventually_gt_atTop 0,
    bridge_error hf hc hb ha cube hw (half_pos he)] with n u v hn err w h b
  simp only [not_le, not_not] at h b ⊢
  rw [show ε * gainScale a n = ε/2 * gainScale a n + ε/2 * gainScale a n by ring]
  apply h.move
  intro m hm
  have um := hL (u m hm)
  have uk := hL (u _ v)
  rw [gap_eq hf hc hb um.2 uk.2 (hn.trans_le um.1.1) um.1.2 uk.1.2 hn, drift,
    ← mul_sub, abs_mul, show |s| = 1 by rw [← Real.sqrt_sq_eq_abs, hs, sqrt_one], one_mul]
  convert (err m hm _ v _ b.le) using 1
  rw [← abs_neg (white _ _ _ _ _ / _ * _)]
  congr 1
  ring

end OracleCount.RegularSecond.AIC.LogScore
