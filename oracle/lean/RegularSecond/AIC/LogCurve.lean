module
public import RegularSecond.AIC.LogBias

/-! # Deterministic likelihood risk on the critical band
See oracle/notes/regular-ranking.md sections 14.1 and 15.11. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A C : ℝ}

def curve (f : ℝ → ℝ) (n m : ℕ) := bias f m + m/(2*n:ℝ)
def floorValue (a : ℕ → ℝ) (n : ℕ) := 3*a n/(4*n:ℝ)

theorem curve_eq (h : 0 < fisher f f') (hn : 0 < n) (hm : 0 < m) :
    curve f n m - floorValue (optimum f f') n =
      (bias f m - fisher f f' / (24*(m:ℝ)^2)) +
      ((m:ℝ) - optimum f f' n)^2 * (2*m + optimum f f' n) / (4*(m:ℝ)^2*n) := by
  have eq : fisher f f' = 6 * optimum f f' n ^ 3 / n := by
    rw [optimum_cube h]; field_simp
  unfold curve floorValue
  rw [eq]
  field_simp
  ring

theorem near_remainder (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ m : ℕ, optimum f f' n ≤ 2*m →
      |bias f m - fisher f f' / (24*(m:ℝ)^2)| ≤ D * (√(optimum f f' n)/n) := by
  have h := fisher_pos hf.toUnitH1 hc hb
  obtain ⟨K,hK,hb'⟩ := bias_expansion hf hc hb
  obtain ⟨M,hM⟩ := eventually_atTop.1 hb'
  refine ⟨48*K/fisher f f', by positivity, ?_⟩
  filter_upwards [(optimum_top h).eventually_gt_atTop (2*M),eventually_gt_atTop 0]
    with n h1 hn m hm
  set a := optimum f f' n
  have ap : 0 < a := lt_of_le_of_lt (by positivity) h1
  have mp : (0:ℝ) < m := by linarith
  have r : √a ≤ 2*√m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt ap.le,mul_pow,sq_sqrt mp.le]
    linarith
  have l : a^2 * √a ≤ 8 * (m^2 * √(m:ℝ)) := by
    calc
      _ ≤ (2*(m:ℝ))^2 * (2*√m) := by gcongr
      _ = _ := by ring
  refine (hM m (by exact_mod_cast (show (M:ℝ) ≤ m by linarith))).trans ?_
  calc
    _ ≤ 8*K / (a^2 * √a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_left l hK.le using 1
      ring
    _ = 48*K/fisher f f' * (√a/n) := by
      have hcub : fisher f f' = 6*a^3/n := by
        unfold a; rw [optimum_cube h]; field_simp
      rw [hcub]
      field_simp
      ring_nf
      rw [sq_sqrt ap.le]

theorem small_price {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (D : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, D * (√(a n)/n) ≤ ε * gainScale a n := by
  filter_upwards [(tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp ha)).eventually_ge_atTop
    (2*D/ε), ha.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h p hn
  have u : 2*D ≤ √(log (a n))*ε := (div_le_iff₀ he).mp h
  unfold gainScale
  rw [sqrt_mul p.le]
  field_simp
  nlinarith

theorem critical_flat (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ∈ band (optimum f f') (3/4) n,
      |curve f n m - floorValue (optimum f f') n| ≤ ε * gainScale (optimum f f') n := by
  have h := fisher_pos hf.toUnitH1 hc hb
  have ha := optimum_top h
  obtain ⟨D,hd,u⟩ := near_remainder hf hc hb
  have hw := band_local ha (p := 3/4) (by norm_num) (by norm_num)
  filter_upwards [u,hw.close 2,small_price ha (D+2) he,ha.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 hn m hm
  set a := optimum f f' n
  have e : 2 * |(m:ℝ)-a| ≤ a := by simpa using (h2 m hm).2
  have l : a ≤ 2*m := by linarith [neg_le_abs ((m:ℝ)-a)]
  have mp : (0:ℝ) < m := by linarith
  have b : |(m:ℝ)-a| ≤ a^(3/4:ℝ) := by
    obtain ⟨i,j⟩ := mem_Icc.mp hm
    rw [abs_le]
    constructor <;> linarith [Nat.ceil_le.mp i,
      (Nat.le_floor_iff (by positivity : 0 ≤ a+a^(3/4:ℝ))).mp j]
  have r : ((m:ℝ)-a)^2 ≤ a * √a := by
    calc
      _ = |(m:ℝ)-a|^2 := (sq_abs _).symm
      _ ≤ (a^(3/4:ℝ))^2 := by gcongr
      _ = _ := by
        rw [sqrt_eq_rpow, ← rpow_one_add' h4.le (by norm_num), ← rpow_natCast,
          ← rpow_mul h4.le]; norm_num
  have g : ((m:ℝ)-a)^2 * (2*m+a) / (4*(m:ℝ)^2*n) ≤ 2 * (√a/n) := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ a*√a*(2*m+a) := by gcongr
      _ ≤ (2*m:ℝ)*√a*(2*m+2*m) := by gcongr
      _ = _ := by field_simp; ring
  rw [curve_eq h hn (by exact_mod_cast mp)]
  refine (abs_add_le _ _).trans (le_trans ?_ h3)
  rw [abs_of_nonneg (by positivity : 0 ≤ ((m:ℝ)-a)^2 * (2*m+a)/(4*(m:ℝ)^2*n)),
    add_mul]
  exact add_le_add (h1 m l) g

theorem critical_peak (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') (3/4) n)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => sampleLaw f n
      {X | ¬ Peak (band (optimum f f') (3/4) n) (fun m =>
        s * (observed f r t m X - observed f r t (k n) X))
        (√(4+2*t+t^2) * gainScale (optimum f f') n) (ε * gainScale (optimum f f') n)})
      atTop (𝓝 0) := by
  have lim := sample_peak hf.toUnitH1 hc hb r (p := 3/4) (by norm_num) (by norm_num)
    hs t hk (half_pos he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => bot_le) ?_
  let d := ε/(4*(1+|1-t|))
  have dp : 0 < d := by unfold d; positivity
  filter_upwards [critical_flat hf hc hb dp,hk,gain_pos (optimum_top (fisher_pos hf.toUnitH1 hc hb))]
    with n flat ref gp
  apply measure_mono
  intro X bad good
  apply bad
  have eq : √(4+2*t+t^2) * gainScale (optimum f f') n =
      height (optimum f f') (3/4) t n := by
    unfold height residual
    rw [show 4*((1+t)^2/3+1)*(3/4) = 4+2*t+t^2 by ring]
  rw [eq,show ε * gainScale (optimum f f') n =
    ε/2 * gainScale (optimum f f') n + ε/2 * gainScale (optimum f f') n by ring]
  apply good.move
  intro m hm
  rw [← mul_sub, sub_sub_cancel,abs_mul,
    show |s| = 1 by rw [← sqrt_sq_eq_abs,hs,sqrt_one],one_mul]
  change |(1-t)*(curve f n m - curve f n (k n))| ≤ _
  rw [abs_mul]
  have u : |1-t| ≤ 1+|1-t| := by linarith
  refine (mul_le_mul_of_nonneg_right u (abs_nonneg _)).trans ?_
  have w := (abs_sub_le (curve f n m) (floorValue (optimum f f') n) (curve f n (k n)))
  rw [abs_sub_comm (floorValue _ _)] at w
  have b := w.trans (add_le_add (flat m hm) (flat _ ref))
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1+|1-t|)).trans ?_
  unfold d
  field_simp
  linarith

end OracleCount.RegularSecond.AIC.LogScore
