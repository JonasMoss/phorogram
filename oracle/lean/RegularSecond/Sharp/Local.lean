module

public import RegularSecond.Sharp.Layout
public import RegularSecond.Shared.Slope

/-! # A near-minimizer has a bin width of order n^{-1/3} -/

open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {h a : ℝ}

/-- No constant is close to an increasing function. -/
theorem piece_ge {u d s c : ℝ} (hf : Continuous f) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hi : ∀ x y, u ≤ x → x ≤ y → y ≤ u + d → s * (y - x) ≤ f y - f x) :
    s ^ 2 * d ^ 3 / 64 ≤ ∫ x in Ioc u (u + d), (f x - c) ^ 2 := by
  have hint (p q : ℝ) : IntegrableOn (fun x => (f x - c) ^ 2) (Ioc p q) :=
    ((hf.sub continuous_const).pow 2).integrableOn_Ioc
  have sub (p q : ℝ) (hpq : q - p = d / 4) (h1 : u ≤ p) (h2 : q ≤ u + d)
      (h3 : ∀ x ∈ Ioc p q, (s * (d / 4)) ^ 2 ≤ (f x - c) ^ 2) :
      s ^ 2 * d ^ 3 / 64 ≤ ∫ x in Ioc u (u + d), (f x - c) ^ 2 := by
    have h4 := setIntegral_mono_on (integrableOn_const (C := (s * (d / 4)) ^ 2)
      measure_Ioc_lt_top.ne) (hint p q) measurableSet_Ioc h3
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), hpq, smul_eq_mul] at h4
    have h5 := setIntegral_mono_set (hint u (u + d)) (.of_forall fun x => sq_nonneg (f x - c))
      (Ioc_subset_Ioc h1 h2).eventuallySubset
    calc _ = d / 4 * (s * (d / 4)) ^ 2 := by ring
      _ ≤ _ := h4.trans h5
  rcases le_total c (f (u + d / 2)) with h | h
  · refine sub (u + 3 * d / 4) (u + d) (by ring) (by linarith) le_rfl fun x hx => ?_
    have h1 := hi (u + d / 2) x (by linarith) (by linarith [hx.1]) hx.2
    have h2 : s * (d / 4) ≤ s * (x - (u + d / 2)) := by gcongr; linarith [hx.1]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · refine sub u (u + d / 4) (by ring) le_rfl (by linarith) fun x hx => ?_
    have h1 := hi x (u + d / 2) hx.1.le (by linarith [hx.2]) (by linarith)
    have h2 : s * (d / 4) ≤ s * ((u + d / 2) - x) := by gcongr; linarith [hx.2]
    rw [show (f x - c) ^ 2 = (c - f x) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem bias_ge_piece (hf : Density f f') (hh : 0 < h) {u d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hi : ∀ x y, u ≤ x → x ≤ y → y ≤ u + d → s * (y - x) ≤ f y - f x)
    {j : ℤ} (hj : Ioc u (u + d) ⊆ cell h a j) :
    s ^ 2 * d ^ 3 / 64 ≤ ∫ x in cell h a j, (f x - avg f h a x) ^ 2 := by
  have h1 := piece_ge (c := mass f h a j / h) hf.continuous hd hs hi
  have hb := (hf.sq.sub (memLp_avg (a := a) hh hf.sq)).integrable_sq
  refine h1.trans (le_trans (le_of_eq ?_) (setIntegral_mono_set hb.integrableOn
    (.of_forall fun x => sq_nonneg (f x - avg f h a x)) hj.eventuallySubset))
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [avg, (bin_eq_iff hh).mpr (hj hx)]

theorem bias_ge_cell (hf : Density f f') (hh : 0 < h) (T : Finset ℤ) :
    ∑ j ∈ T, ∫ x in cell h a j, (f x - avg f h a x) ^ 2 ≤ bias f h a :=
  sum_le_hasSum T (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (hasSum_cells hh (hf.sq.sub (memLp_avg (a := a) hh hf.sq)).integrable_sq)

theorem bias_ge (hf : Density f f') {u l s : ℝ} (hl : 0 < l) (hs : 0 < s)
    (hi : ∀ x y, u ≤ x → x ≤ y → y ≤ u + l → s * (y - x) ≤ f y - f x) :
    ∃ c, 0 < c ∧ ∀ h a, 0 < h → c * min (h ^ 2) 1 ≤ bias f h a := by
  refine ⟨min (s ^ 2 * l / 128) (s ^ 2 * (l / 8) ^ 3 / 64), by positivity, fun h a hh => ?_⟩
  have hc1 := min_le_left (s ^ 2 * l / 128) (s ^ 2 * (l / 8) ^ 3 / 64)
  have hc2 := min_le_right (s ^ 2 * l / 128) (s ^ 2 * (l / 8) ^ 3 / 64)
  have hc0 : 0 ≤ min (s ^ 2 * l / 128) (s ^ 2 * (l / 8) ^ 3 / 64) := by positivity
  rcases le_or_gt h (l / 4) with hhl | hhl
  · refine (mul_le_mul hc1 (min_le_left _ _) (by positivity) (by positivity)).trans ?_
    set N := ⌊(l - h) / h⌋₊
    set i := bin h a u
    obtain ⟨u1, u2⟩ := (bin_eq_iff (h := h) (a := a) (x := u) hh).mp rfl
    have hN1 : (N:ℝ) * h ≤ l - h := by
      rw [← le_div_iff₀ hh]; exact Nat.floor_le (div_nonneg (by linarith) hh.le)
    have hN2 : l / 2 ≤ N * h := by
      have : (l - h) / h < N + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hh] at this
      linarith
    refine le_trans ?_ (bias_ge_cell hf hh ((Finset.range N).image fun k : ℕ => i + 1 + k))
    rw [Finset.sum_image fun x _ y _ hxy => by simpa using hxy]
    have h1 : ∑ _k ∈ Finset.range N, s ^ 2 * h ^ 3 / 64 ≤ ∑ k ∈ Finset.range N,
        ∫ x in cell h a (i + 1 + (k:ℕ)), (f x - avg f h a x) ^ 2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : (k:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
      have hk2 : ((k:ℝ) + 1) * h ≤ N * h := by gcongr
      have hk0 : 0 ≤ (k:ℝ) * h := by positivity
      refine bias_ge_piece (u := a + (i + 1 + k) * h) hf hh hh.le hs.le
        (fun x y hx hxy hy => hi x y (by linarith) hxy (by linarith)) (le_of_eq ?_)
      rw [cell]; push_cast; congr 1; ring
    refine le_trans ?_ h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (N:ℝ) * (s ^ 2 * h ^ 3 / 64) = N * h * (s ^ 2 * h ^ 2 / 64) := by ring
    rw [this]
    calc s ^ 2 * l / 128 * h ^ 2 = l / 2 * (s ^ 2 * h ^ 2 / 64) := by ring
      _ ≤ _ := by gcongr
  · refine (mul_le_mul hc2 (min_le_right _ _) (by positivity) (by positivity)).trans ?_
    rw [mul_one]
    have key (v : ℝ) (h1 : u ≤ v) (h2 : v + l / 8 ≤ u + l)
        (hb : bin h a v = bin h a (v + l / 8)) : s ^ 2 * (l / 8) ^ 3 / 64 ≤ bias f h a := by
      have h3 : Ioc v (v + l / 8) ⊆ cell h a (bin h a v) := by
        have b1 := (bin_eq_iff (h := h) (a := a) (x := v) hh).mp rfl
        have b2 := (bin_eq_iff hh).mp hb.symm
        exact fun x hx => ⟨b1.1.trans hx.1, hx.2.trans b2.2⟩
      have h4 := bias_ge_piece hf hh (by positivity : 0 ≤ l / 8) hs.le
        (fun x y hx hxy hy => hi x y (h1.trans hx) hxy (hy.trans h2)) h3
      simpa using h4.trans (by simpa using bias_ge_cell (a := a) hf hh {bin h a v})
    by_contra hcon
    have n1 : bin h a u ≠ bin h a (u + l / 8) := fun h' => hcon (key u le_rfl (by linarith) h')
    have n2 : bin h a (u + l / 8) ≠ bin h a (u + l / 8 + l / 8) := fun h' =>
      hcon (key (u + l / 8) (by linarith) (by linarith) h')
    have mono (x y : ℝ) (hxy : x ≤ y) : bin h a x ≤ bin h a y := by
      unfold bin
      have : (x - a) / h ≤ (y - a) / h := by gcongr
      have := Int.ceil_mono this
      omega
    have m1 := mono u (u + l / 8) (by linarith)
    have m2 := mono (u + l / 8) (u + l / 8 + l / 8) (by linarith)
    have m3 : bin h a u + 2 ≤ bin h a (u + l / 8 + l / 8) := by omega
    obtain ⟨b1, b2⟩ := (bin_eq_iff (h := h) (a := a) (x := u) hh).mp rfl
    obtain ⟨b3, b4⟩ := (bin_eq_iff (h := h) (a := a) (x := u + l / 8 + l / 8) hh).mp rfl
    have m4 : (bin h a u : ℝ) + 2 ≤ bin h a (u + l / 8 + l / 8) := by exact_mod_cast m3
    nlinarith

theorem Layout.bias_ge (L : Layout) :
    ∃ c, 0 < c ∧ ∀ h a, 0 < h → c * min (h ^ 2) 1 ≤ bias L.f h a := by
  have w0 := L.w_pos 0
  have p0 := L.p_pos 0
  refine RegularSecond.bias_ge L.density (u := L.x 0 + L.w 0 / 8) (l := L.w 0 / 8)
    (s := 3 * (L.p 0 / L.w 0 ^ 2)) (by positivity) (by positivity) fun x y hx hxy hy => ?_
  rw [L.f_eq (j := 0) (y := y) ⟨by linarith, by linarith⟩,
    L.f_eq (j := 0) (y := x) ⟨by linarith, by linarith⟩, Layout.bump, Layout.bump, ← mul_sub]
  have h1 := psi_incr (s := (x - L.x 0) / L.w 0) (t := (y - L.x 0) / L.w 0)
    (by rw [le_div_iff₀ w0]; linarith) (by gcongr) (by rw [div_le_iff₀ w0]; linarith)
  calc _ = L.p 0 / L.w 0 * (3 * ((y - L.x 0) / L.w 0 - (x - L.x 0) / L.w 0)) := by
        field_simp; ring
    _ ≤ _ := by gcongr

/-- **Localization** of near-minimizers. -/
theorem Layout.localize (L : Layout) : ∃ c C, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))), ∀ h a, 0 < h →
      risk L.f n h a ≤ bestRisk 𝒢 L.f n + 1 / n →
        c * (n:ℝ) ^ (-(1/3) : ℝ) ≤ h ∧ h ≤ C * (n:ℝ) ^ (-(1/3) : ℝ) := by
  obtain ⟨b, hb, hbias⟩ := L.bias_ge
  set A := ∫ t, L.f' t ^ 2
  set F := ∫ t, L.f t ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  set D := A + 1 + 1 + F with hD
  have hD0 : 0 < D := by positivity
  refine ⟨1 / D, √(D / b), by positivity, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(2/3) : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_lt_const (by positivity : 0 < b / D), eventually_ge_atTop 1]
    with n hn hn1 𝒢 h𝒢 h a hh hr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  set t := (n:ℝ) ^ (-(1/3) : ℝ) with ht'
  have t0 : 0 < t := by positivity
  have t2 : (n:ℝ) ^ (-(2/3) : ℝ) = t ^ 2 := by
    rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have t3 : 1 / (n:ℝ) = t ^ 3 := by
    rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [Real.rpow_neg_one]
  have t1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
  have h1 := bestRisk_upper L.density h𝒢 hn1
  have h2 := risk_eq' (a := a) L.density hh hn1
  have h3 := integral_avg_sq_le (a := a) hh L.density.sq
  have h4 : (∫ x, avg L.f h a x ^ 2) / n ≤ F * t ^ 3 := by
    rw [← t3, mul_one_div]; gcongr
  have h6 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
  rw [t2] at h1 hn
  rw [t3] at hr
  have h7 : bias L.f h a + 1 / (n * h) ≤ D * t ^ 2 := by
    have : F * t ^ 3 ≤ F * t ^ 2 := by gcongr
    have e : D * t ^ 2 = (A + 1) * t ^ 2 + t ^ 2 + F * t ^ 2 := by rw [hD]; ring
    linarith
  constructor
  · have h8 : 1 / (n * h) ≤ D * t ^ 2 := by linarith [bias_nonneg L.f h a]
    rw [← one_div_mul_one_div, t3, mul_one_div, div_le_iff₀ hh] at h8
    have h9 : t ≤ D * h := by
      have : t ^ 2 * t ≤ t ^ 2 * (D * h) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hD0]; linarith
  · have h8 : b * min (h ^ 2) 1 ≤ D * t ^ 2 := by
      have : 0 < 1 / (n * h) := by positivity
      linarith [hbias h a hh]
    rw [lt_div_iff₀ hD0] at hn
    have h9 : min (h ^ 2) 1 = h ^ 2 := by
      by_contra h'
      have h10 : min (h ^ 2) 1 = 1 := (min_choice _ _).resolve_left h'
      rw [h10] at h8; linarith
    rw [h9] at h8
    have h10 : h ^ 2 ≤ (√(D / b) * t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hb]; linarith
    exact le_of_sq_le_sq h10 (by positivity)

end OracleCount.RegularSecond
