import ScanCount.Cross
import Mathlib.Tactic

/-! # Samples without large errors

Outside an event of probability at most n^(-p), the error of every bin of width at least w is at most
a multiple of the square root of log n times its mean count. Every near-best fit then loses at most
a multiple of k log n / n. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised Penalised.Extreme Penalised.Extreme.Fast
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- The width is at least log n / n times any constant. -/
theorem wide_enough {w : ℕ → ℝ} (hw : Dense w) (B : ℝ) : ∀ᶠ n : ℕ in atTop, B*Real.log n ≤ n*w n := by
  filter_upwards [hw.dense.eventually_ge_atTop B, eventually_ge_atTop 2] with n h1 h2
  have : 0 < Real.log n := Real.log_pos (by exact_mod_cast h2)
  rwa [le_div_iff₀ this] at h1

theorem good_event {w : ℕ → ℝ} (h : Reg f g c F K) (hw : Dense w) (p : ℕ) : ∃ A > 0, ∀ᶠ n : ℕ in atTop,
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (sampleLaw f n).real E ≤ 1/(n:ℝ)^p ∧
      ∀ X ∉ E, PrefixBudget (densLaw f) X (w n) (A*Real.log n) 1 := by
  have hc := h.c_pos
  have hF := h.F_pos
  obtain ⟨B, hB, hall⟩ := prefix_bins
  refine ⟨64*(4*F/c+2)*(2*(p+3)), by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [wide_enough hw 1, wide_enough hw (2*(2*(p+3))/c), eventually_ge_atTop 2,
    hlog.eventually_ge_atTop 1, eventually_ge_atTop ⌈192*(B*(4*F/c+1))⌉₊, hw.positive]
    with n b1 b2 hn b3 b4 hw0
  have hprob := h.dens.prob
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have b4' : 192*(B*(4*F/c+1)) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast b4)
  obtain ⟨R, r0, ri, re, hu⟩ := hall (w := w n) (x := 2*(p+3)*Real.log n) h.dens hn h.slopes hc hF hw0
    (by nlinarith [show (0:ℝ) ≤ p by positivity]) (by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at b2
      linarith)
  have hR : MeasureTheory.Measure.real (sampleLaw f n) {X | 1 ≤ R X} ≤ 1/(n:ℝ)^p := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ r0) ri 1
    rw [one_mul] at h1
    refine h1.trans (re.trans ?_)
    have e1 : Real.exp (-(2*(p+3)*Real.log n)/2) = 1/(n:ℝ)^(p+3) := by
      rw [show -(2*((p:ℝ)+3)*Real.log n)/2 = -(((p+3:ℕ):ℝ)*Real.log n) by push_cast; ring, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log hn0, one_div]
    rw [e1]
    have e2 : 1/w n ≤ n := by rw [div_le_iff₀ hw0]; linarith
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have e3 : 192/w n*(B*(4*F/c+1)*(1/(n:ℝ)^(p+3))) = (192*(B*(4*F/c+1)))*(1/w n)*(1/(n:ℝ)^(p+3)) := by ring
    rw [e3]
    calc _ ≤ (n:ℝ)*n*(1/(n:ℝ)^(p+3)) := by gcongr
      _ = 1/(n:ℝ)^p*(1/n) := by field_simp; ring
      _ ≤ 1/(n:ℝ)^p*1 := by gcongr; rw [div_le_one hn0]; exact hn1
      _ = _ := mul_one _
  set T := {X | ¬ PrefixBudget (densLaw f) X (w n) (longPrice c F (2*(p+3)*Real.log n)) (R X)}
  have hT : (sampleLaw f n) T = 0 := ae_iff.mp hu
  refine ⟨toMeasurable (sampleLaw f n) ({X | 1 ≤ R X} ∪ T), measurableSet_toMeasurable _ _, ?_, fun X hX => ?_⟩
  · rw [measureReal_def, measure_toMeasurable]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) hR
    exact (measure_union_le _ _).trans (by rw [hT, add_zero])
  · have h1 : X ∉ {X | 1 ≤ R X} ∪ T := fun h' => hX (subset_toMeasurable _ _ h')
    simp only [mem_union, not_or, T, mem_ofPred_eq, not_le, not_not] at h1
    have e : 64*(4*F/c+2)*(2*((p:ℝ)+3))*Real.log n = longPrice c F (2*(p+3)*Real.log n) := by
      unfold longPrice; ring
    rw [e]
    intro S hS hd
    obtain ⟨Y, y0, y1, y2⟩ := h1.2 S hS hd
    exact ⟨Y, y0, y1.trans h1.1.le, y2⟩

/-- The error of one bin. -/
theorem Reg.one_err (h : Reg f g c F K) (hn : 0 < n) {w T : ℝ} (hw : 0 < w) (hT : 0 ≤ T)
    (hX : PrefixBudget (densLaw f) X w T 1) {e : ℝ × ℝ} (h0 : 0 ≤ e.1) (h1 : w ≤ e.2 - e.1) (h2 : e.2 ≤ 1) :
    n*ShortBins.noise f X e ≤ F*(T+1) := by
  obtain ⟨Y, y0, y1, y2⟩ := hX {e} (by simp [h0, h1, h2]) (by simp)
  simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton] at y0 y1 y2
  have h3 : e.1 < e.2 := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 := y2 e.2 (right_mem_Icc.mpr h3.le)
  rw [centered_eq h.dens hn X h0 h3.le h2, mean, ShortBins.law_bin h.dens h0 h3.le h2] at h4
  have h5 := (h.slopes _ _ h0 h3.le h2)
  have h7 : 0 ≤ n*(prim f e.2 - prim f e.1) := by
    have := h.c_pos
    have : 0 ≤ c*(e.2-e.1) := mul_nonneg this.le (by linarith)
    exact mul_nonneg hn'.le (by linarith [h5.1])
  have h6 : (n*massErr f X e.1 e.2)^2 ≤ (T+1)*(n*(F*(e.2-e.1))) := by
    refine h4.trans ((mul_le_mul_of_nonneg_right (show T + Y e ≤ T + 1 by linarith) h7).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5.2 hn'.le) (by linarith)
  rw [ShortBins.noise, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_left ?_ hn'
  linarith

/-- All bins of a partition. -/
theorem Reg.good_noise (h : Reg f g c F K) (hn : 0 < n) {w T : ℝ} (hw : 0 < w) (hT : 0 ≤ T)
    (hX : PrefixBudget (densLaw f) X w T 1) (hl : Chain w 0 1 l) :
    ShortBins.total (ShortBins.noise f X) l ≤ F*(T+1)/n*l.length := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← total_one, ← total_mul]
  refine total_mono fun e he => ?_
  obtain ⟨h0, h1, h2⟩ := Chain.mem hl hw e he
  rw [mul_one, le_div_iff₀ hn', mul_comm]
  exact h.one_err hn hw hT hX h0 h1 h2

/-- The centred cross term, with pieces of length at most s. -/
theorem Reg.good_cross (h : Reg f g c F K) (hn : 0 < n) {w T s : ℝ} (hw : 0 < w) (hT : 0 ≤ T)
    (hX : PrefixBudget (densLaw f) X w T 1) (hl : Chain w 0 1 l) (hs : 2*w ≤ s) :
    |ShortBins.total (cen f X) l| ≤ 1/4*ShortBins.total (ShortBins.bias f) l + 2/s*(F*(T+1)/n) +
      (2*K*s^2 + K*F/2*(T/(n*s) + 1/n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < s := by linarith
  have hF := h.F_pos
  obtain ⟨l', c1, c2, c3⟩ := Chain.chop hl hn hw h.dens.cont (show (0:ℝ) < 1/4 by norm_num) hs X
  obtain ⟨D, hD, hsum⟩ := Chain.bins c1 hw
  have hin : ∀ e ∈ D, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 := fun e he => hD.1.proper e he
  have hone : ∑ e ∈ D, (e.2-e.1) = 1 := by rw [hsum fun e => e.2-e.1, Chain.length c1, sub_zero]
  have m1 := (h.family (T := T) (d := 1/s) (L := n*s^3) (s := 1) hn hw (by positivity) (by positivity)
    one_pos hT (by field_simp) hX D (ε := T/(n*s^3)) (fun e he => ⟨(hin e he).1, (hin e he).2.2, hD.2 e he⟩)
    (fun a ha b hb hab => hD.1.disjoint ha hb hab) (fun e he => by
      have h1 := c2 e (Chain.bins_mem hsum e he)
      have h2 : (e.2-e.1)*(1/s) ≤ 1 := by rw [mul_one_div, div_le_one hs0]; exact h1
      exact ⟨h2, mul_le_of_le_one_left (by positivity) h2⟩)).1
  rw [hone, ← Finset.mul_sum] at m1
  have m2 : |ShortBins.total (cen f X) l'| ≤ 2*K*s^2 + K*F/2*(T/(n*s) + 1/n) := by
    rw [← hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left m1 (sq_nonneg s)
    have e1 : s^2*((1/s)^2*∑ e ∈ D, |cen f X e|) = ∑ e ∈ D, |cen f X e| := by field_simp
    rw [e1] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp; ring
  have m3 : ShortBins.total (fun e => if s/2 ≤ e.2-e.1 then ShortBins.noise f X e else 0) l' ≤
      2/s*(F*(T+1)/n) := by
    have h1 : ShortBins.total (fun e => if s/2 ≤ e.2-e.1 then ShortBins.noise f X e else 0) l' ≤
        ShortBins.total (fun e => 2/s*(F*(T+1)/n)*(e.2-e.1)) l' := by
      refine total_mono fun e he => ?_
      obtain ⟨h0, h1, h2⟩ := Chain.mem c1 hw e he
      have h4 : 0 ≤ F*(T+1)/n := by positivity
      split_ifs with h3
      · have h5 : ShortBins.noise f X e ≤ F*(T+1)/n := by
          rw [le_div_iff₀ hn', mul_comm]; exact h.one_err hn hw hT hX h0 h1 h2
        have h6 : 1 ≤ 2/s*(e.2-e.1) := by rw [div_mul_eq_mul_div, one_le_div hs0]; linarith
        calc _ ≤ F*(T+1)/n*1 := by linarith
          _ ≤ F*(T+1)/n*(2/s*(e.2-e.1)) := by gcongr
          _ = _ := by ring
      · have : 0 ≤ e.2 - e.1 := by linarith
        positivity
    refine h1.trans (le_of_eq ?_)
    rw [total_mul, Chain.length c1]; ring
  have m4 : |ShortBins.total (cen f X) l| ≤ |ShortBins.total (cen f X) l - ShortBins.total (cen f X) l'| +
      |ShortBins.total (cen f X) l'| := by
    have := abs_add_le (ShortBins.total (cen f X) l - ShortBins.total (cen f X) l') (ShortBins.total (cen f X) l')
    rwa [sub_add_cancel] at this
  have m5 : 1/(4*(1/4:ℝ)) = 1 := by norm_num
  rw [m5, one_mul] at c3
  linarith

/-- The squared bias of a bin and of k equal bins. -/
theorem Reg.bias_top (h : Reg f g c F K) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ShortBins.bias f (a, b) ≤ K^2*(b-a)^3 := by
  obtain ⟨y, hy, e1⟩ := avg_exists h.dens.cont hab
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hab.le
    ((((h.dens.cont.sub continuous_const).pow 2 : Continuous fun x => (f x - avg f (a, b))^2)).intervalIntegrable _ _)
    (intervalIntegrable_const (c := (K*(b-a))^2)) fun x hx => by
      change (f x - avg f (a, b))^2 ≤ _
      rw [e1, ← sq_abs (f x - f y)]
      refine pow_le_pow_left₀ (abs_nonneg _) ((h.lip ⟨ha.trans hx.1, hx.2.trans hb⟩
        ⟨ha.trans hy.1, hy.2.trans hb⟩).trans ?_) 2
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) h.K_pos.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  exact (show ShortBins.bias f (a, b) ≤ (b-a)*(K*(b-a))^2 from h1).trans (le_of_eq (by ring))

theorem Reg.even (h : Reg f g c F K) {k : ℕ} (hk : 0 < k) {w : ℝ} (hkw : k*w ≤ 1) :
    ∃ l, Chain w 0 1 l ∧ l.length = k ∧ (0 < w → ShortBins.total (ShortBins.bias f) l ≤ K^2/k^2) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨l, l1, l2, l3⟩ := even_chain (1/(k:ℝ)) k 0
  have e : (0:ℝ) + k*(1/k) = 1 := by field_simp; ring
  rw [e] at l1
  refine ⟨l, Chain.mono l1 (by rw [le_div_iff₀ hk']; linarith), l2, fun _ => ?_⟩
  have h1 : ShortBins.total (ShortBins.bias f) l ≤ ShortBins.total (fun _ => K^2/k^3*1) l := by
    refine total_mono fun e he => ?_
    obtain ⟨h0, _, h2⟩ := Chain.mem l1 (by positivity) e he
    have h3 := l3 e he
    have : 0 < 1/(k:ℝ) := by positivity
    have h4 := h.bias_top (a := e.1) (b := e.2) h0 (by linarith) h2
    rw [h3] at h4
    refine h4.trans (le_of_eq (by field_simp))
  refine h1.trans (le_of_eq ?_)
  rw [total_mul, total_one, l2]; field_simp

theorem l1_gain (h : Reg f g c F K) (hn : 0 < n) {w : ℝ} (hw : 0 < w) (hl : Chain w 0 1 l) :
    ShortBins.square f (0, 1) - ShortBins.total (ShortBins.gain X) l + 2*com f X =
      ShortBins.total (ShortBins.bias f) l - ShortBins.total (ShortBins.noise f X) l +
        2*ShortBins.total (cen f X) l := by
  rw [hl.gain_eq hw h.dens.cont, Chain.risk_cen hl hw h.dens.cont hn]

/-- **The loss of a near-best fit on a good sample.** -/
theorem Reg.good_loss (h : Reg f g c F K) : ∃ C > 0, ∀ (n : ℕ) (X : Fin n → ℝ) (w T σ : ℝ) (k : ℕ)
    (l : List (ℝ × ℝ)), 0 < n → 0 < w → 1 ≤ T → PrefixBudget (densLaw f) X w T 1 → 0 < k → k*w ≤ 1 →
      (n:ℝ) ≤ k^3*T → Chain w 0 1 l → l.length = k →
      (∀ l', Chain w 0 1 l' → l'.length = k →
        ShortBins.total (ShortBins.gain X) l' ≤ ShortBins.total (ShortBins.gain X) l + σ) →
      ShortBins.total (ShortBins.bias f) l + ShortBins.total (ShortBins.noise f X) l ≤ C*(k*T/n) + 2*σ := by
  have hF := h.F_pos
  have hK := h.K_pos
  set R := 8*K + K*F + 2*F with hR
  have hR0 : 0 < R := by positivity
  refine ⟨6*F + 3*K^2 + 8*R, by positivity, ?_⟩
  intro n X w T σ k l hn hw hT hX hk hkw hnk hl hlk hbest
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set a := (k:ℝ)*T/n with ha
  have ha0 : 0 < a := by positivity
  have a1 : 1/(k:ℝ)^2 ≤ a := by
    rw [ha, div_le_div_iff₀ (by positivity) hn', one_mul]; linarith
  have a2 : 1/(n:ℝ) ≤ a := by
    rw [ha]; gcongr; exact one_le_mul_of_one_le_of_one_le hk1 hT
  have a3 : F*(T+1)/n*k ≤ 2*F*a := by
    have : F*(T+1)/n*k ≤ F*(T+T)/n*k := by gcongr
    refine this.trans (le_of_eq (by rw [ha]; ring))
  have hcr : ∀ l', Chain w 0 1 l' → |ShortBins.total (cen f X) l'| ≤
      1/4*ShortBins.total (ShortBins.bias f) l' + R*a := fun l' hl' => by
    refine (h.good_cross hn hw (by linarith) hX hl' (s := 2/k) (by rw [le_div_iff₀ hk']; linarith)).trans ?_
    have e1 : 2/(2/(k:ℝ))*(F*(T+1)/n) = F*(T+1)/n*k := by field_simp
    have e2 : 2*K*(2/(k:ℝ))^2 = 8*K*(1/k^2) := by ring
    have e3 : T/(n*(2/(k:ℝ))) = a/2 := by rw [ha]; field_simp
    rw [e1, e2, e3]
    have b1 : 8*K*(1/(k:ℝ)^2) ≤ 8*K*a := by gcongr
    have b2 : K*F/2*(a/2+1/n) ≤ K*F/2*(a/2+a) := by gcongr
    have b3 : 0 ≤ K*F*a := by positivity
    rw [hR]; linarith
  obtain ⟨m, m1, m2, m3⟩ := h.even hk hkw
  have m3 := m3 hw
  have g1 := hbest m m1 m2
  have g2 := l1_gain h hn hw hl (X := X)
  have g3 := l1_gain h hn hw m1 (X := X)
  have n1 := h.good_noise hn hw (by linarith) hX hl
  rw [hlk] at n1
  have n2 : 0 ≤ ShortBins.total (ShortBins.noise f X) m := List.sum_nonneg fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ShortBins.noise_nonneg (by linarith [(Chain.mem m1 hw e he).2.1])
  have x1 := abs_le.mp (hcr l hl)
  have x2 := abs_le.mp (hcr m m1)
  have b4 : K^2/(k:ℝ)^2 ≤ K^2*a := by
    calc K^2/(k:ℝ)^2 = K^2*(1/k^2) := by ring
      _ ≤ _ := by gcongr
  have : (6*F + 3*K^2 + 8*R)*a = 6*F*a + 3*(K^2*a) + 8*(R*a) := by ring
  rw [this]
  linarith

end OracleCount.ScanCount
