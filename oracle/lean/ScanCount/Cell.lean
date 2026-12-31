import ScanCount.Cross
import ShortBins.Trial
import Penalised.FastWindow
import Mathlib.Tactic

/-! # A good partition of one cell

Take u bins of equal width per unit and put y narrow bins per unit at the cuts, each at the best
place in a small window. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised Penalised.Extreme Penalised.Extreme.Fast
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K A B : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- m bins of equal width and a narrow bins at given places. -/
theorem Reg.cell_chain (h : Reg f g c F K) (X : Fin n → ℝ) {w v s : ℝ} (hw : 0 < w) (hv : 0 ≤ v)
    (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 1) {m a : ℕ} (ham : a < m) (hs : s = (B-A)/m) (hvs : v + w ≤ s)
    {U : ℕ → ℝ} (hU : ∀ q, A + q*s ≤ U q ∧ U q + w ≤ A + q*s + v) :
    ∃ l, Chain w A B l ∧ l.length = m + a ∧
      ShortBins.total (ShortBins.bias f) l ≤ ∑ q ∈ Finset.range m,
        ShortBins.bias f (A + (q:ℝ)*s, A + ((q+1:ℕ):ℝ)*s) + v*(2*s)*(2*K^2) ∧
      ∑ q ∈ Finset.range a, ShortBins.noise f X (U (q+1), U (q+1) + w) ≤
        ShortBins.total (ShortBins.noise f X) l := by
  have hm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs0 : 0 < s := by rw [hs]; exact div_pos (by linarith) hm
  have e1 : A + (m:ℝ)*s = B := by rw [hs]; field_simp; ring
  have hsq : ∀ q : ℕ, q ≤ m → ∫ x in (A+(q:ℝ)*s)..B, g x^2 ≤ K^2 := fun q hq => by
    have hq' : (q:ℝ)*s ≤ m*s := by gcongr
    have h0 : 0 ≤ (q:ℝ)*s := by positivity
    have h1 : A + (q:ℝ)*s ≤ B := by linarith
    have h2 := intervalIntegral.integral_mono_on h1 (h.dens.sq _ _) (intervalIntegrable_const (c := K^2))
      fun x hx => by
        have := abs_le.mp (h.slope x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        exact sq_le_sq' (by linarith [this.1]) this.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    exact h2.trans (mul_le_of_le_one_left (sq_nonneg K) (by linarith))
  have hstep : ∀ i : ℕ, A + ((i+1:ℕ):ℝ)*s - (A + (i:ℝ)*s) = s := fun i => by push_cast; ring
  obtain ⟨l, h1, h2, h3, h4⟩ := ShortBins.tail (f := f) (g := g) (w := w) (v := v) (h := s)
    (p := fun i => A + (i:ℝ)*s) (u := U) (j := m) h.dens X hw hv (fun i _ => by simp only [hstep]; exact hvs)
    (fun i _ => (hstep i).le) hU (m-1) 0 a A (by omega) (by omega) (by simp) (by simpa using hv)
  simp only [e1, zero_add, Nat.sub_add_cancel (by omega : 1 ≤ m)] at h1 h2 h3 h4
  refine ⟨l, h1, h2, h3.trans ?_, by simpa [add_comm] using h4⟩
  have h5 := hsq 0 (by omega)
  have h6 := hsq 1 (by omega)
  gcongr
  linarith

theorem dd_top {w : ℕ → ℝ} (hw : Dense w) : Tendsto (dd w) atTop atTop := hw.scales.count_top

/-- A narrow bin is much shorter than a unit. -/
theorem width_zero {w : ℕ → ℝ} (hw : Dense w) : Tendsto (fun n => dd w n*w n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (Real.exp (Fast.gap w n/2))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_exp_atTop.comp (hw.gap_top.atTop_div_const (by norm_num))).inv_tendsto_atTop
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hw.positive, (dd_top hw).eventually_ge_atTop 0] with n h1 h2 using by positivity
  · filter_upwards [hw.scales.identity, hw.gap_top.eventually_ge_atTop 1,
      (dd_top hw).eventually_ge_atTop 0] with n ⟨h1, _, h2⟩ h3 h4
    have e1 : (1:ℝ) ≤ Fast.gap w n^(1/3:ℝ) := Real.one_le_rpow h3 (by norm_num)
    rw [← one_div, le_div_iff₀ (Real.exp_pos _)]
    calc dd w n*w n*Real.exp (Fast.gap w n/2) = dd w n*Real.exp (Fast.gap w n/2)*w n*1 := by ring
      _ ≤ dd w n*Real.exp (Fast.gap w n/2)*w n*Fast.gap w n^(1/3:ℝ) := by gcongr
      _ = 1 := h2

theorem window_zero {w : ℕ → ℝ} (hw : Dense w) : Tendsto (fun n => dd w n*Fast.window w n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1/Fast.gap w n^7) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hw.gap_top)
  refine h1.congr' ?_
  filter_upwards [(dd_top hw).eventually_gt_atTop 0] with n hn
  change _ = dd w n*(1/(dd w n*_))
  field_simp

set_option maxHeartbeats 1000000 in
/-- **A good partition of one cell.** -/
theorem Reg.cell (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 1)
    {α ζ v₀ u y ε : ℝ} (hζ : 0 < ζ) (hα : ∀ x ∈ Icc A B, g x^2/12 + ζ ≤ α) (hv0 : 0 ≤ v₀)
    (hv : ∀ x ∈ Icc A B, v₀ ≤ f x) (hu : 0 < u) (hy : 0 ≤ y) (hyu : y ≤ u) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ ε ∧ ∀ X, ∃ l, Chain (w n) A B l ∧
        (l.length:ℝ) ≤ dd w n*((B-A)*(u+y)) + 1 ∧
        dd w n^2*ShortBins.total (ShortBins.bias f) l ≤ (B-A)*(α/u^2) + ε ∧
        (B-A)*(v₀*y) - ε - Y X ≤ dd w n^2*ShortBins.total (ShortBins.noise f X) l := by
  have hK := h.K_pos
  have hc := h.c_pos
  have hF := h.F_pos
  have hAB' := sub_pos.mpr hAB
  obtain ⟨ρ, hρ, hbn⟩ := h.bias_near hζ
  set δ := min (1/100) (ε/(12*(v₀*y+1))) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδε : 6*δ*(v₀*y) ≤ ε/2 := by
    have h1 : δ ≤ ε/(12*(v₀*y+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hv0 hy]
  have hmiss := hw.window_miss h.dens h.slopes hc hF hδ0 (min_le_left _ _)
  have hgrid := hw.window_grid hδ0 (min_le_left _ _)
  have t1 : Tendsto (fun n => v₀*(y+1)*missRate δ (Fast.gap w n)) atTop (𝓝 0) := by
    simpa using ((missRate_zero hδ0).comp hw.gap_top).const_mul (v₀*(y+1))
  have t2 : Tendsto (fun n => (dd w n*Fast.window w n)*(4*K^2/u)) atTop (𝓝 0) := by
    simpa using (window_zero hw).mul_const (4*K^2/u)
  have t3 : Tendsto (fun n => dd w n*Fast.window w n + dd w n*w n) atTop (𝓝 0) := by
    simpa using (window_zero hw).add (width_zero hw)
  have t4 : Tendsto (fun n => 2*v₀/dd w n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (dd_top hw)
  filter_upwards [hmiss, t1.eventually (gt_mem_nhds hε), t2.eventually (gt_mem_nhds hε),
    t3.eventually (gt_mem_nhds (show 0 < 1/(u+1) by positivity)),
    t4.eventually (gt_mem_nhds (half_pos hε)), (dd_top hw).eventually_ge_atTop (1/(B-A)),
    (dd_top hw).eventually_ge_atTop (1/(u*ρ)), hw.gap_top.eventually_ge_atTop 1,
    hw.scales.identity, eventually_gt_atTop 0, hgrid]
    with n b0 b1 b2 b3 b4 b5 b6 b7 b8 hn b9
  set d := dd w n with hd
  set L := Fast.gap w n
  set ω := Fast.window w n with hω
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) b5
  have hL : 0 < L := by linarith
  have hw0 := b8.1
  have hω0 : 0 < ω := by rw [hω]; change 0 < 1/(d*L^7); positivity
  have hnd : (n:ℝ) = L*d^3 := dd_cube hL
  have hD1 : 1 ≤ d*(B-A) := by rwa [div_le_iff₀ hAB'] at b5
  set m := ⌈u*(d*(B-A))⌉₊ with hm
  have m1 : u*(d*(B-A)) ≤ m := Nat.le_ceil _
  have m2 : (m:ℝ) < u*(d*(B-A)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm0 : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  set a := min ⌊y*(d*(B-A))⌋₊ (m-1) with ha
  have a0 : a < m := by omega
  have a1 : (a:ℝ) ≤ y*(d*(B-A)) :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have a2 : y*(d*(B-A)) - 1 ≤ a := by
    have h1 := Nat.lt_floor_add_one (y*(d*(B-A)))
    have h2 : y*(d*(B-A)) ≤ u*(d*(B-A)) := by gcongr
    rcases min_choice ⌊y*(d*(B-A))⌋₊ (m-1) with e | e
    · rw [ha, e]; linarith
    · rw [ha, e, Nat.cast_sub hm0]; push_cast; linarith
  set s := (B-A)/m with hs
  have hs0 : 0 < s := by positivity
  have hsd : s ≤ 1/(u*d) := by
    rw [hs, div_le_div_iff₀ hmR (by positivity)]; linarith
  have hvs : ω + w n ≤ s := by
    have h1 : ω + w n ≤ 1/(u+1)/d := by rw [le_div_iff₀ hd0]; linarith
    refine h1.trans ?_
    rw [hs, div_div, div_le_div_iff₀ (by positivity) hmR]
    calc 1*(m:ℝ) ≤ u*(d*(B-A)) + d*(B-A) := by linarith
      _ = (B-A)*((u+1)*d) := by ring
  have hsρ : s ≤ ρ := by
    refine hsd.trans ?_
    rw [div_le_iff₀ (by positivity)] at b6 ⊢; linarith
  -- the places
  set t := fun q : ℕ => A + (q:ℝ)*s with ht
  have htop : ∀ q, q ≤ a → 0 ≤ t q ∧ t q + ω ≤ B := fun q hq => by
    have h1 : ((q:ℝ)+1) ≤ m := by exact_mod_cast (by omega : q+1 ≤ m)
    have h2 : ((q:ℝ)+1)*s ≤ m*s := by gcongr
    have h3 : (m:ℝ)*s = B - A := by rw [hs]; field_simp
    have h4 : 0 ≤ (q:ℝ)*s := by positivity
    exact ⟨by simp only [ht]; linarith, by simp only [ht]; linarith⟩
  let Bad := fun q : ℕ => Miss (densLaw f) n (t q) (w n) ω ((1-6*δ)*L)
  let M := fun q => toMeasurable (sampleLaw f n) (Bad q)
  let Y := fun X => v₀/d*∑ q ∈ Finset.range a, (M (q+1)).indicator (1 : (Fin n → ℝ) → ℝ) X
  have hprob := h.dens.prob
  have hi : ∀ q, Integrable ((M q).indicator (1 : (Fin n → ℝ) → ℝ)) (sampleLaw f n) := fun q =>
    (integrable_const (1:ℝ)).indicator (measurableSet_toMeasurable _ _)
  refine ⟨Y, fun X => mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _), (integrable_finsetSum _ fun q _ => hi _).const_mul _, ?_, ?_⟩
  · simp only [Y]
    rw [integral_const_mul, integral_finsetSum _ fun q _ => hi _]
    have h1 : ∀ q ∈ Finset.range a, ∫ X, (M (q+1)).indicator (1 : (Fin n → ℝ) → ℝ) X ∂sampleLaw f n ≤
        missRate δ L := fun q hq => by
      rw [integral_indicator_one (measurableSet_toMeasurable _ _), measureReal_def, measure_toMeasurable]
      obtain ⟨p1, p2⟩ := htop (q+1) (by have := Finset.mem_range.mp hq; omega)
      exact b0 _ p1 (p2.trans hB)
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    rw [Finset.card_range, nsmul_eq_mul] at h2
    have hr : 0 ≤ missRate δ L := by unfold missRate; positivity
    calc v₀/d*_ ≤ v₀/d*(a*missRate δ L) := by gcongr
      _ ≤ v₀/d*((y+1)*d*missRate δ L) := by
        gcongr
        calc (a:ℝ) ≤ y*(d*(B-A)) := a1
          _ ≤ y*(d*1) := by gcongr; linarith
          _ ≤ (y+1)*d := by linarith
      _ = v₀*(y+1)*missRate δ L := by field_simp
      _ ≤ ε := b1.le
  intro X
  have hex : ∀ q, ∃ x, t q ≤ x ∧ x + w n ≤ t q + ω ∧
      (X ∉ M q → (1-6*δ)*L ≤ score (densLaw f) (Ico x (x+w n)) X^2) := fun q => by
    by_cases hX : X ∈ M q
    · refine ⟨t q, le_rfl, ?_, fun h' => absurd hX h'⟩
      have h1 := hw0
      have h2 : w n ≤ ω := (le_mul_of_one_le_left hw0.le
        (by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos _))).trans b9
      linarith
    · have h1 : X ∉ Bad q := fun h' => hX (subset_toMeasurable _ _ h')
      simp only [Bad, Miss, mem_ofPred_eq, not_forall, not_lt] at h1
      obtain ⟨x, x1, x2, x3⟩ := h1
      exact ⟨x, x1, x2, fun _ => x3⟩
  choose U u1 u2 u3 using hex
  obtain ⟨l, l1, l2, l3, l4⟩ := h.cell_chain X hw0 hω0.le hA hAB hB a0 hs hvs (U := U) fun q => ⟨u1 q, u2 q⟩
  refine ⟨l, l1, ?_, ?_, ?_⟩
  · rw [l2]; push_cast; linarith
  · -- the squared bias
    have h1 : ∑ q ∈ Finset.range m, ShortBins.bias f (A + (q:ℝ)*s, A + ((q+1:ℕ):ℝ)*s) ≤ m*(α*s^3) := by
      have := Finset.sum_le_card_nsmul (Finset.range m)
        (fun q => ShortBins.bias f (A + (q:ℝ)*s, A + ((q+1:ℕ):ℝ)*s)) (α*s^3) fun q hq => by
          have hq' : ((q:ℝ)+1) ≤ m := by exact_mod_cast Finset.mem_range.mp hq
          have h2 : ((q:ℝ)+1)*s ≤ m*s := by gcongr
          have h3 : (m:ℝ)*s = B - A := by rw [hs]; field_simp
          have h4 : 0 ≤ (q:ℝ)*s := by positivity
          have e : A + ((q+1:ℕ):ℝ)*s - (A + (q:ℝ)*s) = s := by push_cast; ring
          have e2 : A + ((q+1:ℕ):ℝ)*s ≤ B := by push_cast; linarith
          have h5 := (abs_le.mp (hbn (A + (q:ℝ)*s) (A + ((q+1:ℕ):ℝ)*s) (by linarith) (by linarith)
            (e2.trans hB) (by rw [e]; exact hsρ) (A + (q:ℝ)*s) ⟨le_rfl, by linarith⟩)).2
          rw [e] at h5
          have h6 := mul_le_mul_of_nonneg_right (hα (A + (q:ℝ)*s) ⟨by linarith, by linarith⟩) (pow_pos hs0 3).le
          change SharpRisk.bias f _ _ ≤ _
          linarith
      simpa using this
    have hα0 : 0 ≤ α := by have := hα A ⟨le_rfl, hAB.le⟩; nlinarith [sq_nonneg (g A)]
    have h2 : d^2*(m*(α*s^3)) ≤ (B-A)*(α/u^2) := by
      have e : d^2*(m*(α*s^3)) = (B-A)*α*(d*(B-A)/m)^2 := by rw [hs]; field_simp
      have h3 : d*(B-A)/m ≤ 1/u := by rw [div_le_div_iff₀ hmR hu]; linarith
      rw [e]
      calc _ ≤ (B-A)*α*(1/u)^2 := by gcongr
        _ = _ := by ring
    have h3 : d^2*(ω*(2*s)*(2*K^2)) ≤ ε := by
      calc d^2*(ω*(2*s)*(2*K^2)) ≤ d^2*(ω*(2*(1/(u*d)))*(2*K^2)) := by gcongr
        _ = (d*ω)*(4*K^2/u) := by field_simp; ring
        _ ≤ ε := b2.le
    calc _ ≤ d^2*(m*(α*s^3) + ω*(2*s)*(2*K^2)) := by gcongr; linarith
      _ ≤ _ := by rw [mul_add]; linarith
  · -- the squared error
    have h1 : ∀ q ∈ Finset.range a, v₀*(1-6*δ)/d - v₀/d*(M (q+1)).indicator (1 : (Fin n → ℝ) → ℝ) X ≤
        d^2*ShortBins.noise f X (U (q+1), U (q+1) + w n) := by
      intro q hq
      obtain ⟨p1, p2⟩ := htop (q+1) (by have := Finset.mem_range.mp hq; omega)
      have q0 : 0 ≤ U (q+1) := p1.trans (u1 _)
      have q1 : U (q+1) + w n ≤ 1 := (u2 _).trans (p2.trans hB)
      have hN : 0 ≤ ShortBins.noise f X (U (q+1), U (q+1) + w n) := ShortBins.noise_nonneg (by simp only; linarith)
      by_cases hX : X ∈ M (q+1)
      · rw [indicator_of_mem hX, Pi.one_apply, mul_one]
        have : v₀*(1-6*δ)/d ≤ v₀/d := by gcongr; nlinarith
        have : 0 ≤ d^2*ShortBins.noise f X (U (q+1), U (q+1) + w n) := by positivity
        linarith
      · rw [indicator_of_notMem hX, mul_zero, sub_zero]
        have h2 := h.score_noise (X := X) hn (e := (U (q+1), U (q+1) + w n)) q0 (by simp only; linarith) q1
        have h3 : v₀ ≤ avg f (U (q+1), U (q+1) + w n) := by
          obtain ⟨z, hz, e1⟩ := avg_exists h.dens.cont (show U (q+1) < U (q+1) + w n by linarith)
          rw [e1]
          have hAt : A ≤ t (q+1) := by
            have : 0 ≤ ((q+1:ℕ):ℝ)*s := by positivity
            simp only [ht]; linarith
          exact hv z ⟨by linarith [u1 (q+1), hz.1], by linarith [hz.2, u2 (q+1)]⟩
        have h4 := u3 _ hX
        have h5 : v₀*((1-6*δ)*L) ≤ n*ShortBins.noise f X (U (q+1), U (q+1) + w n) := by
          rw [← h2]
          have : 0 ≤ score (densLaw f) (Ico (U (q+1)) (U (q+1)+w n)) X^2 := sq_nonneg _
          calc v₀*((1-6*δ)*L) ≤ v₀*score (densLaw f) (Ico (U (q+1)) (U (q+1)+w n)) X^2 := by gcongr
            _ ≤ _ := by gcongr
        rw [hnd] at h5
        rw [div_le_iff₀ hd0]
        refine le_of_mul_le_mul_left ?_ hL
        linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left l4 (sq_nonneg d)
    have hδ1 : 0 ≤ 1 - 6*δ := by have := min_le_left (1/100) (ε/(12*(v₀*y+1))); rw [← hδ] at this; linarith
    have h4 : (B-A)*(v₀*y) - ε ≤ a*(v₀*(1-6*δ)/d) := by
      have h5 : (y*(d*(B-A)) - 1)*(v₀*(1-6*δ)/d) ≤ a*(v₀*(1-6*δ)/d) := by gcongr
      have h6 : (y*(d*(B-A)) - 1)*(v₀*(1-6*δ)/d) = (B-A)*(v₀*y) - (B-A)*(6*δ*(v₀*y)) - v₀*(1-6*δ)/d := by
        field_simp
      have h7 : v₀*(1-6*δ)/d ≤ 2*v₀/d := by
        refine div_le_div_of_nonneg_right ?_ hd0.le
        nlinarith [mul_nonneg hv0 hδ0.le]
      have h8 : (B-A)*(6*δ*(v₀*y)) ≤ 1*(ε/2) := by gcongr; linarith
      linarith
    change _ - ε - v₀/d*_ ≤ _
    linarith

end OracleCount.ScanCount
