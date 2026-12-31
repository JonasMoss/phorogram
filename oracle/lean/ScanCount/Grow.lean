import ScanCount.EvenLow
import ScanCount.Moderate
import ShortBins.Mid
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # With many bins the score is low

The least centred score of k bins is at most -G - k/(4 L d) up to a small term, for all k above a
constant number of units. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w σ d : ℝ}

/-- Powers of log n are small next to d. -/
theorem log_dd {w : ℕ → ℝ} (hw : Dense w) (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A*Real.log n^m ≤ dd w n := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 3*m+1)).comp_tendsto tendsto_natCast_atTop_atTop (k := fun n : ℕ => (n:ℝ))
  have h2 := h1.bound (show 0 < 1/(2*A^3) by positivity)
  filter_upwards [h2, (dd_top hw).eventually_gt_atTop 0, hw.gap_top.eventually_gt_atTop 0, hw.gap_le,
    eventually_ge_atTop 2] with n h2 hd hL hL2 hn
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  simp only [Function.comp, id, Real.norm_eq_abs, abs_pow, abs_of_pos hl, Nat.abs_cast] at h2
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hd.le ?_
  refine le_of_mul_le_mul_left ?_ hL
  rw [← dd_cube hL]
  calc _ ≤ 2*Real.log n*(A*Real.log n^m)^3 := by gcongr
    _ = 2*A^3*(Real.log n^(3*m+1)) := by ring
    _ ≤ 2*A^3*(1/(2*A^3)*n) := by gcongr
    _ = n := by field_simp

theorem gap_width {w : ℕ → ℝ} (hw : Dense w) : Tendsto (fun n => Extreme.Fast.gap w n*(dd w n*w n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x*Real.exp (-(1/2)*x)) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)
    simpa using this
  refine squeeze_zero' ?_ ?_ (h1.comp hw.gap_top)
  · filter_upwards [hw.gap_top.eventually_gt_atTop 0, (dd_top hw).eventually_gt_atTop 0, hw.positive] with n a b c
    positivity
  · filter_upwards [hw.gap_top.eventually_ge_atTop 1, (dd_top hw).eventually_gt_atTop 0, hw.positive,
      hw.scales.identity] with n a b c ⟨_, _, e⟩
    simp only [Function.comp]
    have hL : 0 < Extreme.Fast.gap w n := by linarith
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    have h2 : 1 ≤ (Extreme.Fast.gap w n)^(1/3:ℝ) := Real.one_le_rpow a (by norm_num)
    have h3 : Real.exp (-(1/2)*Extreme.Fast.gap w n) = (Real.exp (Extreme.Fast.gap w n/2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h3, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    change dd w n*_*_*_ = 1 at e
    calc dd w n*w n*Real.exp (Extreme.Fast.gap w n/2) =
        dd w n*Real.exp (Extreme.Fast.gap w n/2)*w n*1 := by ring
      _ ≤ dd w n*Real.exp (Extreme.Fast.gap w n/2)*w n*(Extreme.Fast.gap w n)^(1/3:ℝ) := by gcongr
      _ = 1 := e

theorem harmonic_sum {N : ℕ} (S : Finset ℕ) (hS : ∀ k ∈ S, 0 < k ∧ k ≤ N) :
    ∑ k ∈ S, 1/(k:ℝ) ≤ 1 + Real.log N := by
  have h1 : ∑ k ∈ S, 1/(k:ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, 1/(k:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_Icc.mpr ⟨(hS k hk).1, (hS k hk).2⟩)
      fun _ _ _ => by positivity
  refine h1.trans ?_
  have := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [one_div] using this

/-- A near-best partition as a vector of cuts. -/
theorem Best.near (h : Best X w σ l) (hw : 0 < w) : ∃ e : Fin (l.length+1) → ℝ, NearBest w σ X e ∧
    -FrequencyRule.score X (cutBins e) = ShortBins.total (ShortBins.gain X) l := by
  obtain ⟨e, h1, h2⟩ := ShortBins.to_cuts h.chain rfl
  have h3 := ShortBins.gain_cuts (h1.cuts hw) X
  rw [h2] at h3
  refine ⟨e, ⟨h1, fun e' h4 => ?_⟩, h3⟩
  obtain ⟨l', m1, m2, m3⟩ := ShortBins.of_cuts h4
  have h5 := ShortBins.gain_cuts (h4.cuts hw) X
  rw [m3] at h5
  linarith [h.best l' m1 m2]

/-- More bins lower the score. -/
theorem Best.grow (h : Best X w σ l) (hf : Continuous f) (hn : 0 < n) (hw : 0 < w) {l₀ : List (ℝ × ℝ)}
    (h0 : Chain w 0 1 l₀) (h1 : l₀.length ≤ l.length) (h2 : 2*(l.length*w) ≤ 1) (d : ℝ) :
    rr f X d l ≤ rr f X d l₀ + d^2*σ := by
  obtain ⟨e, e1, e2⟩ := h.near hw
  have := ShortBins.grow hw e1 h1 h2 h0 rfl
  rw [e2] at this
  rw [rr_gain hf hn hw h.chain, rr_gain hf hn hw h0]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg d)]

/-- **Equal bins against the noise.** -/
theorem Reg.even_top (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) : ∃ C > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧ Integrable W (sampleLaw f n) ∧ ∫ X, W X ∂sampleLaw f n ≤ ε ∧
      ∀ X σ l, dd w n^2*σ ≤ 1 → Best X (w n) σ l → dd w n ≤ l.length →
        3/4*(l.length/dd w n/Extreme.Fast.gap w n) - C - W X ≤ -rr f X (dd w n) l := by
  have hF := h.F_pos
  have hK := h.K_pos
  obtain ⟨B, hB, hall⟩ := h.even_low hw
  refine ⟨F + K^2 + 2*(F*K^2+1) + 1, by positivity, fun ε hε => ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hall, (dd_top hw).eventually_ge_atTop 1, hw.gap_top.eventually_ge_atTop 1, hw.positive,
    wide_enough hw 1, hlog.eventually_ge_atTop 1, eventually_ge_atTop 2, log_dd hw 3 (show 0 < 128*B/ε by positivity)]
    with n hn hd1 hL1 hw0 b1 b6 hn2 hrate
  have hprob := h.dens.prob
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set d := dd w n
  set Λ := Extreme.Fast.gap w n with hΛ
  have hd : 0 < d := by linarith
  have hL : 0 < Λ := by linarith
  have hnd : (n:ℝ) = Λ*d^3 := dd_cube hL
  choose! m m1 m2 m3 m4 m5 m6 m7 using hn
  let D (k : ℕ) (X : Fin n → ℝ) := max ((∫ X', net f X' (m k) ∂sampleLaw f n) - net f X (m k)) 0
  let S : Finset ℕ := (Finset.range (⌊1/w n⌋₊+1)).filter fun k : ℕ => d ≤ (k:ℝ)
  have hS : ∀ k ∈ S, d ≤ k ∧ (k:ℝ)*w n ≤ 1 ∧ 0 < k ∧ k ≤ ⌊1/w n⌋₊ := fun k hk => by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    have h1 : k ≤ ⌊1/w n⌋₊ := by omega
    refine ⟨hk.2, ?_, ?_, h1⟩
    · rw [← le_div_iff₀ hw0]; exact (Nat.le_floor_iff (by positivity)).mp h1
    · exact_mod_cast hd.trans_le hk.2
  have hterm : ∀ k ∈ S, 0 < (k:ℝ)/d/Λ := fun k hk => by
    have : (0:ℝ) < k := by exact_mod_cast (hS k hk).2.2.1
    positivity
  refine ⟨fun X => ∑ k ∈ S, 64*d^8/((k:ℝ)/d/Λ)^3*D k X^4, fun X => Finset.sum_nonneg fun k hk => ?_,
    integrable_finsetSum _ fun k hk => (m6 k (hS k hk).1 (hS k hk).2.1).const_mul _, ?_, ?_⟩
  · have := hterm k hk
    have : 0 ≤ D k X := le_max_right _ _
    positivity
  · rw [integral_finsetSum _ fun k hk => (m6 k (hS k hk).1 (hS k hk).2.1).const_mul _]
    have h1 : ∀ k ∈ S, ∫ X, 64*d^8/((k:ℝ)/d/Λ)^3*D k X^4 ∂sampleLaw f n ≤
        64*B*Real.log n^2/(d*Λ)*(1/k) := fun k hk => by
      have h2 := hterm k hk
      have h3 : (0:ℝ) < k := by exact_mod_cast (hS k hk).2.2.1
      rw [integral_const_mul]
      calc _ ≤ 64*d^8/((k:ℝ)/d/Λ)^3*(B*(k*Real.log n/n^2)^2) := by
            gcongr; exact m7 k (hS k hk).1 (hS k hk).2.1
        _ = _ := by rw [hnd]; field_simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 := harmonic_sum S fun k hk => ⟨(hS k hk).2.2.1, (hS k hk).2.2.2⟩
    have h3 : Real.log (⌊1/w n⌋₊:ℝ) ≤ Real.log n := by
      have h5 : (⌊1/w n⌋₊:ℝ) ≤ n := by
        refine (Nat.floor_le (by positivity)).trans ?_
        rw [div_le_iff₀ hw0]; linarith
      rcases Nat.eq_zero_or_pos ⌊1/w n⌋₊ with h4 | h4
      · rw [h4, Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast h4) h5
    calc _ ≤ 64*B*Real.log n^2/(d*Λ)*(2*Real.log n) := by gcongr; linarith
      _ = 128*B*Real.log n^3/d*(1/Λ) := by field_simp; ring
      _ ≤ 128*B*Real.log n^3/d*1 := by
          gcongr; rw [div_le_one hL]; exact hL1
      _ ≤ ε := by
          rw [mul_one, div_le_iff₀ hd]
          rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hrate
          linarith
  · intro X σ l hσ hl hk
    set k := l.length with hkdef
    have hk0 : (0:ℝ) < k := hd.trans_le hk
    have hkw : (k:ℝ)*w n ≤ 1 := by
      have h1 : ShortBins.total (fun _ => w n) l ≤ ShortBins.total (fun e => e.2-e.1) l :=
        total_mono fun e he => (Chain.mem hl.chain hw0 e he).2.1
      rw [const_total, Chain.length hl.chain, sub_zero] at h1
      linarith
    have hkS : k ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hk⟩
      rw [le_div_iff₀ hw0]; exact hkw
    have hk1 : 0 < k := (hS k hkS).2.2.1
    have hn1 : 0 < n := by omega
    have g1 := hl.rr_le (f := f) (d := d) h.dens.cont hn1 hw0 (m1 k hk hkw) (m2 k hk hkw)
    rw [rr_gain h.dens.cont hn1 hw0 (m1 k hk hkw)] at g1
    obtain ⟨e1, e2⟩ := h.even_noise hn1 hk1 hw0 (m1 k hk hkw) (m3 k hk hkw) (m2 k hk hkw)
    obtain ⟨e3, e4⟩ := h.cen_second hn1 hw0 (m1 k hk hkw)
    have b0 := m4 k hk hkw
    set bias := ShortBins.total (ShortBins.bias f) (m k)
    set q := (k:ℝ)/d/Λ with hq
    have hq0 : 0 < q := hterm k hkS
    -- the mean
    have M1 : ((k:ℝ)-F)/n - bias - 2*∫ X, |ShortBins.total (cen f X) (m k)| ∂sampleLaw f n ≤
        (∫ X', net f X' (m k) ∂sampleLaw f n) - ShortBins.square f (0, 1) := by
      have h1 := integral_mono ((e1.sub (integrable_const bias)).sub (e3.const_mul 2))
        ((m5 k hk hkw).sub (integrable_const (ShortBins.square f (0, 1)))) fun X => by
          have h2 := l1_gain h hn1 hw0 (m1 k hk hkw) (X := X)
          have h3 := le_abs_self (ShortBins.total (cen f X) (m k))
          simp only [Pi.sub_apply, net]
          linarith
      have a1 := integral_sub (f := fun X => ShortBins.total (ShortBins.noise f X) (m k) - bias)
        (g := fun X => 2*|ShortBins.total (cen f X) (m k)|) (e1.sub (integrable_const bias)) (e3.const_mul 2)
      have a2 := integral_sub (f := fun X => ShortBins.total (ShortBins.noise f X) (m k)) (g := fun _ => bias)
        e1 (integrable_const bias)
      have a3 := integral_sub (f := fun X => net f X (m k)) (g := fun _ => ShortBins.square f (0, 1))
        (m5 k hk hkw) (integrable_const _)
      rw [a2, integral_const_mul] at a1
      simp only [integral_const, probReal_univ, one_smul] at a1 a3
      simp only [Pi.sub_apply] at h1
      rw [a1, a3] at h1
      linarith
    set J := ∫ X, |ShortBins.total (cen f X) (m k)| ∂sampleLaw f n
    have J0 : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
    have hb2 : d^2*bias ≤ K^2 := by
      calc d^2*bias ≤ d^2*(K^2/k^2) := by gcongr
        _ = K^2*(d/k)^2 := by field_simp
        _ ≤ K^2*1 := by
            gcongr
            exact pow_le_one₀ (by positivity) (by rw [div_le_one hk0]; exact hk)
        _ = K^2 := mul_one _
    have hJ : d^2*J ≤ F*K^2+1 := by
      have h1 : (d^2*J)^2 ≤ F*K^2 := by
        have hb0 : 0 ≤ F/n := by positivity
        calc (d^2*J)^2 = d^4*J^2 := by ring
          _ ≤ d^4*(F/n*bias) := by gcongr
          _ = F*(d^2*bias)*(d^2/n) := by ring
          _ ≤ F*K^2*1 := by
              gcongr
              rw [div_le_one hn0, hnd]
              calc d^2 = 1*d^2*1 := by ring
                _ ≤ Λ*d^2*d := by gcongr
                _ = _ := by ring
          _ = _ := mul_one _
      nlinarith [sq_nonneg (d^2*J - 1), mul_nonneg (sq_nonneg d) J0]
    have hkn : d^2*(((k:ℝ)-F)/n) ≥ q - F := by
      have h1 : d^2*(((k:ℝ)-F)/n) = q - F*(1/(d*Λ)) := by rw [hq, hnd]; field_simp
      have h2 : 1/(d*Λ) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_mul_of_one_le_of_one_le hd1 hL1
      rw [h1]; nlinarith
    -- the deviation
    have hD0 : 0 ≤ D k X := le_max_right _ _
    have hD1 : (∫ X', net f X' (m k) ∂sampleLaw f n) - net f X (m k) ≤ D k X := le_max_left _ _
    have hdev : d^2*D k X ≤ 1/4*q + 64*d^8/q^3*D k X^4 := by
      set y := d^2*D k X with hy
      have hy0 : 0 ≤ y := by positivity
      have e5 : 64*d^8/q^3*D k X^4 = 64*y^4/q^3 := by rw [hy]; ring
      rw [e5]
      have : 0 ≤ 64*y^4/q^3 := by positivity
      rcases le_total y (1/4*q) with h' | h'
      · linarith
      · have h6 : y ≤ 64*y^4/q^3 := by
          rw [le_div_iff₀ (by positivity)]
          have := pow_le_pow_left₀ (by positivity) h' 3
          calc y*q^3 = 64*y*(1/4*q)^3 := by ring
            _ ≤ 64*y*y^3 := by gcongr
            _ = _ := by ring
        linarith
    have hsum : 64*d^8/q^3*D k X^4 ≤ ∑ k ∈ S, 64*d^8/((k:ℝ)/d/Λ)^3*D k X^4 :=
      Finset.single_le_sum (f := fun k : ℕ => 64*d^8/((k:ℝ)/d/Λ)^3*D k X^4) (fun j hj => by
        have := hterm j hj
        have : 0 ≤ D j X := le_max_right _ _
        positivity) hkS
    have h8 : d^2*(ShortBins.square f (0, 1) - net f X (m k)) ≤ d^2*(D k X - ((k-F)/n - bias - 2*J)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg d); linarith
    have h9 : ShortBins.square f (0, 1) - ShortBins.total (ShortBins.gain X) (m k) + 2*com f X =
        ShortBins.square f (0, 1) - net f X (m k) := by unfold net; ring
    rw [h9] at g1
    have h10 : d^2*(D k X - ((k-F)/n - bias - 2*J)) = d^2*D k X - d^2*(((k:ℝ)-F)/n) + d^2*bias + 2*(d^2*J) := by ring
    simp only
    linarith

end OracleCount.ScanCount
