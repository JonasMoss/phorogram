import ScanCount.Many
import Mathlib.Tactic

/-! # The scores of all fits with many bins against their means -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain minus)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n k : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w σ d : ℝ}

/-- The centred score of a fit in units of 1/d². -/
def su (f : ℝ → ℝ) (d : ℝ) (e : (Fin n → ℝ) → Fin (k+1) → ℝ) (X : Fin n → ℝ) : ℝ :=
  d^2*(ShortBins.square f (0, 1) - zc f e X)

/-- A near-best fit as a list of bins. -/
theorem near_list (hf : Continuous f) (hn : 0 < n) (hw : 0 < w) {e : (Fin n → ℝ) → Fin (k+1) → ℝ}
    (he : NearBest w σ X (e X)) (d : ℝ) : ∃ l, Best X w σ l ∧ l.length = k ∧ su f d e X = rr f X d l ∧
      ∀ φ : ℝ × ℝ → ℝ, ∑ j : Fin k, φ (e X j.castSucc, e X j.succ) = ShortBins.total φ l := by
  obtain ⟨l, h1, h2, h3⟩ := ShortBins.of_cuts he.wide
  have h4 := ShortBins.gain_cuts (he.wide.cuts hw) X
  rw [h3] at h4
  refine ⟨l, ⟨h1, fun l' m1 m2 => ?_⟩, h2, ?_, h3⟩
  · obtain ⟨e', e1, e2⟩ := ShortBins.to_cuts m1 (m2.trans h2)
    have h5 := he.best e' e1
    have h6 := ShortBins.gain_cuts (e1.cuts hw) X
    rw [e2] at h6
    linarith
  · rw [rr_gain hf hn hw h1]
    unfold su zc minus
    rw [h4]; ring

theorem Reg.su_int (h : Reg f g c F K) (hn : 0 < n) (hw : 0 < w) (hnw : 1/w ≤ n)
    {e : (Fin n → ℝ) → Fin (k+1) → ℝ} (hem : Measurable e) (he : ∀ X, NearBest w σ X (e X)) :
    Integrable (zc f e) (sampleLaw f n) ∧ Integrable (su f d e) (sampleLaw f n) := by
  have := h.dens.prob
  have h1 : Integrable (zc f e) (sampleLaw f n) := Integrable.of_bound (h.zc_meas hw hem he).aestronglyMeasurable
    _ (ae_of_all _ fun X => h.zc_bound hn hw hnw he X)
  exact ⟨h1, ((integrable_const _).sub h1).const_mul _⟩

/-- The sum over all numbers of bins of the fourth moments. -/
theorem rate_sum {S : Finset ℕ} {A B Λ v ℓ : ℝ} (hd : 0 < d) (hL : 0 < Λ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hℓ : 1 ≤ ℓ) (hn0 : 0 < n) (hnd : (n:ℝ) = Λ*d^3) (hℓn : ℓ = Real.log n) (hv : 0 < v) (hvn : 1/v ≤ n)
    (hS : ∀ k ∈ S, 0 < k ∧ k ≤ ⌊1/v⌋₊) :
    ∑ k ∈ S, A*d^8/((k:ℝ)/d/Λ)^3*(B*(k*ℓ/n^2)^2) ≤ 2*A*B*ℓ^3/(d*Λ) := by
  have h1 : ∀ k ∈ S, A*d^8/((k:ℝ)/d/Λ)^3*(B*(k*ℓ/n^2)^2) = A*B*ℓ^2/(d*Λ)*(1/k) := fun k hk => by
    have h3 : (0:ℝ) < k := by exact_mod_cast (hS k hk).1
    rw [hnd]; field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have h2 := harmonic_sum S hS
  have h3 : Real.log (⌊1/v⌋₊:ℝ) ≤ ℓ := by
    have h5 : (⌊1/v⌋₊:ℝ) ≤ n := (Nat.floor_le (by positivity)).trans hvn
    rcases Nat.eq_zero_or_pos ⌊1/v⌋₊ with h4 | h4
    · rw [h4, Nat.cast_zero, Real.log_zero]; linarith
    · rw [hℓn]; exact Real.log_le_log (by exact_mod_cast h4) h5
  calc _ ≤ A*B*ℓ^2/(d*Λ)*(2*ℓ) := by gcongr; linarith
    _ = _ := by ring

/-- **The scores of all fits with many bins.** The bound W is small even after the factor L. -/
theorem Reg.score_high (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) {G : ℝ} (hG : 1 ≤ G) : ∃ M ≥ 1,
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧ Integrable W (sampleLaw f n) ∧
      ∫ X, W X ∂sampleLaw f n ≤ ε/Extreme.Fast.gap w n ∧
      ∀ (k : ℕ) (σ : ℝ) (e : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable e → (∀ X, NearBest (w n) σ X (e X)) →
        dd w n^2*σ ≤ 1 → M ≤ k/dd w n → k*w n ≤ 1 →
          G - 1 + k/dd w n/Extreme.Fast.gap w n/4 ≤ -∫ X, su f (dd w n) e X ∂sampleLaw f n ∧
          ∀ X, -su f (dd w n) e X ≤ 9/8*(-∫ X, su f (dd w n) e X ∂sampleLaw f n) + 3 + W X := by
  have hF := h.F_pos
  have hprob := h.dens.prob
  obtain ⟨M, hM, hmany⟩ := h.many hw (by linarith : 0 ≤ G)
  obtain ⟨B, hB, hfour⟩ := h.center_fourth hw
  refine ⟨M, hM, fun ε hε => ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmany 1 one_pos, hfour, (dd_top hw).eventually_ge_atTop 1, hw.gap_top.eventually_ge_atTop 1,
    hw.positive, wide_enough hw 1, hlog.eventually_ge_atTop 1, eventually_ge_atTop 2,
    log_dd hw 3 (show 0 < 2*32768*B/ε by positivity)]
    with n ⟨V, V0, Vi, Vm, hV⟩ hB2 hd1 hL1 hw0 b1 b6 hn2 hrate
  have hn1 : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  set d := dd w n
  set Λ := Extreme.Fast.gap w n
  have hd : 0 < d := by linarith
  have hL : 0 < Λ := by linarith
  have hnd : (n:ℝ) = Λ*d^3 := dd_cube hL
  have hwn : 1/w n ≤ n := by rw [div_le_iff₀ hw0]; linarith
  -- the mean of a near-best fit
  have hmean : ∀ (k : ℕ) (σ : ℝ) (e : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable e →
      (∀ X, NearBest (w n) σ X (e X)) → d^2*σ ≤ 1 → M ≤ k/d →
        G - 1 + k/d/Λ/4 ≤ -∫ X, su f d e X ∂sampleLaw f n := fun k σ e hem he hσ hk => by
    obtain ⟨i1, i2⟩ := h.su_int (d := d) hn1 hw0 hwn hem he
    have h1 := integral_mono_ae ((integrable_const (G + k/d/Λ/4)).sub Vi) i2.neg (by
      filter_upwards [hV] with X hV
      obtain ⟨l, l1, l2, l3, _⟩ := near_list h.dens.cont hn1 hw0 (he X) d
      have h2 := hV σ l hσ l1 (by rw [l2]; exact hk)
      rw [l2] at h2
      simp only [Pi.sub_apply, Pi.neg_apply, l3]
      exact h2)
    simp only [Pi.sub_apply, Pi.neg_apply] at h1
    rw [integral_sub (integrable_const _) Vi, integral_neg] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith
  have hdn : d^2*(1/(n:ℝ)^2) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    gcongr
    rw [hnd]
    calc d = 1*d^1 := by ring
      _ ≤ Λ*d^3 := mul_le_mul hL1 (pow_le_pow_right₀ hd1 (by norm_num)) (by positivity) hL.le
  let S : Finset ℕ := (Finset.range (⌊1/w n⌋₊+1)).filter fun k : ℕ => d ≤ (k:ℝ)
  have hS : ∀ k ∈ S, d ≤ k ∧ (k:ℝ)*w n ≤ 1 ∧ 0 < k ∧ k ≤ ⌊1/w n⌋₊ := fun k hk => by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    have h1 : k ≤ ⌊1/w n⌋₊ := by omega
    refine ⟨hk.2, ?_, ?_, h1⟩
    · rw [← le_div_iff₀ hw0]; exact (Nat.le_floor_iff (by positivity)).mp h1
    · exact_mod_cast hd.trans_le hk.2
  have hex : ∀ k : ℕ, 0 < k → (k:ℝ)*w n ≤ 1 → ∃ a : (Fin n → ℝ) → Fin (k+1) → ℝ, Measurable a ∧
      ∀ X, NearBest (w n) (1/(n:ℝ)^2) X (a X) := fun k h1 h2 => exists_nearBest n hw0 h1 h2 (by positivity)
  choose! a a1 a2 using hex
  let D (k : ℕ) (X : Fin n → ℝ) := max (zc f (a k) X - ∫ X', zc f (a k) X' ∂sampleLaw f n) 0
  have hD0 : ∀ k X, 0 ≤ D k X := fun k X => le_max_right _ _
  have hDi : ∀ k ∈ S, Integrable (fun X => D k X^4) (sampleLaw f n) := fun k hk => by
    obtain ⟨s1, s2, s3, s4⟩ := hS k hk
    have hb := h.zc_bound hn1 hw0 hwn (a2 k s3 s2)
    have hm := h.zc_meas hw0 (a1 k s3 s2) (a2 k s3 s2)
    have hm1 := norm_integral_le_of_norm_le_const (μ := sampleLaw f n) (f := zc f (a k))
      (C := n*(1+2*F+2*F^2)) (ae_of_all _ hb)
    simp only [probReal_univ, mul_one, Real.norm_eq_abs] at hm1
    refine Integrable.of_bound (((hm.sub_const _).max measurable_const).pow_const 4).aestronglyMeasurable
      ((2*(n*(1+2*F+2*F^2)))^4) (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hD0 k X) 4)]
    refine pow_le_pow_left₀ (hD0 k X) (max_le ?_ (by positivity)) 4
    linarith [(abs_le.mp hm1).1, (abs_le.mp (hb X)).2]
  refine ⟨fun X => ∑ k ∈ S, 32768*d^8/((k:ℝ)/d/Λ)^3*D k X^4, fun X => Finset.sum_nonneg fun k hk => ?_,
    integrable_finsetSum _ fun k hk => (hDi k hk).const_mul _, ?_, ?_⟩
  · have := hD0 k X; positivity
  · rw [integral_finsetSum _ fun k hk => (hDi k hk).const_mul _]
    have h1 : ∀ k ∈ S, ∫ X, 32768*d^8/((k:ℝ)/d/Λ)^3*D k X^4 ∂sampleLaw f n ≤
        32768*d^8/((k:ℝ)/d/Λ)^3*(B*(k*Real.log n/n^2)^2) := fun k hk => by
      obtain ⟨s1, s2, s3, s4⟩ := hS k hk
      rw [integral_const_mul]
      gcongr
      exact hB2 k (a k) (a1 k s3 s2) (a2 k s3 s2) s1 s2
    refine (Finset.sum_le_sum h1).trans ((rate_sum hd hL (by norm_num) hB.le b6 hn1 hnd rfl hw0 hwn
      fun k hk => ⟨(hS k hk).2.2.1, (hS k hk).2.2.2⟩).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hrate
    rw [div_le_div_iff₀ (by positivity) hL]
    have := mul_le_mul_of_nonneg_right hrate hL.le
    linarith
  · intro k σ e hem he hσ hk hkw
    refine ⟨hmean k σ e hem he hσ hk, fun X => ?_⟩
    have hkd : d ≤ k := by
      have := (le_div_iff₀ hd).mp hk
      nlinarith
    have hk0 : (0:ℝ) < k := hd.trans_le hkd
    have hk1 : 0 < k := by exact_mod_cast hk0
    have hkS : k ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hkd⟩
      rw [le_div_iff₀ hw0]; exact hkw
    have h1 := hmean k _ (a k) (a1 k hk1 hkw) (a2 k hk1 hkw) hdn hk
    obtain ⟨i1, i2⟩ := h.su_int (d := d) hn1 hw0 hwn (a1 k hk1 hkw) (a2 k hk1 hkw)
    obtain ⟨j1, j2⟩ := h.su_int (d := d) hn1 hw0 hwn hem he
    -- the two fits
    have c1 : ∀ X, su f d (a k) X ≤ su f d e X + 1 := fun X => by
      have h2 := (a2 k hk1 hkw X).best _ (he X).wide
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
      unfold su zc minus; linarith
    have c2 : ∫ X, su f d e X ∂sampleLaw f n ≤ (∫ X, su f d (a k) X ∂sampleLaw f n) + 1 := by
      have h4 := integral_mono j2 (i2.add (integrable_const 1)) fun X => by
        have h2 := (he X).best _ (a2 k hk1 hkw X).wide
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
        simp only [Pi.add_apply]
        unfold su zc minus; linarith
      simp only [Pi.add_apply] at h4
      rw [integral_add i2 (integrable_const _)] at h4
      simpa using h4
    set q := -∫ X, su f d (a k) X ∂sampleLaw f n with hq
    set t := (k:ℝ)/d/Λ with ht
    have ht0 : 0 < t := by positivity
    have hqt : t/4 ≤ q := by linarith
    have eq : q = d^2*((∫ X, zc f (a k) X ∂sampleLaw f n) - ShortBins.square f (0, 1)) := by
      have h2 := integral_sub (integrable_const (μ := sampleLaw f n) (ShortBins.square f (0, 1))) i1
      simp only [integral_const, probReal_univ, one_smul] at h2
      rw [hq]
      unfold su
      rw [integral_const_mul, h2]; ring
    have c3 : -su f d (a k) X ≤ q + d^2*D k X := by
      have h2 : zc f (a k) X - ∫ X', zc f (a k) X' ∂sampleLaw f n ≤ D k X := le_max_left _ _
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg d)
      rw [eq]; unfold su; linarith
    have hdev : d^2*D k X ≤ 1/8*q + 32768*d^8/t^3*D k X^4 := by
      set y := d^2*D k X with hy
      have hy0 : 0 ≤ y := mul_nonneg (sq_nonneg d) (hD0 k X)
      have e5 : 32768*d^8/t^3*D k X^4 = 32768*y^4/t^3 := by rw [hy]; ring
      rw [e5]
      have : 0 ≤ 32768*y^4/t^3 := by positivity
      rcases le_total y (1/8*q) with h' | h'
      · linarith
      · have h6 : y ≤ 32768*y^4/t^3 := by
          rw [le_div_iff₀ (by positivity)]
          have := pow_le_pow_left₀ (by positivity) (show t/32 ≤ y by linarith) 3
          calc y*t^3 = 32768*y*(t/32)^3 := by ring
            _ ≤ 32768*y*y^3 := by gcongr
            _ = _ := by ring
        have : 0 ≤ q := by linarith
        linarith
    have hsum : 32768*d^8/t^3*D k X^4 ≤ ∑ k ∈ S, 32768*d^8/((k:ℝ)/d/Λ)^3*D k X^4 :=
      Finset.single_le_sum (f := fun k : ℕ => 32768*d^8/((k:ℝ)/d/Λ)^3*D k X^4) (fun j hj => by
        have := hD0 j X
        positivity) hkS
    have := c1 X
    simp only
    linarith

end OracleCount.ScanCount
