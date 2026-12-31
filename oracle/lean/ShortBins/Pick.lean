import ShortBins.Fit
import Mathlib.Tactic

/-! # The test that the chosen number of bins passes -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {κ : ℝ} {w : ℕ → ℝ}

/-- What the facts for partitions say on a fit: x is its number of bins in natural units. -/
def Known (f : ℝ → ℝ) (r γ x R L Y : ℝ) : Prop :=
  ∃ y N B C, Fact x y R N B C (γ*(x+1) + Y) ∧ L = B + N ∧ |C| ≤ Y ∧ 0 ≤ B ∧ B ≤ sq2 f/r

theorem fits_known (h : Good f) (hr : InRange κ w) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ γ ∧
      (∀ᵐ X ∂sampleLaw f n, ∀ l, Chain (w n) 0 1 l → |2*total (cross (ext f) X) l/rr f w n| ≤ Y X) ∧
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c →
        ∀ᵐ X ∂sampleLaw f n, ∀ k : Numbers (w n), Known f (rr f w n) γ ((k:ℕ)/bb f w n) (rel f (rr f w n) c k X)
          (los f (rr f w n) c k X) (Y X) := by
  filter_upwards [facts h.h1 h.uneven hr hγ, hr.w_pos, h.scale hr] with n ⟨Y, Y0, Yi, Ym, Yf⟩ hw ⟨hB, hR⟩
  refine ⟨Y, Y0, Yi, Ym, Yf.mono fun X hX l hl => (hX l hl).1, fun τ c hc => ?_⟩
  filter_upwards [Yf] with X hX k
  obtain ⟨l, h1, h2, h3, h4⟩ := fit_chain h.h1 hw (hc.near k X).wide X
  obtain ⟨g1, y, g2⟩ := hX l h1
  rw [h3, h2] at g2
  refine ⟨y, _, _, _, g2, ?_, g1, ?_, ?_⟩
  · rw [los, listLoss, h4, ← add_div]; rfl
  · exact div_nonneg (h1.total_nonneg hw.le fun e he => bias_nonneg he) hR.le
  · change _/rr f w n ≤ _
    gcongr; exact bias_total_le h.h1.dens.cont h1 hw

theorem Known.gap_ge {r γ x R L Y : ℝ} (h : Known f r γ x R L Y) : -Y ≤ L - R ∧ -(2*R) - Y ≤ L - R := by
  obtain ⟨y, N, B, C, h1, h2, h3, h4, h5⟩ := h
  have := abs_le.mp h3
  have := h1.noise_nonneg
  have := h1.score
  constructor <;> linarith

theorem Known.loss_le {r γ x R L Y : ℝ} (h : Known f r γ x R L Y) : L ≤ 2*(sq2 f/r) - R + Y ∧ -R - Y ≤ L := by
  obtain ⟨y, N, B, C, h1, h2, h3, h4, h5⟩ := h
  have := abs_le.mp h3
  have := h1.score
  constructor <;> linarith

/-- Close to the best number, the gap between loss and score is small. -/
theorem Known.gap_le {r γ x R L Y θ t : ℝ} (h : Known f r γ x R L Y) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4)
    (hx : x ≤ 2) (hγ : 0 ≤ γ) (hR : R ≤ 3 - 2*x + t) :
    L - R ≤ 4*(x-1) + 4*θ + 1/θ*(t+9*γ+3*Y) + 6*γ + 3*Y := by
  obtain ⟨y, N, B, C, h1, h2, h3, h4, h5⟩ := h
  have a1 := (abs_le.mp h3).2
  have a2 := h1.score
  have a3 := h1.noise_le
  have a4 := dist_le h1.y_pos hθ hθ1
  have a5 := h1.excess
  have a6 : γ*(x+1) ≤ 3*γ := by nlinarith
  have a7 : hh y/(4*θ) ≤ (t+9*γ+3*Y)/(4*θ) := by gcongr; linarith
  have e : 1/θ*(t+9*γ+3*Y) = 4*((t+9*γ+3*Y)/(4*θ)) := by field_simp
  rw [e]; linarith

/-- For x between one and two, the gap is at least 4(x-1) up to small terms. -/
theorem Known.gap_near {r γ x R L Y θ t : ℝ} (h : Known f r γ x R L Y) (hθ : 0 < θ) (hθ1 : θ ≤ 1/4)
    (hx : x ≤ 2) (hγ : 0 ≤ γ) (hR : R ≤ 3 - 2*x + t) :
    4*(x-1) - 4*θ - (2+1/θ)*(t+9*γ+3*Y) - Y ≤ L - R := by
  obtain ⟨y, N, B, C, h1, h2, h3, h4, h5⟩ := h
  have a1 := (abs_le.mp h3).1
  have a2 := h1.score
  have a3 := h1.noise_low hθ hθ1
  have a6 : γ*(x+1) ≤ 3*γ := by nlinarith
  have a7 : (1+1/(2*θ))*(R - (3-2*x) + 3*(γ*(x+1)+Y)) ≤ (1+1/(2*θ))*(t+9*γ+3*Y) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : (2+1/θ)*(t+9*γ+3*Y) = 2*((1+1/(2*θ))*(t+9*γ+3*Y)) := by field_simp
  rw [e]; linarith

/-- For x at least two. -/
theorem Known.gap_far {r γ x R L Y t : ℝ} (h : Known f r γ x R L Y) (hx : 2 ≤ x)
    (hR : R ≤ 4/x^2 - x + t) :
    2*(x - 4/x^2 + (if x ≤ 3 then 1/4 else 0)) - 4*(t + 3*(γ*(x+1)) + 3*Y) - Y ≤ L - R := by
  obtain ⟨y, N, B, C, h1, h2, h3, h4, h5⟩ := h
  have a1 := (abs_le.mp h3).1
  have a2 := h1.score
  have a3 := h1.noise_big hx
  linarith

/-- The fits have a low score when some partition has. -/
theorem rel_le {n : ℕ} {v τ r : ℝ} {c : ∀ k : Numbers v, (Fin n → ℝ) → Fin (k + 1) → ℝ} (hv : 0 < v) (hR : 0 < r)
    (hc : Fits v τ c) (k : Numbers v) {X : Fin n → ℝ} {l : List (ℝ × ℝ)} (hl : Chain v 0 1 l)
    (hk : l.length = k) : rel f r c k X ≤ risk f X l/r + τ/r := by
  rw [rel, ← add_div]
  exact div_le_div_of_nonneg_right (near_risk (hc.near k X) hv hl hk) hR.le

theorem int_aff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z Y : Ω → ℝ}
    (hZ : Integrable Z μ) (hY : Integrable Y μ) (a b c : ℝ) : Integrable (fun x => a + b*Z x + c*Y x) μ ∧
      ∫ x, (a + b*Z x + c*Y x) ∂μ = a + b*(∫ x, Z x ∂μ) + c*∫ x, Y x ∂μ := by
  have h1 : Integrable (fun x => a + b*Z x) μ := (integrable_const a).add (hZ.const_mul b)
  have h2 : Integrable (fun x => c*Y x) μ := hY.const_mul c
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_add (integrable_const a) (hZ.const_mul b), integral_const_mul,
    integral_const_mul]
  simp

/-- Between once and twice the best number of bins. -/
theorem near_rel (h : Good f) (hr : InRange κ w) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∃ Z : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Z X) ∧ Integrable Z (sampleLaw f n) ∧
      ∫ X, Z X ∂sampleLaw f n ≤ γ ∧
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c → τ ≤ γ/4*rr f w n →
        ∀ᵐ X ∂sampleLaw f n, ∀ k : Numbers (w n), 1 ≤ (k:ℕ)/bb f w n → (k:ℕ)/bb f w n < 2 →
          rel f (rr f w n) c k X ≤ 3 - 2*((k:ℕ)/bb f w n) + Z X := by
  have hγ4 : 0 < γ/4 := by positivity
  filter_upwards [near_low h hr hγ4, fits_known h hr hγ4, hr.w_pos, h.scale hr]
    with n ⟨Z, Z0, Zi, Zm, Zl⟩ ⟨Y, Y0, Yi, Ym, Yc, _⟩ hw ⟨hB, hR⟩
  have := sampleLaw_prob h.h1 n
  obtain ⟨i1, i2⟩ := int_aff Zi Yi (γ/2) 1 1
  refine ⟨fun X => γ/2 + 1*Z X + 1*Y X, fun X => by have := Z0 X; have := Y0 X; positivity,
    i1, ?_, fun τ c hc hτ => ?_⟩
  · rw [i2]; linarith
  · filter_upwards [Yc] with X hX k k1 k2
    obtain ⟨l, l1, l2, l3⟩ := Zl X k k1 k2
    have h1 := rel_le (f := f) (X := X) hw hR hc k l1 l2
    have h2 := hX l l1
    have h3 : τ/rr f w n ≤ γ/4 := by rw [div_le_iff₀ hR]; exact hτ
    linarith

/-- **The chosen number of bins passes this test.** -/
theorem pick (h : Good f) (hr : InRange κ w) {σ : ℝ} (hσ : 0 < σ) : ∃ ε > 0,
    ∀ᶠ n : ℕ in atTop, ∃ T : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ T X) ∧ Integrable T (sampleLaw f n) ∧
      ∫ X, T X ∂sampleLaw f n ≤ σ ∧
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : (Fin n → ℝ) → Numbers (w n)),
        Fits (w n) τ c → τ ≤ ε*rr f w n → PerfectChoice f c K → ∀ᵐ X ∂sampleLaw f n,
          rel f (rr f w n) c (K X) X + exc f (rr f w n) c (K X) ≤ 1 + T X := by
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ 4*θ ≤ σ/3 :=
    ⟨min (1/4) (σ/12), by positivity, min_le_left _ _, by linarith [min_le_right (1/4) (σ/12)]⟩
  obtain ⟨γ, hγ, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ (14 + 13/θ)*γ ≤ σ/3 :=
    ⟨σ/3/(14+13/θ), by positivity, by field_simp; rfl⟩
  refine ⟨γ/4, by positivity, ?_⟩
  have hbt : Tendsto (bb f w) atTop atTop := hr.best_top h.cst
  filter_upwards [near_rel h hr hγ, fits_known h hr hγ, hr.w_pos, h.scale hr, hr.u_one, h.best_small hr 2,
    hbt.eventually_ge_atTop (max 2 (1/γ)), hr.nw.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0]
    with n ⟨Z, Z0, Zi, Zm, Zl⟩ ⟨Y, Y0, Yi, Ym, _, Yk⟩ hw ⟨hB, hR⟩ hu hbu hbig hnw hn
  have := sampleLaw_prob h.h1 n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := bb f w n
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hbig
  have hb3 : 1/b ≤ γ := by
    have := (le_max_right _ _).trans hbig
    rw [div_le_iff₀ hγ] at this
    rw [div_le_iff₀ hB]; linarith
  have c1 := Nat.le_ceil b
  have c2 := Nat.ceil_lt_add_one hB.le
  let J : Numbers (w n) := ⟨⌈b⌉₊, Nat.one_le_iff_ne_zero.mpr (by positivity), by
    have h1 : (⌈b⌉₊:ℝ) ≤ uu w n := by linarith
    calc (⌈b⌉₊:ℝ)*w n ≤ uu w n*w n := by gcongr
      _ = (n*w n)^2 := by unfold uu; ring
      _ ≤ 1 := pow_le_one₀ (by positivity) hnw.le⟩
  have hx1 : 1 ≤ ((J:ℕ):ℝ)/b := by rw [le_div_iff₀ hB, one_mul]; exact c1
  have hx2 : ((J:ℕ):ℝ)/b ≤ 1 + γ := by
    have : ((J:ℕ):ℝ)/b ≤ (b+1)/b := div_le_div_of_nonneg_right c2.le hB.le
    have e : (b+1)/b = 1+1/b := by field_simp
    linarith
  have hx3 : ((J:ℕ):ℝ)/b < 2 := by
    rw [div_lt_iff₀ hB]; change (⌈b⌉₊:ℝ) < _; linarith
  obtain ⟨i1, i2⟩ := int_aff Zi Zi (2*(σ/3)) 1 0
  refine ⟨fun X => 2*(σ/3) + 1*Z X + 0*Z X, fun X => by have := Z0 X; positivity, i1, ?_, ?_⟩
  · rw [i2]
    have : γ ≤ (14+13/θ)*γ := by
      refine le_mul_of_one_le_left hγ.le ?_
      have : 0 ≤ 13/θ := by positivity
      linarith
    linarith
  intro τ c K hc hτ hK
  have hZ := Zl τ c hc hτ
  have hk := Yk τ c hc
  have hE : exc f (rr f w n) c J ≤ 2*(σ/3) := by
    have hi := (los_int h.h1 hw hR hc J).sub (rel_int h.h1 hw hR hc J)
    obtain ⟨i1, i2⟩ := int_aff Zi Yi (10*γ + 4*θ + 1/θ*(9*γ)) (1/θ) (1/θ*3+3)
    have h1 := integral_mono_ae hi i1 (by
        filter_upwards [hZ, hk] with X g1 g2
        have := (g2 J).gap_le hθ hθ1 hx3.le hγ.le (g1 J hx1 hx3)
        simp only [Pi.sub_apply]; linarith)
    rw [i2] at h1
    have h2 : 1/θ*(∫ X, Z X ∂sampleLaw f n + 9*γ + 3*∫ X, Y X ∂sampleLaw f n) ≤ 1/θ*(13*γ) := by
      gcongr; linarith
    have e2 : (14+13/θ)*γ = 14*γ + 1/θ*(13*γ) := by ring
    change ∫ X, (los f (rr f w n) c J X - rel f (rr f w n) c J X) ∂sampleLaw f n ≤ _
    simp only [Pi.sub_apply] at h1
    linarith
  filter_upwards [hZ] with X g1
  have g2 := g1 J hx1 hx3
  have g3 := perfect_rel h.h1 hw hR hc hK X J
  linarith

end OracleCount.ShortBins
