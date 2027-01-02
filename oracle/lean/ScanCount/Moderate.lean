import ScanCount.Facts
import Mathlib.Tactic

/-! # The score and the loss for a moderate number of bins

Up to small terms both are functions of the number of bins. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w σ d : ℝ}

/-- A partition whose score is within σ of the least with this number of bins. -/
structure Best (X : Fin n → ℝ) (w σ : ℝ) (l : List (ℝ × ℝ)) : Prop where
  chain : Chain w 0 1 l
  best : ∀ l', Chain w 0 1 l' → l'.length = l.length →
    ShortBins.total (ShortBins.gain X) l' ≤ ShortBins.total (ShortBins.gain X) l + σ

theorem Best.rr_le (h : Best X w σ l) (hf : Continuous f) (hn : 0 < n) (hw : 0 < w) {l' : List (ℝ × ℝ)}
    (h1 : Chain w 0 1 l') (h2 : l'.length = l.length) : rr f X d l ≤ rr f X d l' + d^2*σ := by
  rw [rr_gain hf hn hw h.chain, rr_gain hf hn hw h1]
  nlinarith [mul_le_mul_of_nonneg_left (h.best l' h1 h2) (sq_nonneg d)]

theorem root_up {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) : 1 + θ/3 - θ^2 ≤ (1+θ)^(1/3:ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [root_cube (by linarith)]
  have h2 : θ^2 ≤ θ/2 := by nlinarith
  have h3 := sq_nonneg θ
  set t := θ/3 - θ^2 with ht
  have t1 : t^2 ≤ θ^2/9 + θ^2/9 := by nlinarith [mul_nonneg h3 h0, mul_nonneg h3 h3]
  have t2 : t^3 ≤ θ^2 := by nlinarith [sq_nonneg t]
  have : 1 + θ/3 - θ^2 = 1 + t := by ring
  rw [this]; nlinarith

theorem root_down {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) : 1 - θ/3 - θ^2 ≤ (1-θ)^(1/3:ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.rpow_nonneg (by linarith) _) ?_
  rw [root_cube (by linarith)]
  set t := θ/3 + θ^2 with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ θ := by nlinarith
  have t2 : t^2 ≤ θ^2 := pow_le_pow_left₀ t0 t1 2
  have : 1 - θ/3 - θ^2 = 1 - t := by ring
  rw [this]; nlinarith [mul_nonneg t0 (sq_nonneg t)]

/-- The squared bias follows from the price inequality at two weights. -/
theorem pin {θ H b ν t e : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1/2) (hH : 0 ≤ H)
    (hu : (1+θ)^(1/3:ℝ)*H ≤ (1+θ)*b - ν + t + e) (hd : (1-θ)^(1/3:ℝ)*H ≤ (1-θ)*b - ν + t + e)
    (hs : b - ν ≤ H - t + e) : |b - H/3| ≤ θ*H + 2*e/θ := by
  have g1 := mul_le_mul_of_nonneg_right (root_up h0.le h1) hH
  have g2 := mul_le_mul_of_nonneg_right (root_down h0.le h1) hH
  have e1 : θ*(θ*H + 2*e/θ) = θ^2*H + 2*e := by field_simp
  rw [abs_le]; constructor
  · refine le_of_mul_le_mul_left ?_ h0
    rw [mul_neg, e1]; nlinarith
  · refine le_of_mul_le_mul_left ?_ h0
    rw [e1]; nlinarith

theorem Reg.curve_mem (h : Reg f g c F K) {p P : ℝ} (hp : F ≤ 2*p) (hP : p ≤ P) :
    0 ≤ curve f g p ∧ curve f g p ≤ psi (K^2/12) P := by
  have hi := h.phi_int p (a := 0) (b := 1) (by simp) (by simp)
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun x hx => (h.phi_bound hp hP hx).1
  · have := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one (α := ℝ)) hi
      (intervalIntegrable_const (c := psi (K^2/12) P)) fun x hx => (h.phi_bound hp hP hx).2
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at this
    exact this

/-- The value of the price problem. -/
def val (f g : ℝ → ℝ) (F P κ : ℝ) : ℝ := sSup ((fun p => curve f g p - p*κ) '' Icc (F/2) P)

theorem Reg.val_spec (h : Reg f g c F K) {P κ : ℝ} (hP : F ≤ P) (hκ : 0 ≤ κ) :
    (∀ p, F ≤ 2*p → p ≤ P → curve f g p - p*κ ≤ val f g F P κ) ∧
      ∀ e > 0, ∃ p, F ≤ 2*p ∧ p ≤ P ∧ val f g F P κ - e < curve f g p - p*κ := by
  have hF := h.F_pos
  have hb : BddAbove ((fun p => curve f g p - p*κ) '' Icc (F/2) P) := by
    refine ⟨psi (K^2/12) P, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have h1 := (h.curve_mem (p := p) (by linarith [hp.1]) hp.2).2
    have : 0 ≤ p*κ := mul_nonneg (by linarith [hp.1]) hκ
    simp only; linarith
  refine ⟨fun p h1 h2 => le_csSup hb ⟨p, ⟨by linarith, h2⟩, rfl⟩, fun e he => ?_⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, h3⟩ := exists_lt_of_lt_csSup (s := (fun p => curve f g p - p*κ) '' Icc (F/2) P)
    ⟨_, ⟨F, ⟨by linarith, hP⟩, rfl⟩⟩ (sub_lt_self _ he)
  exact ⟨p, by linarith [hp.1], hp.2, h3⟩

/-- High prices are bad when there are many bins. -/
theorem Reg.high_price (h : Reg f g c F K) {p δ κ : ℝ} (hp : F ≤ 2*p) (hδ : 0 < δ) (hκ : δ ≤ κ) :
    curve f g p - p*κ ≤ K^2/δ^2 - p*δ/2 := by
  have hF := h.F_pos
  have h1 := (h.curve_mem hp le_rfl).2
  have h2 := psi_le (a := K^2/12) (s := p) (t := 2/δ) (by positivity) (by linarith) (by positivity)
  have e : K^2/12*(2/δ)^2 + p/(2/δ) = K^2/δ^2/3 + p*δ/2 := by field_simp; ring
  rw [e] at h2
  have h3 : p*δ ≤ p*κ := mul_le_mul_of_nonneg_left hκ (by linarith)
  have h4 : 0 ≤ K^2/δ^2 := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- The score and the loss with a moderate number of bins, read off at any price p that is within η
of the best one. -/
theorem Reg.moderate_price (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) {δ M ε : ℝ} (hδ : 0 < δ)
    (hM : δ ≤ M) (hε : 0 < ε) : ∃ P, F ≤ P ∧ ∃ η > 0, η ≤ ε ∧ ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ,
      (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧ ∫ X, Y X ∂sampleLaw f n ≤ ε ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ σ l, dd w n^2*σ ≤ η → Best X (w n) σ l →
        δ ≤ l.length/dd w n → l.length/dd w n ≤ M → ∀ p, F ≤ 2*p → p ≤ P →
          val f g F P (l.length/dd w n) - η < curve f g p - p*(l.length/dd w n) →
          |rr f X (dd w n) l - val f g F P (l.length/dd w n)| ≤ ε + Y X ∧
          |bb f (dd w n) l + nn f X (dd w n) l - (2*(curve f g p/3) - val f g F P (l.length/dd w n))| ≤
            ε + Y X := by
  have hF := h.F_pos
  have hK := h.K_pos
  have hM0 : 0 < M := hδ.trans_le hM
  set A := K^2/δ^2 with hA
  have hA0 : 0 < A := by positivity
  set P₁ := 2/δ*(A + F*M + 1) with hP₁
  have hP₁0 : 0 < P₁ := by positivity
  set Q := psi (K^2/12) P₁ with hQ
  have hQ0 : 0 ≤ Q := psi_nonneg (by positivity) hP₁0.le
  set θ := min (1/2) (ε/(8*(Q+1))) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1/2 := min_le_left _ _
  have hθQ : θ*Q ≤ ε/8 := by
    have h1 : θ ≤ ε/(8*(Q+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the constant of all errors
  set D := 100*(1+M)*(1 + A + F*M)  with hD
  have hD0 : 100 ≤ D := by
    have : 1 ≤ (1+M)*(1 + A + F*M) := one_le_mul_of_one_le_of_one_le (by linarith) (by
      have : 0 ≤ F*M := by positivity
      linarith)
    rw [hD]; linarith
  set η := min (1/2) (ε*θ/(100*D)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1/2 := min_le_left _ _
  have hηD : 100*(D*η) ≤ ε*θ := by
    have h1 : η ≤ ε*θ/(100*D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨P, hP, ht⟩ := h.trial hw hδ hM hη0
  have hηε : η ≤ ε := by
    have : η*1 ≤ D*η := by rw [mul_comm]; gcongr; linarith
    have : ε*θ ≤ ε*1 := by gcongr; linarith
    linarith
  refine ⟨P, hP, η, hη0, hηε, ?_⟩
  filter_upwards [ht, h.facts hw P hη0, (dd_top hw).eventually_gt_atTop 0, hw.positive, eventually_gt_atTop 0]
    with n ⟨Y, Y0, Yi, Ym, hY⟩ ⟨Z, Z0, Zi, Zm, hZ⟩ hd hw0 hn
  refine ⟨fun X => 40/θ*(Y X + Z X), fun X => mul_nonneg (by positivity) (add_nonneg (Y0 X) (Z0 X)),
    (Yi.add Zi).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_add Yi Zi]
    calc _ ≤ 40/θ*(η+η) := by gcongr
      _ = 80*η/θ := by ring
      _ ≤ ε := by rw [div_le_iff₀ hθ0]; nlinarith
  filter_upwards [hY, hZ] with X hY hZ σ l hσ hl k1 k2 p q1 q2 q3
  set κ := (l.length:ℝ)/dd w n with hκ
  have y0 := Y0 X
  have z0 := Z0 X
  have hκ0 : 0 ≤ κ := hδ.le.trans k1
  obtain ⟨v1, -⟩ := h.val_spec hP hκ0
  set V := val f g F P κ
  have hκF : F*κ ≤ F*M := by gcongr
  -- the bounds of the value
  have V1 : -(F*M) ≤ V := by
    have h1 := v1 F (by linarith) hP
    have h2 := (h.curve_mem (p := F) (by linarith) le_rfl).1
    linarith
  have V2 : V ≤ A + 1 := by
    have h1 := h.high_price q1 hδ k1
    have : 0 ≤ p*δ/2 := by have : 0 ≤ p := by linarith
                           positivity
    linarith
  have p1 : p ≤ P₁ := by
    have h1 := h.high_price q1 hδ k1
    have h2 : p*δ/2 ≤ A + F*M + 1 := by linarith
    rw [hP₁, div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  obtain ⟨H0, H1⟩ := h.curve_mem q1 p1
  set H := curve f g p
  -- the score
  obtain ⟨s, s1, s2, m, m1, m2, m3⟩ := hY l.length k1 k2
  have S1 := hl.rr_le (f := f) (d := dd w n) h.dens.cont hn hw0 m1 m2
  have S2 := v1 s s1 s2
  have B0 : 0 ≤ bb f (dd w n) l := by
    unfold bb
    refine mul_nonneg (sq_nonneg _) (List.sum_nonneg fun x hx => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact intervalIntegral.integral_nonneg (by linarith [(Chain.mem hl.chain hw0 e he).2.1]) fun x _ => sq_nonneg _
  have N1 := hZ.top l hl.chain
  have x1 := abs_le.mp (hZ.cross l hl.chain)
  have eS := rr_eq f X (dd w n) l
  have low1 := hZ.low l hl.chain p 1 q1 q2 zero_le_one (by norm_num)
  have low2 := hZ.low l hl.chain p (1+θ) q1 q2 (by linarith) (by linarith)
  have low3 := hZ.low l hl.chain p (1-θ) q1 q2 (by linarith) (by linarith)
  rw [Real.one_rpow, one_mul, one_mul] at low1
  set S := rr f X (dd w n) l
  set b := bb f (dd w n) l
  set ν := nn f X (dd w n) l
  set x := xx f X (dd w n) l
  change _ ≤ F*κ + η*(1+κ) + Z X at N1
  change H ≤ b - ν + p*κ + η*(1+κ) + Z X at low1
  change _ ≤ _ + p*κ + η*(1+κ) + Z X at low2 low3
  change rr f X (dd w n) m ≤ curve f g s - s*κ + η + Y X at m3
  have hηκ : η*(1+κ) ≤ η*(1+M) := by gcongr
  have hηM0 : 0 ≤ η*M := by positivity
  have S3 : S ≤ V + 2*η + Y X := by linarith
  have hηM : η*(1+M) ≤ 1/2*(1+M) := by gcongr
  have b1 : b ≤ 2*(A + F*M + 5 + M) + 2*Y X + 4*Z X := by
    have : η*b ≤ 1/2*b := by gcongr
    linarith
  set R := 2*(A + F*M + 5 + M)
  have ex : |x| ≤ η*(R+1) + Y X + 3*Z X := by
    refine (hZ.cross l hl.chain).trans ?_
    have h1 : η*b ≤ η*(R + 2*Y X + 4*Z X) := by gcongr
    have h2 : η*(2*Y X + 4*Z X) ≤ 1/2*(2*Y X + 4*Z X) := by gcongr
    linarith
  set e := η*(R + M + 5) + 2*Y X + 4*Z X with he
  have x2 := abs_le.mp ex
  have hηR : η*(R+M+5) = η*(R+1) + η*(1+M) + 3*η := by ring
  have key := pin (θ := θ) (H := H) (b := b) (ν := ν) (t := p*κ) (e := e) hθ0 hθ1 H0
    (by linarith) (by linarith) (by linarith)
  have hR : R + M + 5 ≤ D := by
    have h1 : 0 ≤ F*M := by positivity
    have h2 : (1:ℝ) + M + (A + F*M) ≤ (1+M)*(1+A+F*M) := by nlinarith [mul_nonneg hM0.le (by linarith : 0 ≤ A + F*M)]
    rw [hD]; linarith
  have e1 : e ≤ D*η + 4*(Y X + Z X) := by
    have := mul_le_mul_of_nonneg_left hR hη0.le
    rw [he]; linarith
  have e0 : 0 ≤ e := by
    have : 0 ≤ R := by positivity
    positivity
  have hθe : e/θ ≤ ε/100 + 4*((Y X + Z X)/θ) := by
    rw [div_le_iff₀ hθ0]
    have : (ε/100 + 4*((Y X + Z X)/θ))*θ = ε*θ/100 + 4*(Y X + Z X) := by field_simp
    rw [this]; linarith
  have hee : e ≤ e/θ := by rw [le_div_iff₀ hθ0]; nlinarith
  have hYZ : 40/θ*(Y X + Z X) = 40*((Y X + Z X)/θ) := by ring
  have hYZ0 : 0 ≤ (Y X + Z X)/θ := by positivity
  have k3 : |b - H/3| ≤ ε/8 + 2*(e/θ) := by
    refine key.trans ?_
    have : θ*H ≤ θ*Q := by gcongr
    have : 2*e/θ = 2*(e/θ) := by ring
    linarith
  have SV : |S - V| ≤ 2*e := by
    rw [abs_le]; constructor
    · linarith
    · have : 0 ≤ R := by positivity
      have : 0 ≤ η*R := by positivity
      linarith
  rw [hYZ]
  refine ⟨by linarith, ?_⟩
  have k4 := abs_le.mp k3
  have k5 := abs_le.mp SV
  change |b + ν - (2*(H/3) - V)| ≤ _
  rw [abs_le]; constructor <;> linarith [k4.1, k4.2, k5.1, k5.2, x2.1, x2.2]

/-- **The score and the loss with a moderate number of bins.** -/
theorem Reg.moderate (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) {δ M ε : ℝ} (hδ : 0 < δ) (hM : δ ≤ M)
    (hε : 0 < ε) : ∃ V ℓ : ℝ → ℝ, ∃ ε₁ > 0, ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧
      Integrable Y (sampleLaw f n) ∧ ∫ X, Y X ∂sampleLaw f n ≤ ε ∧ ∀ᵐ X ∂sampleLaw f n, ∀ σ l,
        dd w n^2*σ ≤ ε₁ → Best X (w n) σ l → δ ≤ l.length/dd w n → l.length/dd w n ≤ M →
          |rr f X (dd w n) l - V (l.length/dd w n)| ≤ ε + Y X ∧
          |bb f (dd w n) l + nn f X (dd w n) l - ℓ (l.length/dd w n)| ≤ ε + Y X := by
  obtain ⟨P, hP, η, hη, _, hn⟩ := h.moderate_price hw hδ hM hε
  choose! q hq using fun κ (hκ : 0 ≤ κ) => (h.val_spec hP hκ).2 η hη
  refine ⟨val f g F P, fun κ => 2*(curve f g (q κ)/3) - val f g F P κ, η, hη, ?_⟩
  filter_upwards [hn] with n ⟨Y, Y0, Yi, Ym, hY⟩
  refine ⟨Y, Y0, Yi, Ym, ?_⟩
  filter_upwards [hY] with X hX σ l hσ hl k1 k2
  obtain ⟨q1, q2, q3⟩ := hq _ (hδ.le.trans k1)
  exact hX σ l hσ hl k1 k2 _ q1 q2 q3

end OracleCount.ScanCount
