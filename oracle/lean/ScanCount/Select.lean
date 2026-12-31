import ScanCount.Cases
import ShortBins.Main
import Mathlib.Tactic

/-! # The perfect correction and hindsight have the same loss, in units of 1/d² -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber CountCurve
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain)

variable {f₀ g : ℝ → ℝ} {c₁ F K P η d w τ c₀ : ℝ} {n : ℕ} {Y : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}

theorem Stage.lo_low (S : Stage f₀ g c₁ F K P η d w n Y) (hc : Fits w τ c)
    (hleast : ∀ (w : ℝ) (l : List (ℝ × ℝ)), 0 < w → Chain w 0 1 l → 0 < l.length →
      c₀/(l.length:ℝ)^2 ≤ ShortBins.total (ShortBins.bias (ext f₀)) l) (k : Numbers w) (X : Fin n → ℝ) :
    c₀/(((k:ℕ):ℝ)/d)^2 ≤ lo f₀ d c k X := by
  have hd := S.d_pos
  obtain ⟨l, l1, l2, l3, l4⟩ := S.list hc k X
  have hkn : (0:ℝ) < ((k:ℕ):ℝ) := by exact_mod_cast k.2.1
  have n0 := S.reg.nn_nonneg (X := X) S.w_pos l1.chain d
  have := hleast w l S.w_pos l1.chain (by rw [l2]; exact k.2.1)
  rw [l2] at this
  have h1 : c₀/(((k:ℕ):ℝ)/d)^2 ≤ bb (ext f₀) d l := by
    calc c₀/(((k:ℕ):ℝ)/d)^2 = d^2*(c₀/((k:ℕ):ℝ)^2) := by field_simp
      _ ≤ _ := by unfold bb; gcongr
  rw [l4]; linarith

/-- The mean loss and the correction with a moderate number of bins. -/
theorem Stage.mid (S : Stage f₀ g c₁ F K P η d w n Y) (hc : Fits w τ c) {Z : (Fin n → ℝ) → ℝ} {ε v s : ℝ}
    (Zi : Integrable Z (sampleLaw f₀ n)) (Zm : ∫ X, Z X ∂sampleLaw f₀ n ≤ ε) (k : Numbers w)
    (hZ : ∀ᵐ X ∂sampleLaw f₀ n, |su (ext f₀) d (c k) X - v| ≤ ε + Z X ∧ |lo f₀ d c k X - s| ≤ ε + Z X) :
    |∫ X, lo f₀ d c k X ∂sampleLaw f₀ n - s| ≤ 2*ε ∧ |gp f₀ d c k - (s - v)| ≤ 4*ε := by
  have hprob := sampleLaw_prob S.h1 n
  have key : ∀ {G : (Fin n → ℝ) → ℝ} {t a : ℝ}, 0 ≤ a → Integrable G (sampleLaw f₀ n) →
      (∀ᵐ X ∂sampleLaw f₀ n, |G X - t| ≤ a*(ε + Z X)) → |∫ X, G X ∂sampleLaw f₀ n - t| ≤ a*(2*ε) := by
    intro G t a ha hG h
    have h0 : Integrable (fun X => a*(ε + Z X)) (sampleLaw f₀ n) := ((integrable_const ε).add Zi).const_mul a
    have h1 : |∫ X, (G X - t) ∂sampleLaw f₀ n| ≤ ∫ X, a*(ε + Z X) ∂sampleLaw f₀ n :=
      norm_integral_le_of_norm_le (f := fun X => G X - t) h0 h
    have a1 := integral_sub hG (integrable_const (μ := sampleLaw f₀ n) t)
    have a2 := integral_add (integrable_const (μ := sampleLaw f₀ n) ε) Zi
    rw [a1, integral_const_mul, a2] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) ha)
  constructor
  · have := key (G := lo f₀ d c k) (t := s) zero_le_one (S.lo_int hc k) (by
      filter_upwards [hZ] with X h; rw [one_mul]; exact h.2)
    linarith
  · have := key (G := fun X => lo f₀ d c k X - su (ext f₀) d (c k) X) (t := s - v) zero_le_two
      ((S.lo_int hc k).sub (S.su_int hc k)) (by
        filter_upwards [hZ] with X h
        have h1 := abs_le.mp h.1
        have h2 := abs_le.mp h.2
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    unfold gp
    linarith

theorem int_five {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A B C D : Ω → ℝ}
    (a : Integrable A μ) (b : Integrable B μ) (c : Integrable C μ) (e : Integrable D μ) (s p q r t : ℝ) :
    Integrable (fun x => s + p*A x + q*B x + r*C x + t*D x) μ ∧
    ∫ x, (s + p*A x + q*B x + r*C x + t*D x) ∂μ = s + p*(∫ x, A x ∂μ) + q*(∫ x, B x ∂μ) + r*(∫ x, C x ∂μ) +
      t*∫ x, D x ∂μ := by
  have h1 := (integrable_const (μ := μ) s).add (a.const_mul p)
  have h2 := h1.add (b.const_mul q)
  have h3 := h2.add (c.const_mul r)
  refine ⟨h3.add (e.const_mul t), ?_⟩
  have e4 := integral_add h3 (e.const_mul t)
  have e3 := integral_add h2 (c.const_mul r)
  have e2 := integral_add h1 (b.const_mul q)
  have e1 := integral_add (integrable_const (μ := μ) s) (a.const_mul p)
  simp only [Pi.add_apply] at e1 e2 e3 e4
  rw [e4, e3, e2, e1]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

set_option maxHeartbeats 1600000 in
/-- **The two mean losses are both close to one number s**, and so is the mean loss at one number of
bins k₂ that does not depend on the sample. -/
theorem select_count (h₀ : H1Density f₀) (h : Reg (ext f₀) g c₁ F K) {w : ℕ → ℝ} (hw : Dense w) :
    ∃ m₀ > 0, ∃ C : ℝ, ∃ δ > 0, ∃ M ≥ δ, ∀ ε > 0, ∃ ε₁ > 0, ∀ᶠ n : ℕ in atTop, ∃ s : ℝ, m₀ - ε ≤ s ∧
      ∃ k₂ : Numbers (w n), δ ≤ ((k₂:ℕ):ℝ)/dd w n ∧ ((k₂:ℕ):ℝ)/dd w n ≤ M ∧
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c → dd w n^2*τ ≤ ε₁ →
        ∫ X, lo f₀ (dd w n) c k₂ X ∂sampleLaw f₀ n ≤ s + ε ∧
        (∀ κ : (Fin n → ℝ) → Numbers (w n), PerfectChoice f₀ c κ →
          ∫ X, lo f₀ (dd w n) c (κ X) X ∂sampleLaw f₀ n ≤ s + ε) ∧
        s - ε ≤ dd w n^2*(∫ X, hindsight f₀ c X ∂sampleLaw f₀ n) ∧
        dd w n^2*(∫ X, hindsight f₀ c X ∂sampleLaw f₀ n) ≤ C := by
  have hF := h.F_pos
  have hK := h.K_pos
  obtain ⟨c₀, hc₀, hleast⟩ := h.least
  set B := 3*K^2 + 6*(F+1) + 9 with hB
  have hB0 : 0 < B := by positivity
  set C := K^2 + 1 + (2*B+1) with hC
  have hC0 : 0 < C := by positivity
  set G := 2*(C+5) + (B+5) + 1 with hG
  have hG1 : 1 ≤ G := by rw [hG]; linarith
  obtain ⟨M₁, hM₁, hhigh⟩ := h.score_high hw hG1
  obtain ⟨M₂, hM₂, hmany⟩ := h.many hw (show 0 ≤ G by linarith)
  set M := max (max M₁ M₂) 2 with hM
  have hM2 : 2 ≤ M := le_max_right _ _
  have hMa : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMb : M₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  set δ := min 1 (c₀/(4*(C+F+5)+B+5)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : ∀ x : ℝ, 0 < x → x ≤ δ → 4*(C+F+5)+B+5 ≤ c₀/x^2 := fun x hx hxd => by
    have h1 : x ≤ c₀/(4*(C+F+5)+B+5) := hxd.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    have h2 : x^2 ≤ x := by nlinarith
    calc _ ≤ (4*(C+F+5)+B+5)*x := by gcongr
      _ ≤ c₀ := by linarith
  refine ⟨c₀/M^2, by positivity, B, δ, hδ0, M, by linarith, fun ε hε => ?_⟩
  set D := 5*(3*K^2+3*F+10) with hD
  have hD0 : 0 < D := by positivity
  set ε' := min 1 (ε/(100*(D+1))) with hε'
  have hε0 : 0 < ε' := lt_min one_pos (by positivity)
  have hε1 : ε' ≤ 1 := min_le_left _ _
  have hε2 : 100*ε' + 100*(D*ε') ≤ ε := by
    have h1 : ε' ≤ ε/(100*(D+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hDε : 0 < D*ε' := by positivity
  obtain ⟨V, ℓ, ε₁, hε₁, hmod⟩ := h.moderate hw hδ0 (show δ ≤ M by linarith) hε0
  set η := min (1/4) (min (c₀/(12*K^2)) (min (1/(3*F+12)) ε')) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) hε0))
  have hη1 : η*(12*K^2) ≤ c₀ := by
    rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η*(3*F+12) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : η ≤ ε' := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hfacts := h.facts hw F hη0
  have hanch := h.anchor hw hε0
  have hhigh := hhigh ε' hε0
  have hmany := hmany ε' hε0
  simp only [ext_law h₀] at hfacts hmod hanch hhigh hmany
  refine ⟨min 1 ε₁, lt_min one_pos hε₁, ?_⟩
  filter_upwards [hfacts, hmod, hanch, hhigh, hmany, (dd_top hw).eventually_ge_atTop 1,
    hw.gap_top.eventually_ge_atTop 1, hw.positive, wide_enough hw 1, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n ⟨Y, Y0, Yi, Ym, hY⟩ ⟨Z, Z0, Zi, Zm, hZ⟩ ⟨U, U0, Ui, Um, k1w, k1p, k1a, k1b, hU⟩
      ⟨W, W0, Wi, Wm, hW⟩ ⟨T, T0, Ti, Tm, hT⟩ hd1 hL1 hw0 b1 hn2 b6
  have hn1 : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hprob := sampleLaw_prob h₀ n
  change 1 ≤ Real.log n at b6
  set d := dd w n
  set Λ := Extreme.Fast.gap w n
  have hd : 0 < d := by linarith
  have hL : 0 < Λ := by linarith
  have S : Stage f₀ g c₁ F K F η d (w n) n Y := ⟨h₀, h, hη0, min_le_left _ _, hn1, hw0, hd1,
    by rw [div_le_iff₀ hw0]; linarith, Y0, Yi, Ym, hY⟩
  have := numbers_finite hw0
  have := Fintype.ofFinite (Numbers (w n))
  let k₁ : Numbers (w n) := ⟨⌈d⌉₊, k1p, k1w⟩
  let R : Finset (Numbers (w n)) := Finset.univ.filter fun k => δ ≤ ((k:ℕ):ℝ)/d ∧ ((k:ℕ):ℝ)/d ≤ M
  have hk₁ : k₁ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    constructor
    · exact hδ1.trans k1a
    · exact k1b.trans hM2⟩
  obtain ⟨k', hk', hmin⟩ := Finset.exists_min_image R (fun k => ℓ (((k:ℕ):ℝ)/d)) ⟨k₁, hk₁⟩
  set s := ℓ (((k':ℕ):ℝ)/d) with hs
  have hRm : ∀ k : Numbers (w n), k ∈ R ↔ δ ≤ ((k:ℕ):ℝ)/d ∧ ((k:ℕ):ℝ)/d ≤ M := fun k => by
    simp [R]
  -- facts for every rule
  have hall : ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c →
      d^2*τ ≤ min 1 ε₁ → (∀ᵐ X ∂sampleLaw f₀ n, ∀ k ∈ R,
        |su (ext f₀) d (c k) X - V (((k:ℕ):ℝ)/d)| ≤ ε' + Z X ∧ |lo f₀ d c k X - ℓ (((k:ℕ):ℝ)/d)| ≤ ε' + Z X) := by
    intro τ c hc hτ
    filter_upwards [hZ] with X hZ k hk
    obtain ⟨l, l1, l2, l3, l4⟩ := S.list hc k X
    obtain ⟨r1, r2⟩ := (hRm k).mp hk
    have := hZ τ l (hτ.trans (min_le_right _ _)) l1 (by rw [l2]; exact r1) (by rw [l2]; exact r2)
    rw [l2] at this
    rw [l3, l4]; exact this
  have hmean : ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c →
      d^2*τ ≤ min 1 ε₁ → ∀ k ∈ R, |∫ X, lo f₀ d c k X ∂sampleLaw f₀ n - ℓ (((k:ℕ):ℝ)/d)| ≤ 2*ε' ∧
        |gp f₀ d c k - (ℓ (((k:ℕ):ℝ)/d) - V (((k:ℕ):ℝ)/d))| ≤ 4*ε' := fun τ c hc hτ k hk =>
    S.mid hc Zi Zm k (by filter_upwards [hall τ c hc hτ] with X hX; exact hX k hk)
  -- the bounds on s
  have hexist : ∃ c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ, Fits (w n) (min 1 ε₁/d^2) c := by
    choose c h1 h2 using fun k : Numbers (w n) => exists_nearBest n hw0 k.2.1 k.2.2
      (show 0 < min 1 ε₁/d^2 by positivity)
    exact ⟨c, h1, h2⟩
  obtain ⟨a, ha⟩ := hexist
  have hτa : d^2*(min 1 ε₁/d^2) ≤ min 1 ε₁ := le_of_eq (by field_simp)
  have hmean1 : ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c →
      d^2*τ ≤ min 1 ε₁ → ∫ X, lo f₀ d c k₁ X ∂sampleLaw f₀ n ≤ B := fun τ c hc hτ => by
    have h1 := S.lo_mean hc (hτ.trans (min_le_left _ _)) k₁
    have k1a' : 1 ≤ ((k₁:ℕ):ℝ)/d := k1a
    have k1b' : ((k₁:ℕ):ℝ)/d ≤ 2 := k1b
    have h2 : 3*K^2/(((k₁:ℕ):ℝ)/d)^2 ≤ 3*K^2 := div_le_self (by positivity) (one_le_pow₀ k1a')
    have h3 : 3*(F+1)*(((k₁:ℕ):ℝ)/d) ≤ 3*(F+1)*2 := by gcongr
    rw [hB]; linarith
  have s1 : s ≤ B + 2 := by
    have h1 := hmin k₁ hk₁
    have h2 := (abs_le.mp (hmean _ a ha hτa k₁ hk₁).1).1
    have h3 := hmean1 _ a ha hτa
    linarith
  have s2 : c₀/M^2 - 2*ε' ≤ s := by
    have h2 := (abs_le.mp (hmean _ a ha hτa k' hk').1).2
    have h3 := integral_mono (integrable_const _) (S.lo_int ha k') (S.lo_low ha hleast k')
    simp only [integral_const, probReal_univ, one_smul] at h3
    have h4 : c₀/M^2 ≤ c₀/(((k':ℕ):ℝ)/d)^2 := by
      have := S.pos k'
      gcongr
      exact ((hRm k').mp hk').2
    linarith
  have hεs : 0 ≤ c₀/M^2 := by positivity
  refine ⟨s, by linarith, k', ((hRm k').mp hk').1, ((hRm k').mp hk').2, fun τ c hc hτ => ?_⟩
  have hτ1 : d^2*τ ≤ 1 := hτ.trans (min_le_left _ _)
  have hUm : ∫ X, U X ∂sampleLaw f₀ n ≤ ε' := Um.trans (div_le_self hε0.le hL1)
  have hWm : Λ*∫ X, W X ∂sampleLaw f₀ n ≤ ε' := by
    rw [le_div_iff₀ hL] at Wm; linarith
  have hUL : Λ*∫ X, U X ∂sampleLaw f₀ n ≤ ε' := by
    rw [le_div_iff₀ hL] at Um; linarith
  have hw1 : w n ≤ 1 := by
    have := k₁.2.2
    have h1 : (1:ℝ) ≤ ((k₁:ℕ):ℝ) := by exact_mod_cast k₁.2.1
    nlinarith
  refine ⟨by linarith [(abs_le.mp (hmean τ c hc hτ k' hk').1).2], ?_, ?_, ?_⟩
  · intro κ hκ
    have hgp := S.gp_top hc k₁
    have hgp1 := hmean1 τ c hc hτ
    obtain ⟨j1, j2⟩ := int_five Zi Yi Ui Wi (s + 11*ε') 3 25 (8 + D*Λ) (D*Λ)
    have hpt := integral_mono_ae (ShortBins.choice_int h₀ hw0 (show 0 < 1/d^2 by positivity) hc hκ) j1 (by
      filter_upwards [hall τ c hc hτ, S.few hc hτ1 hc₀ hleast hη1 hη2 hC0.le,
        S.over hc hτ1 (C := C) (G := G) hL (by rw [hG]; linarith) W0 hM₁ hW] with X g1 g2 g3
      change lo f₀ d c (κ X) X ≤ _
      have z0 := Z0 X
      have y0 := Y0 X
      have u0 := U0 X
      have w0 := W0 X
      have t1 : 0 ≤ D*Λ*U X := by positivity
      have t2 : 0 ≤ D*Λ*W X := by positivity
      -- the criterion against the fixed competitor
      have hcrit : su (ext f₀) d (c (κ X)) X + gp f₀ d c (κ X) ≤ C + U X := by
        have h1 := S.crit hc hκ X k₁
        obtain ⟨l, l1, l2, l3, l4⟩ := S.list hc k₁ X
        have h2 := hU X τ l hτ1 l1 l2
        rw [← l3] at h2
        rw [hC]; linarith
      rcases le_total (((κ X:ℕ):ℝ)/d) δ with hlow | hlow
      · have h1 := hδ2 _ (S.pos (κ X)) hlow
        have h2 := (g2 (κ X) (U X) (hlow.trans hδ1) (by linarith) u0).2 hcrit
        linarith
      rcases le_total (((κ X:ℕ):ℝ)/d) M with hup | hup
      · have hr := (hRm (κ X)).mpr ⟨hlow, hup⟩
        have h1 := S.crit hc hκ X k'
        have a1 := abs_le.mp (g1 (κ X) hr).1
        have a2 := abs_le.mp (g1 (κ X) hr).2
        have a3 := abs_le.mp (g1 k' hk').1
        have a4 := abs_le.mp (hmean τ c hc hτ (κ X) hr).2
        have a5 := abs_le.mp (hmean τ c hc hτ k' hk').2
        linarith [a1.1, a2.2, a3.2, a4.1, a5.2]
      · have h2 := g3 (κ X) (U X) (hMa.trans hup) u0 hcrit
        have : 5*(3*K^2+3*F+10)*(Λ*U X + Λ*W X) = D*Λ*U X + D*Λ*W X := by rw [hD]; ring
        rw [this] at h2
        linarith)
    rw [j2] at hpt
    change ∫ X, lo f₀ d c (κ X) X ∂sampleLaw f₀ n ≤ _ at hpt
    have q1 := mul_le_mul_of_nonneg_left hUL hD0.le
    have q2 := mul_le_mul_of_nonneg_left hWm hD0.le
    linarith
  · obtain ⟨j1, j2⟩ := int_five Zi Yi Ti Ti (s - 2*ε') (-1) (-1) (-1) 0
    have hpt := integral_mono_ae j1 ((ShortBins.hind_int h₀ hw0 hw1 hc).const_mul (d^2)) (by
      filter_upwards [hall τ c hc hτ, S.lo_su hc, hT] with X g1 g2 g3
      obtain ⟨j, hj⟩ := hindsight_attained (f := f₀) (c := c) hw0 X k₁
      have e : d^2*hindsight f₀ c X = lo f₀ d c j X := by
        rw [← hj, lo, ShortBins.los]; field_simp
      rw [e]
      have z0 := Z0 X
      have y0 := Y0 X
      have t0 := T0 X
      rcases le_total (((j:ℕ):ℝ)/d) δ with hlow | hlow
      · have h1 := hδ2 _ (S.pos j) hlow
        have h2 := S.lo_low hc hleast j X
        linarith
      rcases le_total (((j:ℕ):ℝ)/d) M with hup | hup
      · have hr := (hRm j).mpr ⟨hlow, hup⟩
        have a2 := abs_le.mp (g1 j hr).2
        have a3 := hmin j hr
        linarith [a2.1]
      · obtain ⟨l, l1, l2, l3, l4⟩ := S.list hc j X
        have h1 := g3 τ l hτ1 l1 (by rw [l2]; exact hMb.trans hup)
        rw [← l3] at h1
        have h2 := (g2 j).2.1
        have h3 : 0 ≤ (l.length:ℝ)/d/Λ/4 := by positivity
        have h4 := S.η_half
        linarith)
    rw [j2, integral_const_mul] at hpt
    linarith
  · have h1 := integral_mono ((ShortBins.hind_int h₀ hw0 hw1 hc).const_mul (d^2)) (S.lo_int hc k₁) fun X => by
      have h2 := mul_le_mul_of_nonneg_left (hindsight_le (f := f₀) (c := c) X k₁) (sq_nonneg d)
      have e : lo f₀ d c k₁ X = d^2*listLoss f₀ c k₁ X := by rw [lo, ShortBins.los]; field_simp
      rw [e]; exact h2
    rw [integral_const_mul] at h1
    exact h1.trans (hmean1 τ c hc hτ)

theorem select (h₀ : H1Density f₀) (h : Reg (ext f₀) g c₁ F K) {w : ℕ → ℝ} (hw : Dense w) :
    ∃ m₀ > 0, ∃ C : ℝ, ∀ ε > 0, ∃ ε₁ > 0, ∀ᶠ n : ℕ in atTop, ∃ s : ℝ, m₀ - ε ≤ s ∧
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c → dd w n^2*τ ≤ ε₁ →
        (∀ κ : (Fin n → ℝ) → Numbers (w n), PerfectChoice f₀ c κ →
          ∫ X, lo f₀ (dd w n) c (κ X) X ∂sampleLaw f₀ n ≤ s + ε) ∧
        s - ε ≤ dd w n^2*(∫ X, hindsight f₀ c X ∂sampleLaw f₀ n) ∧
        dd w n^2*(∫ X, hindsight f₀ c X ∂sampleLaw f₀ n) ≤ C := by
  obtain ⟨m, hm, C, _, _, _, _, H⟩ := select_count h₀ h hw
  refine ⟨m, hm, C, fun ε hε => ?_⟩
  obtain ⟨ε₁, h1, h2⟩ := H ε hε
  refine ⟨ε₁, h1, ?_⟩
  filter_upwards [h2] with n ⟨s, h3, _, _, _, h4⟩
  exact ⟨s, h3, fun τ c hc hτ => (h4 τ c hc hτ).2⟩

end OracleCount.ScanCount
