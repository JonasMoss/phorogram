import ShortBins.Central
import ShortBins.Above
import Mathlib.Tactic

/-! # The loss of every choice, and of hindsight -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {κ : ℝ} {w : ℕ → ℝ}

theorem Good.unit_zero (h : Good f) (hr : InRange κ w) : Tendsto (rr f w) atTop (𝓝 0) := by
  have hbt : Tendsto (bb f w) atTop atTop := hr.best_top h.cst
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hbt)

theorem rel_adv {n : ℕ} {v r : ℝ} (hR : 0 < r) (c : ∀ k : Numbers v, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (k : Numbers v) (X : Fin n → ℝ) : adv f (c k) X = -(r*rel f r c k X) := by
  unfold adv minus rel; field_simp; ring

/-- **A choice with more bins.** -/
theorem outer (h : Good f) (hr : InRange κ w) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) : ∃ ε > 0,
    ∀ᶠ n : ℕ in atTop, ∃ T : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ T X) ∧ Integrable T (sampleLaw f n) ∧
      ∫ X, T X ∂sampleLaw f n ≤ σ ∧
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : (Fin n → ℝ) → Numbers (w n)),
        Fits (w n) τ c → τ ≤ ε*rr f w n → PerfectChoice f c K → ∀ᵐ X ∂sampleLaw f n,
          δ*uu w n ≤ ((K X:ℕ):ℝ) → los f (rr f w n) c (K X) X ≤ T X := by
  have hS := sq2_nonneg f
  obtain ⟨a, ha, hall⟩ := all_scores h hr hδ
  obtain ⟨A, hA⟩ : ∃ A, A = 15 + 16*sq2 f/a := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨γ, hγ, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ (2*A+10)*γ ≤ σ/2 := ⟨σ/2/(2*A+10), by positivity, by field_simp; rfl⟩
  obtain ⟨ε, hε, hp⟩ := pick h hr hγ
  refine ⟨min ε 1, by positivity, ?_⟩
  filter_upwards [hall γ hγ, top_scores h hr (A := 2*sq2 f) (by positivity) hγ, hp, exc_ge h hr one_pos,
    fits_known h hr (show 0 < σ/2 by positivity), hr.w_pos, h.scale hr,
    (h.unit_zero hr).eventually (gt_mem_nhds (show 0 < min (1/2) (a/32) by positivity))]
    with n ⟨W, W0, Wi, Wm, hW⟩ ⟨P, P0, Qi, Pm, hP⟩ ⟨T, T0, Ti, Tm, hT⟩ hex ⟨Y, Y0, Yi, Ym, _, Yk⟩ hw ⟨hB, hR⟩ hsm
  have := sampleLaw_prob h.h1 n
  have r1 : rr f w n < 1/2 := hsm.trans_le (min_le_left _ _)
  have r2 : rr f w n < a/32 := hsm.trans_le (min_le_right _ _)
  set r := rr f w n
  obtain ⟨i1, i2⟩ := int_aff Wi Qi 0 (A/r) (1/r)
  obtain ⟨j1, j2⟩ := int_aff Ti Yi 0 (A+9) 1
  refine ⟨_, fun X => ?_, i1.add j1, ?_, fun τ c K hc hτ hK => ?_⟩
  · have := W0 X; have := P0 X; have := T0 X; have := Y0 X
    simp only [Pi.add_apply]; positivity
  · simp only [Pi.add_apply]
    rw [integral_add i1 j1, i2, j2]
    have a1 : A/r*∫ X, W X ∂sampleLaw f n ≤ A*γ := by
      calc _ ≤ A/r*(γ*r) := by gcongr
        _ = _ := by field_simp
    have a2 : 1/r*∫ X, P X ∂sampleLaw f n ≤ γ := by
      calc _ ≤ 1/r*(γ*r) := by gcongr
        _ = _ := by field_simp
    have a3 : (A+9)*∫ X, T X ∂sampleLaw f n ≤ (A+9)*γ := by gcongr
    linarith
  · have hτ1 : τ ≤ ε*r := hτ.trans (by gcongr; exact min_le_left _ _)
    have hτ2 : τ ≤ r := hτ.trans (by nlinarith [min_le_right ε 1])
    filter_upwards [hT τ c K hc hτ1 hK, Yk τ c hc] with X g1 g2 hKX
    have g3 := (g2 (K X)).loss_le.1
    have g4 := (hex τ c hc (K X)).2
    have hmean : ∫ X', adv f (c (K X)) X' ∂sampleLaw f n = -(r*∫ X', rel f r c (K X) X' ∂sampleLaw f n) := by
      simp only [rel_adv hR c (K X)]
      rw [integral_neg, integral_const_mul]
    have hadv := rel_adv (f := f) hR c (K X) X
    have hsel : 2*(∫ X', adv f (c (K X)) X' ∂sampleLaw f n) - 2*r - r*T X ≤ adv f (c (K X)) X := by
      rw [hmean, hadv]
      have : r*(rel f r c (K X) X + (-(2*∫ X', rel f r c (K X) X' ∂sampleLaw f n) - 1)) ≤ r*(1 + T X) :=
        mul_le_mul_of_nonneg_left (by linarith) hR.le
      linarith
    have hW0 := W0 X; have hP0 := P0 X; have hT0 := T0 X; have hY0 := Y0 X
    have hrT : 0 ≤ r*T X := by positivity
    have goal1 : los f r c (K X) X ≤ (2*sq2 f + adv f (c (K X)) X)/r + Y X := by
      rw [hadv]
      have : (2*sq2 f + -(r*rel f r c (K X) X))/r = 2*(sq2 f/r) - rel f r c (K X) X := by field_simp; ring
      rw [this]; exact g3
    refine goal1.trans ?_
    have hAT : 0 ≤ A/r*W X := by positivity
    have hPr : 0 ≤ 1/r*P X := by positivity
    simp only [Pi.add_apply]
    rcases le_or_gt (2*(((K X:ℕ):ℝ)*w n)) 1 with hk | hk
    · obtain ⟨m1, m2⟩ := hW (K X) τ (c (K X)) (K X).2.1 (hc.meas _) (hc.near _) hKX hk
      have m3 := m2 X
      set q := ∫ X', adv f (c (K X)) X' ∂sampleLaw f n + τ with hq
      have q1 : q ≤ 8*(W X + r*T X) := by linarith
      have q2 : 2*sq2 f ≤ 16*sq2 f/a*(W X + r*T X) := by
        have : sq2 f*a ≤ sq2 f*(8*(W X + r*T X)) := by gcongr; exact m1.trans q1
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
      have q3 : (2*sq2 f + adv f (c (K X)) X)/r ≤ A*(W X + r*T X)/r :=
        div_le_div_of_nonneg_right (by rw [hA]; linarith) hR.le
      have q4 : A*(W X + r*T X)/r = A/r*W X + A*T X := by field_simp
      linarith
    · have m1 := hP (K X) τ (c (K X)) (hc.meas _) (hc.near _) (by linarith) (K X).2.2 hk X (r*T X) hrT
        (by linarith)
      have q3 : (2*sq2 f + adv f (c (K X)) X)/r ≤ (P X + 9*(r*T X))/r :=
        div_le_div_of_nonneg_right (by linarith) hR.le
      have q4 : (P X + 9*(r*T X))/r = 1/r*P X + 9*T X := by field_simp
      have : 0 ≤ A*T X := by positivity
      linarith

/-- **Every fit loses at least one unit, up to small terms.** -/
theorem hind_low (h : Good f) (hr : InRange κ w) {σ : ℝ} (hσ : 0 < σ) : ∃ ε > 0,
    ∀ᶠ n : ℕ in atTop, ∃ T : (Fin n → ℝ) → ℝ, Integrable T (sampleLaw f n) ∧
      ∫ X, T X ∂sampleLaw f n ≤ σ ∧
      ∀ (τ : ℝ) (c : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ c →
        τ ≤ ε*rr f w n → ∀ᵐ X ∂sampleLaw f n, ∀ k, 1 - T X ≤ los f (rr f w n) c k X := by
  have hS := sq2_nonneg f
  obtain ⟨c₀, hc₀, F, hF, hFb⟩ := h.bounds
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ 4*θ ≤ σ/3 :=
    ⟨min (1/4) (σ/12), by positivity, min_le_left _ _, by linarith [min_le_right (1/4) (σ/12)]⟩
  obtain ⟨γ, hγ, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ ((4+1/θ)*13+5)*γ ≤ σ/3 :=
    ⟨σ/3/((4+1/θ)*13+5), by positivity, by field_simp; rfl⟩
  have hbt : Tendsto (bb f w) atTop atTop := hr.best_top h.cst
  have t1 := hr.nw.const_mul (2*(3+sq2 f))
  have t2 := hr.nw.const_mul (4*F)
  rw [mul_zero] at t1 t2
  refine ⟨min (γ/4) 1, by positivity, ?_⟩
  filter_upwards [near_rel h hr hγ, fits_known h hr hγ, hr.w_pos, h.scale hr,
    hbt.eventually_ge_atTop (max 2 (1/γ)), (h.unit_zero hr).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    t1.eventually (gt_mem_nhds one_pos), t2.eventually (gt_mem_nhds (show 0 < σ/3 by positivity)),
    hr.nw.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)), eventually_ge_atTop 1]
    with n ⟨Z, Z0, Zi, Zm, Zl⟩ ⟨Y, Y0, Yi, Ym, _, Yk⟩ hw ⟨hB, hR⟩ hbig hr1 hq hFw hnw hn
  have := sampleLaw_prob h.h1 n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw1 : w n ≤ n*w n := le_mul_of_one_le_left hw.le hn1
  have hnw0 : 0 < n*w n := by positivity
  obtain ⟨V0, Vi, Vm⟩ := tail2_facts (n := n) h.h1 (fun x hx => (hFb x hx).2) hn hw (by linarith)
  set b := bb f w n
  set r := rr f w n
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hbig
  have hb3 : 1/b ≤ γ := by
    have := (le_max_right _ _).trans hbig
    rw [div_le_iff₀ hγ] at this
    rw [div_le_iff₀ hB]; linarith
  have hA : 0 < 4+1/θ := by positivity
  obtain ⟨i1, i2⟩ := int_aff Zi Yi (4*θ + (4+1/θ)*(9*γ) + 3*γ) (4+1/θ) ((4+1/θ)*3+1)
  refine ⟨_, i1.add (Vi.const_mul 2), ?_, fun τ c hc hτ => ?_⟩
  · simp only [Pi.add_apply]
    rw [integral_add i1 (Vi.const_mul 2), i2, integral_const_mul]
    have a1 := mul_le_mul_of_nonneg_left Zm hA.le
    have a2 := mul_le_mul_of_nonneg_left Ym (show 0 ≤ (4+1/θ)*3+1 by positivity)
    have a3 : 2*(F*(2*w n)) ≤ σ/3 := by nlinarith
    linarith
  · have hτ1 : τ ≤ γ/4*r := hτ.trans (by gcongr; exact min_le_left _ _)
    have hτ2 : τ ≤ r := hτ.trans (by nlinarith [min_le_right (γ/4) 1])
    have hτ3 : τ/r ≤ γ/4 := by rw [div_le_iff₀ hR]; exact hτ1
    filter_upwards [Zl τ c hc hτ1, Yk τ c hc] with X g1 g2 k
    have hZ := Z0 X; have hY := Y0 X; have hV := V0 X
    have hAZ : Z X ≤ (4+1/θ)*Z X := by
      refine le_mul_of_one_le_left hZ ?_
      have : 0 ≤ 1/θ := by positivity
      linarith
    have hAγ : 0 ≤ (4+1/θ)*(9*γ) := by positivity
    have hAY : 0 ≤ (4+1/θ)*3*Y X := by positivity
    simp only [Pi.add_apply]
    have g3 := (g2 k).loss_le.2
    rcases lt_or_ge (((k:ℕ):ℝ)/b) 2 with hx | hx
    · obtain ⟨y, N, B, C, f1, f2, f3, -, -⟩ := g2 k
      have h1 := hindsight_small f1 hθ hθ1 hZ fun a => g1 k a hx
      have h2 : (4+1/θ)*(Z X + 3*(γ*(((k:ℕ):ℝ)/b+1)+Y X)) ≤ (4+1/θ)*(Z X + 9*γ + 3*Y X) := by
        refine mul_le_mul_of_nonneg_left ?_ hA.le
        nlinarith
      rw [f2]; linarith
    · rcases le_or_gt (2*(((k:ℕ):ℝ)*w n)) 1 with hk | hk
      · -- compare with just under twice the best number
        have c1 := Nat.le_ceil (2*b)
        have c2 := Nat.ceil_lt_add_one (show 0 ≤ 2*b by positivity)
        have c3 : 4 ≤ ⌈2*b⌉₊ := by
          have : (4:ℝ) ≤ ⌈2*b⌉₊ := by linarith
          exact_mod_cast this
        rw [le_div_iff₀ hB] at hx
        have c4 : ⌈2*b⌉₊ ≤ (k:ℕ) := Nat.ceil_le.mpr hx
        have c5 : ((⌈2*b⌉₊-1:ℕ):ℝ) = ⌈2*b⌉₊ - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hle : ((⌈2*b⌉₊-1:ℕ):ℝ)*w n ≤ 1 := by
          have : ((⌈2*b⌉₊-1:ℕ):ℝ) ≤ (k:ℕ) := by exact_mod_cast (show ⌈2*b⌉₊-1 ≤ (k:ℕ) by omega)
          have := mul_le_mul_of_nonneg_right this hw.le
          have : 0 ≤ ((k:ℕ):ℝ)*w n := by positivity
          linarith
        let j : Numbers (w n) := ⟨⌈2*b⌉₊-1, by omega, hle⟩
        have d1 : ((j:ℕ):ℝ)/b < 2 := by rw [div_lt_iff₀ hB]; change ((⌈2*b⌉₊-1:ℕ):ℝ) < _; rw [c5]; linarith
        have d2 : 2 - 1/b ≤ ((j:ℕ):ℝ)/b := by
          have e : 2 - 1/b = (2*b-1)/b := by field_simp
          rw [e]; refine div_le_div_of_nonneg_right ?_ hB.le
          change _ ≤ ((⌈2*b⌉₊-1:ℕ):ℝ); rw [c5]; linarith
        have d3 : 1 ≤ ((j:ℕ):ℝ)/b := by
          have : 1/b ≤ 1 := by rw [div_le_one hB]; linarith
          linarith
        have h1 := g1 j d3 d1
        obtain ⟨l, l1, l2, l3⟩ := of_cuts (hc.near j X).wide
        have h2 := grow hw (hc.near k X) (show (j:ℕ) ≤ k by change ⌈2*b⌉₊-1 ≤ _; omega) hk l1 l2
        rw [← l3, ← gain_cuts ((hc.near j X).wide.cuts hw)] at h2
        have h3 : rel f r c k X ≤ rel f r c j X + τ/r := by
          unfold rel; rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hR.le
        linarith
      · have hk2 : 2*n+2 ≤ (k:ℕ) := by
          have : (2*n+2:ℝ) ≤ (k:ℕ) := by
            by_contra hcc
            push Not at hcc
            have : ((k:ℕ):ℝ)*w n ≤ (2*n+2)*w n := by gcongr
            nlinarith
          exact_mod_cast this
        have h1 := many_ge hn hw (hc.near k X) hk2 k.2.2
        rcases le_or_gt (tail2 (w n) X) (1/2) with ht | ht
        · have h2 : 2*(3+sq2 f) ≤ 1/(n*w n) := by rw [le_div_iff₀ hnw0]; linarith
          have h3 : 1/(n*w n)*(1/2) ≤ 1/(n*w n)*(1 - tail2 (w n) X) := by gcongr; linarith
          have h4 : 1 ≤ -rel f r c k X := by
            unfold rel; rw [← neg_div, le_div_iff₀ hR]; linarith
          linarith
        · have := los_nonneg h.h1 hw hR hc k X
          linarith

end OracleCount.ShortBins
