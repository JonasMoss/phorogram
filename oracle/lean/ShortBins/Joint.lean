import ShortBins.Mid
import Mathlib.Tactic

/-! # One variable controls all scores between a multiple of u and 1/(2w) -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {κ : ℝ} {w : ℕ → ℝ}

/-- The variance of the best score is of order 1/u times its mean. -/
theorem var_low (h : Good f) (hr : InRange κ w) : ∃ B > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (k : ℕ) (d : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable d → (∀ X, NearBest (w n) (1/n^2) X (d X)) →
      variance (minus d) (sampleLaw f n) ≤ B/uu w n*(1 + ∫ X, minus d X ∂sampleLaw f n) := by
  have hD := h.h1.dens
  obtain ⟨c₀, hc₀, F, hF, hb⟩ := h.bounds
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx => by rw [ext_eq hx]; exact (hb x hx).2
  obtain ⟨t₀, ht₀, hcalm⟩ := hr.calm hD hF hF' (ε := 1/2) (by norm_num)
  have ht : (2:ℝ) ≤ t₀ := by exact_mod_cast ht₀
  refine ⟨10+16*t₀, by positivity, ?_⟩
  filter_upwards [hcalm, hr.w_pos, hr.u_one, hr.beta_pos, hr.w_beta.eventually (gt_mem_nhds one_pos),
    hr.nw.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0]
    with n ⟨E, hE, hcal, hP⟩ hw hu hβ hwβ hnw hn k d hdm hd
  rw [law_eq h.h1] at hP
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu0 : 0 < uu w n := by linarith
  have hv := gain_var (f := ext f) (H := 2*t₀/(n*w n)) hD hw hn (by positivity) hdm hd (by positivity) hE
    fun X hX a b ha hab hb1 => by
      have h1 := pts_wide hw (hcal X hX) (by
        have h4 : (4:ℝ) ≤ t₀^2 := by nlinarith
        have := mul_le_mul_of_nonneg_right h4 hw.le
        linarith) (by positivity)
        (by rw [div_lt_one hβ] at hwβ; exact hwβ.le) ha hab hb1
      have hab' : 0 < b - a := by linarith
      rw [mass_pts, div_div, div_le_iff₀ (by positivity)]
      refine h1.trans_eq ?_
      field_simp
  rw [law_eq h.h1] at hv
  have hq : 0 ≤ ∫ X, minus d X ∂sampleLaw f n := integral_nonneg fun X => (gain_le hw (hd X).wide X).1
  set q := ∫ X, minus d X ∂sampleLaw f n
  refine hv.trans ?_
  have hun : uu w n ≤ n := by unfold uu; nlinarith
  have e1 : 1/(n:ℝ) ≤ 1/uu w n := one_div_le_one_div_of_le hu0 hun
  have e2 : 2*(n:ℝ)*(1/(n:ℝ)^2)^2 ≤ 2*(1/uu w n) := by
    have : 2*(n:ℝ)*(1/(n:ℝ)^2)^2 = 2*(1/n)*(1/n^2) := by field_simp
    have h3 : 1/(n:ℝ)^2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hn1
    rw [this]
    calc _ ≤ 2*(1/(n:ℝ))*1 := by gcongr
      _ ≤ _ := by linarith
  have e3 : 8/(n:ℝ)*(2*t₀/(n*w n)*q) = 16*t₀/uu w n*q := by unfold uu; field_simp; ring
  have e4 : 8/(n:ℝ)*(1/w n^2*(sampleLaw f n).real E) ≤ 8*(1/uu w n) := by
    have h3 : 1/w n ≤ n^2 := by rw [div_le_iff₀ hw]; exact hu
    have h4 : 1/w n^2*(sampleLaw f n).real E ≤ 1 := by
      calc _ = (1/w n)^2*(sampleLaw f n).real E := by ring
        _ ≤ ((n:ℝ)^2)^2*(1/n^9) := by gcongr
        _ = 1/n^5 := by field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hn1
    calc _ ≤ 8/(n:ℝ)*1 := by gcongr
      _ = 8*(1/n) := by ring
      _ ≤ _ := by linarith
  rw [mul_add, e3]
  have e5 : (10+16*t₀)/uu w n*(1+q) = 2*(1/uu w n) + 8*(1/uu w n) + 16*t₀/uu w n*q +
      (16*t₀/uu w n + 10/uu w n*q) := by ring
  have : 0 ≤ 16*t₀/uu w n + 10/uu w n*q := by positivity
  rw [e5]; linarith

/-- Minus the score, less the integral of f². -/
def adv (f : ℝ → ℝ) {n k : ℕ} (d : (Fin n → ℝ) → Fin (k+1) → ℝ) (X : Fin n → ℝ) : ℝ := minus d X - sq2 f

theorem adv_int {n k : ℕ} {v σ : ℝ} (h : H1Density f) (hv : 0 < v) {d : (Fin n → ℝ) → Fin (k+1) → ℝ}
    (hdm : Measurable d) (hd : ∀ X, NearBest v σ X (d X)) : MemLp (minus d) 2 (sampleLaw f n) ∧
      Integrable (minus d) (sampleLaw f n) ∧ Integrable (adv f d) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  have hb (X) : ‖minus d X‖ ≤ 1/v := by
    have hb : 0 ≤ minus d X ∧ minus d X ≤ 1/v := gain_le hv (hd X).wide X
    rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hi : Integrable (minus d) (sampleLaw f n) :=
    Integrable.of_bound (minus_meas hv hdm hd).aestronglyMeasurable (1/v) (ae_of_all _ hb)
  exact ⟨MemLp.of_bound (minus_meas hv hdm hd).aestronglyMeasurable (1/v) (ae_of_all _ hb), hi,
    hi.sub (integrable_const _)⟩

theorem many_levels {a : ℝ} (ha : 0 < a) : ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∃ I : ℕ,
    (n:ℝ)^2 ≤ a*(3/2)^I ∧ (I:ℝ)+1 ≤ K*Real.log n + 2 := by
  have hl : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  refine ⟨3/Real.log (3/2), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/a), eventually_gt_atTop 0] with n h1 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ 3/Real.log (3/2)*Real.log n := mul_nonneg (by positivity) (Real.log_natCast_nonneg n)
  refine ⟨⌈3/Real.log (3/2)*Real.log n⌉₊, ?_, by linarith [Nat.ceil_lt_add_one h0]⟩
  have h2 : (n:ℝ)^3 ≤ (3/2:ℝ)^⌈3/Real.log (3/2)*Real.log n⌉₊ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← div_le_iff₀ hl]
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  rw [div_le_iff₀ ha] at h1
  calc (n:ℝ)^2 ≤ (n*a)*n^2 := le_mul_of_one_le_left (by positivity) h1
    _ = a*n^3 := by ring
    _ ≤ _ := by gcongr

/-- All scores at once, at one sample size. -/
theorem scores_at {n : ℕ} {v σ a b L : ℝ} {I : ℕ} (h : H1Density f) (hw : 0 < v) (hσ : 0 < σ)
    (ha : 0 < a) (hb : 0 ≤ b) (hI : 1/v ≤ a*(3/2)^I)
    (hlow : ∀ (k : ℕ) (d : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable d → (∀ X, NearBest v σ X (d X)) →
      L ≤ k → 2*(k*v) ≤ 1 → a ≤ ∫ X, adv f d X ∂sampleLaw f n)
    (hvar : ∀ (k : ℕ) (d : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable d → (∀ X, NearBest v σ X (d X)) →
      a ≤ ∫ X, adv f d X ∂sampleLaw f n →
      variance (adv f d) (sampleLaw f n) ≤ b*∫ X, adv f d X ∂sampleLaw f n) :
    ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧ Integrable W (sampleLaw f n) ∧
      ∫ X, W X ∂sampleLaw f n ≤ 3/2*((I+1)*b) + 2*σ ∧
      ∀ (k : ℕ) (τ : ℝ) (e : (Fin n → ℝ) → Fin (k+1) → ℝ), 0 < k → Measurable e → (∀ X, NearBest v τ X (e X)) →
        L ≤ k → 2*(k*v) ≤ 1 → a ≤ ∫ X, adv f e X ∂sampleLaw f n + τ ∧
          ∀ X, adv f e X ≤ 7/4*(∫ X, adv f e X ∂sampleLaw f n + τ) + W X := by
  have := sampleLaw_prob h n
  have hex : ∀ k : ℕ, ∃ d : (Fin n → ℝ) → Fin (k+1) → ℝ, 0 < k ∧ k*v ≤ 1 →
      Measurable d ∧ ∀ X, NearBest v σ X (d X) := fun k => by
    by_cases hk : 0 < k ∧ k*v ≤ 1
    · obtain ⟨d, h1, h2⟩ := exists_nearBest n hw hk.1 hk.2 hσ
      exact ⟨d, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hk⟩
  choose d hd using hex
  obtain ⟨S, hSm⟩ : ∃ S : Finset ℕ, ∀ k, k ∈ S ↔ 0 < k ∧ 2*(k*v) ≤ 1 ∧ L ≤ k := by
    classical
    refine ⟨(Finset.Icc 1 ⌊1/(2*v)⌋₊).filter fun k : ℕ => L ≤ k, fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (show 0 ≤ 1/(2*v) by positivity),
      le_div_iff₀ (show 0 < 2*v by positivity), and_assoc]
    rw [show (k:ℝ)*(2*v) = 2*(k*v) by ring]; rfl
  have hdS {k : ℕ} (hk : k ∈ S) := hd k ⟨((hSm k).mp hk).1, by
    have := ((hSm k).mp hk).2.1
    have : 0 ≤ (k:ℝ)*v := by positivity
    linarith⟩
  have hint {k : ℕ} (hk : k ∈ S) := adv_int h hw (hdS hk).1 (hdS hk).2
  have hl {k : ℕ} (hk : k ∈ S) : a ≤ ∫ X, adv f (d k) X ∂sampleLaw f n :=
    hlow k (d k) (hdS hk).1 (hdS hk).2 ((hSm k).mp hk).2.2 ((hSm k).mp hk).2.1
  have hmono : ∀ k ∈ S, ∀ j ∈ S, k ≤ j → ∀ X, adv f (d k) X ≤ adv f (d j) X + σ := by
    intro k hk j hj hkj X
    obtain ⟨l, l1, l2, l3⟩ := of_cuts ((hdS hk).2 X).wide
    have h1 := grow hw ((hdS hj).2 X) hkj ((hSm j).mp hj).2.1 l1 l2
    rw [← l3, ← gain_cuts (((hdS hk).2 X).wide.cuts hw)] at h1
    unfold adv minus; linarith
  have htop : ∀ k ∈ S, ∫ X, adv f (d k) X ∂sampleLaw f n ≤ a*(3/2)^I := by
    intro k hk
    refine le_trans ?_ hI
    have := integral_mono (hint hk).2.2 (integrable_const (1/v)) fun X => by
      have := (gain_le hw ((hdS hk).2 X).wide X).2
      have := sq2_nonneg f
      change -score X (cutBins (d k X)) - sq2 f ≤ _; linarith
    simpa using this
  obtain ⟨W, W0, Wi, Wm, WG⟩ := levels (μ := sampleLaw f n) (S := S) (G := fun k => adv f (d k))
    (q := fun k => ∫ X, adv f (d k) X ∂sampleLaw f n) ha hb hmono
    (fun k hk => (hint hk).1.sub (memLp_const _)) (fun k hk => rfl) (fun k hk => hl hk) htop
    (fun k hk => hvar k (d k) (hdS hk).1 (hdS hk).2 (hl hk))
  refine ⟨fun X => 3/2*W X + 2*σ, fun X => by have := W0 X; positivity,
    (Wi.const_mul _).add (integrable_const _), ?_, fun k τ e hk hem he h1 h2 => ?_⟩
  · rw [integral_add (Wi.const_mul _) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    gcongr
  have hkS : k ∈ S := (hSm k).mpr ⟨hk, h2, h1⟩
  have g1 (X) : adv f e X ≤ adv f (d k) X + σ := by
    have := ((hdS hkS).2 X).best _ (he X).wide
    unfold adv minus; linarith
  have g2 (X) : adv f (d k) X ≤ adv f e X + τ := by
    have := (he X).best _ ((hdS hkS).2 X).wide
    unfold adv minus; linarith
  have hei := (adv_int h hw hem he).2.2
  have g3 : ∫ X, adv f (d k) X ∂sampleLaw f n ≤ ∫ X, adv f e X ∂sampleLaw f n + τ := by
    have := integral_mono (hint hkS).2.2 (hei.add (integrable_const τ)) g2
    simp only [Pi.add_apply] at this
    rw [integral_add hei (integrable_const _)] at this
    simpa using this
  refine ⟨(hl hkS).trans g3, fun X => ?_⟩
  have := WG k hkS X
  have := g1 X
  linarith

theorem var_adv {n k : ℕ} {v σ u a B : ℝ} (h : H1Density f) (hw : 0 < v) (hu : 0 < u) (ha : 0 < a)
    (hB : 0 < B) (hS : 0 ≤ 1 + sq2 f) {d : (Fin n → ℝ) → Fin (k+1) → ℝ} (hdm : Measurable d)
    (hd : ∀ X, NearBest v σ X (d X))
    (h1 : variance (minus d) (sampleLaw f n) ≤ B/u*(1 + ∫ X, minus d X ∂sampleLaw f n))
    (h3 : a ≤ ∫ X, adv f d X ∂sampleLaw f n) : variance (adv f d) (sampleLaw f n) ≤
      B*((1+sq2 f)/a+1)/u*∫ X, adv f d X ∂sampleLaw f n := by
  have := sampleLaw_prob h n
  have hint := adv_int h hw hdm hd
  have h2 : variance (adv f d) (sampleLaw f n) = variance (minus d) (sampleLaw f n) :=
    variance_sub_const hint.1.aestronglyMeasurable _
  have h4 : ∫ X, adv f d X ∂sampleLaw f n = ∫ X, minus d X ∂sampleLaw f n - sq2 f := by
    unfold adv; rw [integral_sub hint.2.1 (integrable_const _)]; simp
  rw [h2]
  generalize ∫ X, adv f d X ∂sampleLaw f n = q at h3 h4 ⊢
  have h5 : ∫ X, minus d X ∂sampleLaw f n = q + sq2 f := by linarith
  rw [h5] at h1
  refine h1.trans ?_
  have h6 : 1 + (q + sq2 f) ≤ ((1+sq2 f)/a+1)*q := by
    have : 1+sq2 f ≤ (1+sq2 f)/a*q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; gcongr
    linarith
  calc _ ≤ B/u*(((1+sq2 f)/a+1)*q) := by gcongr
    _ = _ := by ring

/-- **All scores at once.** -/
theorem all_scores (h : Good f) (hr : InRange κ w) {δ : ℝ} (hδ : 0 < δ) : ∃ a > 0, ∀ η > 0,
    ∀ᶠ n : ℕ in atTop, ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧ Integrable W (sampleLaw f n) ∧
      ∫ X, W X ∂sampleLaw f n ≤ η*rr f w n ∧
      ∀ (k : ℕ) (τ : ℝ) (e : (Fin n → ℝ) → Fin (k+1) → ℝ), 0 < k → Measurable e → (∀ X, NearBest (w n) τ X (e X)) →
        δ*uu w n ≤ k → 2*(k*w n) ≤ 1 → a ≤ ∫ X, adv f e X ∂sampleLaw f n + τ ∧
          ∀ X, adv f e X ≤ 7/4*(∫ X, adv f e X ∂sampleLaw f n + τ) + W X := by
  obtain ⟨a, ha, hmean⟩ := mean_low h hr hδ
  obtain ⟨B, hB, hvar⟩ := var_low h hr
  obtain ⟨K, hK, hlev⟩ := many_levels ha
  have hS := sq2_nonneg f
  obtain ⟨B', hB'⟩ : ∃ B', B' = B*((1+sq2 f)/a+1) := ⟨_, rfl⟩
  have hB0 : 0 < B' := by rw [hB']; positivity
  refine ⟨a, ha, fun η hη => ?_⟩
  have l1 := (log_small hr h K 2 hK.le (by norm_num)).const_mul (3/2*B')
  have l2 := (hr.tiny h).const_mul 2
  have l3 := l1.add l2
  rw [mul_zero, mul_zero, add_zero] at l3
  filter_upwards [hmean, hvar, hlev, l3.eventually (gt_mem_nhds hη), hr.w_pos, hr.u_one, h.scale hr,
    eventually_gt_atTop 0] with n hmean hvar ⟨I, hI, hI2⟩ hsm hw hu ⟨hb, hR⟩ hn
  have := sampleLaw_prob h.h1 n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 < uu w n := by linarith
  have h2 : 1/w n ≤ n^2 := by rw [div_le_iff₀ hw]; exact hu
  obtain ⟨W, W0, Wi, Wm, WG⟩ := scores_at (n := n) (σ := 1/(n:ℝ)^2) (b := B'/uu w n) h.h1 hw
    (by positivity) ha (by positivity) (h2.trans hI) hmean (fun k d hdm hd h3 => by
      rw [hB']
      exact var_adv h.h1 hw hu0 ha hB (by positivity) hdm hd (hvar k d hdm hd) h3)
  refine ⟨W, W0, Wi, Wm.trans ?_, WG⟩
  have e1 : 3/2*B'*((K*Real.log n + 2)*(1/uu w n)/rr f w n) + 2*(1/(n:ℝ)^2/rr f w n) =
      (3/2*((K*Real.log n+2)*(B'/uu w n)) + 2*(1/(n:ℝ)^2))/rr f w n := by ring
  rw [e1, div_lt_iff₀ hR] at hsm
  refine le_trans ?_ hsm.le
  gcongr

end OracleCount.ShortBins
