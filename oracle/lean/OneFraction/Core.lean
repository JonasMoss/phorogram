import OneFraction.Mean
import OneFraction.Loss
import OneFraction.Whole
import Mathlib.Tactic

/-! # From single cuts to the rate of a tree

`rate_core` holds for both scores. It asks for a payment E per cut whose best total in a block has a bounded
mean, and for an extra term ρ per cut whose sum over any tree has a mean of order n^(1/3). -/
open Real MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal PricedTree

variable {f g : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {η m M : ℝ}

set_option maxHeartbeats 1000000 in
theorem rate_core (s : Score) (hf : H1Density f) (hm0 : 0 < m) (hM0 : 0 < M) (hs : Suits s m M f) (hF : Away F η)
    {price A v a P Q : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hv : A*v < price) (hp : 0 ≤ price) (hP : 0 ≤ P)
    {E : ℕ → ℝ → ℝ → ℕ → ℕ → ℝ} {ρ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ → ℝ → ℝ} {R : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hE : ∀ᶠ n : ℕ in atTop, ∀ J x y, 0 ≤ x → x < y → y ≤ 1 →
      ∫ X, best F (E n) v J x y (seen F X J x y) ∂iidLaw (densLaw (ext f)) n ≤ P)
    (hR0 : ∀ n X, 0 ≤ R n X) (hR : ∀ᶠ n : ℕ in atTop, Integrable (R n) (iidLaw (densLaw (ext f)) n) ∧
      ∫ X, R n X ∂iidLaw (densLaw (ext f)) n ≤ Q*(n:ℝ)^(1/3:ℝ))
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (t : CutTree), t.Uses (one F) 0 1 → (∀ e ∈ t.bins 0 1, a*log n/n ≤ e.2-e.1) →
      lowSum (1/(n:ℝ)^(1/3:ℝ)) (ρ n X) t 0 1 ≤ R n X)
    (hcut : ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (x y : ℝ), 0 ≤ x → x < y → y ≤ 1 → a*log n/n ≤ y-x →
      y-x ≤ 1/(n:ℝ)^(1/3:ℝ) → Tidy (ext f) X (heightError a M) x y → Tidy (ext f) X (heightError a M) x (cut F x y) →
      Tidy (ext f) X (heightError a M) (cut F x y) y → n*change (part s X) x (cut F x y) y ≤
        A*E n x y (num X (Ico x (cut F x y))) (num X (Ico (cut F x y) y)) + ρ n X x (cut F x y) y) :
    ∃ C : ℝ, ∀ w : ℕ → ℝ, Tendsto (fun n : ℕ => n*w n/log n) atTop atTop →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins, Fits s price (w n) (fun _ => one F) fit →
        ∫⁻ X, ENNReal.ofReal (histLoss f X (fit X)) ∂GeneralPilot.sampleLaw f n ≤ ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ)) := by
  have hprob := hf.prob
  have hprob' := hf.dens.prob
  have η0 := hF.pos
  have η1 : η ≤ 1/2 := by linarith [hF.low 0 0, hF.high 0 0]
  obtain ⟨K, hK, hnoise⟩ := sample_noise ha hM0
  set D := ext f
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  have hDM : ∀ x ∈ Icc (0:ℝ) 1, D x ≤ M := fun x hx => by simp only [D]; rw [ext_eq hx]; exact hs.1 x hx
  set q := price-A*v
  have q0 : 0 < q := sub_pos.2 hv
  obtain ⟨C₁, hC₁, hloss⟩ := loss_card (K := K) (price := price) s η0 η1 ha hK.le hm0 hM0 hf hs hp
  set C₂ := 2*M^2+2/a
  have hC₂ : 0 ≤ C₂ := by positivity
  set G₁ := C₁*(1+1/η+1/q)
  set G₂ := C₁*A/q
  set G₃ := C₁/q
  have hG₁ : 0 ≤ G₁ := by positivity
  have hG₂ : 0 ≤ G₂ := by positivity
  have hG₃ : 0 ≤ G₃ := by positivity
  refine ⟨G₁+G₂*(P/η)+G₃*Q+C₂, fun w hw1 hw2 => ?_⟩
  filter_upwards [hnoise D g hf.dens hDM, scale_facts a, hloss, hw1.eventually_ge_atTop a, hw2.eventually_le_const η0,
    hE, hR, hρ, hcut]
    with n ⟨Bad, hBad, hBadp, hcalm⟩ ⟨hn3, hL, hT, hLT, hT3, hsτ⟩ hloss hwn hwη hE hR hρ hcut fit hfit
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [hf.law_ext] at hBadp
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hL0 : 0 < log (n:ℝ) := by linarith
  have hw : a*log n/n ≤ w n := by
    rw [le_div_iff₀ hL0] at hwn
    rw [div_le_iff₀ hn']; linarith
  have hs0 : 0 < a*log n/n := by positivity
  have w0 : 0 < w n := hs0.trans_le hw
  have hτ : 0 < 1/T := by positivity
  have hτ1 : η*(1/T) ≤ 1 := by rw [mul_one_div, div_le_one hT0]; linarith
  set J := ⌈1/w n⌉₊
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1-η)^k ≤ 1/T := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-η by linarith)
      (show 1-η < 1 by linarith)).eventually_le_const hτ).exists
  set tot := fun X : Fin n → ℝ => total F (1/T) (fun x y => best F (E n) v J x y (seen F X J x y)) k 0 1
  have htot := total_int (F := F) (τ := 1/T) (P := iidLaw (densLaw D) n)
    (G := fun X x y => best F (E n) v J x y (seen F X J x y)) (fun l r => seen_int J l r (best F (E n) v J l r)) k 0 1
  have tot_i : Integrable tot (iidLaw (densLaw D) n) := htot.1
  have tot_m : ∫ X, tot X ∂iidLaw (densLaw D) n ≤ P/η*T := by
    refine htot.2.le.trans ?_
    have := total_le (F := F) (G := fun l r => ∫ X, best F (E n) v J l r (seen F X J l r) ∂iidLaw (densLaw D) n)
      hF hτ one_pos (by rwa [sub_zero]) hP (fun x y a c d => hE J x y a c d) k
    refine this.trans (le_of_eq ?_)
    rw [sub_zero]; field_simp
  obtain ⟨R_i, R_m⟩ := hR
  rw [hf.law_ext] at tot_i tot_m R_i R_m
  let U : (Fin n → ℝ) → ℝ := fun X => (G₁*T + G₂*tot X + G₃*R n X) + Bad.indicator (fun _ => C₂*(n:ℝ)^2) X
  have iB : Integrable (Bad.indicator fun _ : Fin n → ℝ => C₂*(n:ℝ)^2) (GeneralPilot.sampleLaw f n) := (integrable_const _).indicator hBad
  have i0 : Integrable (fun X => G₁*T + G₂*tot X) (GeneralPilot.sampleLaw f n) := (integrable_const _).add (tot_i.const_mul G₂)
  have i1 : Integrable (fun X => G₁*T + G₂*tot X + G₃*R n X) (GeneralPilot.sampleLaw f n) := i0.add (R_i.const_mul G₃)
  have hU : Integrable U (GeneralPilot.sampleLaw f n) := i1.add iB
  have tot0 (X : Fin n → ℝ) : 0 ≤ tot X := total_nonneg (fun _ _ => best_nonneg _ _ _ _) k 0 1
  have hUm : ∫ X, U X ∂GeneralPilot.sampleLaw f n ≤ (G₁+G₂*(P/η)+G₃*Q+C₂)*T := by
    have e : ∫ X, U X ∂GeneralPilot.sampleLaw f n = G₁*T + G₂*∫ X, tot X ∂GeneralPilot.sampleLaw f n +
        G₃*∫ X, R n X ∂GeneralPilot.sampleLaw f n + (GeneralPilot.sampleLaw f n).real Bad*(C₂*(n:ℝ)^2) := by
      change ∫ X, ((G₁*T + G₂*tot X + G₃*R n X) + Bad.indicator (fun _ => C₂*(n:ℝ)^2) X) ∂GeneralPilot.sampleLaw f n = _
      rw [integral_add i1 iB, integral_add i0 (R_i.const_mul G₃), integral_add (integrable_const _) (tot_i.const_mul G₂),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_indicator_const _ hBad, smul_eq_mul]
    have h1 : (GeneralPilot.sampleLaw f n).real Bad*(C₂*(n:ℝ)^2) ≤ C₂ := by
      refine (mul_le_mul_of_nonneg_right hBadp (by positivity)).trans_eq ?_
      field_simp
    have h2 := mul_le_mul_of_nonneg_left tot_m hG₂
    have h3 := mul_le_mul_of_nonneg_left R_m hG₃
    have h4 := mul_le_mul_of_nonneg_left hT hC₂
    rw [e]; linarith
  have key : ∀ᵐ X ∂GeneralPilot.sampleLaw f n, histLoss f X (fit X) ≤ U X/n := by
    filter_upwards [sample_unit hf n] with X hX
    have hb := fits_best η0 hF.one hfit X
    obtain ⟨⟨t, ht, htw, hft⟩, hbest⟩ := hb
    have hbal := ht.balanced hF.one
    have hfree := bins_free η0 hbal
    have hR0' := mul_nonneg hG₃ (hR0 n X)
    rw [le_div_iff₀' hn']
    by_cases hXB : X ∈ Bad
    · have h1 := (crude hf.dens hDM hfree hs0 (fun e he => hw.trans (htw e he)) X).1
      have h2 : 2/(a*log n/n) ≤ 2/a*n := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        have : 2/a*n*(a*log n) = 2*n*log n := by field_simp
        rw [this]; nlinarith
      have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h3 : n*(2*M^2 + 2/a*n) ≤ C₂*(n:ℝ)^2 := by
        have := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 2*M^2*n by positivity)
        simp only [C₂]; nlinarith
      have h4 : 0 ≤ G₁*T + G₂*tot X := add_nonneg (by positivity) (mul_nonneg hG₂ (tot0 X))
      simp only [U, indicator_of_mem hXB]
      rw [hft, histLoss_ise hf hfree]
      have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ 2*M^2 + 2/a*n)) hn'.le
      linarith
    · simp only [U, indicator_of_notMem hXB, add_zero]
      have hc := hcalm X hXB
      have cell := fun x y (h : Cell t 0 1 (x,y)) => calm_cell η0 hc hs0 hbal (fun e he => hw.trans (htw e he)) h
      have hJ : depth t ≤ J := by
        have h1 := wide_card hfree subset_rfl htw
        rw [← le_div_iff₀ w0] at h1
        have h2 := depth_card η0 hbal one_pos
        have h3 : ((t.bins 0 1).card:ℝ) ≤ J := h1.trans (Nat.le_ceil _)
        have : (t.bins 0 1).card ≤ J := by exact_mod_cast h3
        omega
      have hfew := few_bins (X := X) (w := w n) (v := v) (A := A) (J := J) (k := k) (E := E n) (ρ := ρ n X) s hF hA hv hn hX
        hτ hτ1 ht htw ⟨⟨t, ht, htw, rfl⟩, hft ▸ hbest⟩ (hρ X t ht fun e he => hw.trans (htw e he)) (fun x y a1 a2 a3 a4 => by
          obtain ⟨x0, xy, y1, wxy, T0⟩ := cell _ _ a1
          exact hcut X x y x0 xy y1 wxy a4 T0 (cell _ _ a2).2.2.2.2 (cell _ _ a3).2.2.2.2) hJ hk
      have hl := hloss (w n) hw hwη X hX hc (one F) (fun e => ⟨⟨_, rfl⟩, hF.one e⟩) (fit X) (fits_best η0 hF.one hfit X)
      refine hl.trans ?_
      have e2 : 1/(η*(1/T)) = 1/η*T := by field_simp
      rw [e2] at hfew
      change _ ≤ 1/η*T + (A*tot X + R n X+1)/q at hfew
      rw [hft]
      have h5 : (A*tot X + R n X + 1)/q ≤ (A*tot X + R n X + T)/q := by gcongr
      have h6 : T + ((t.bins 0 1).card:ℝ) ≤ (1+1/η+1/q)*T + A/q*tot X + 1/q*R n X := by
        refine (add_le_add_right (hfew.trans (add_le_add_right h5 _)) T).trans (le_of_eq ?_)
        ring
      refine (mul_le_mul_of_nonneg_left h6 hC₁).trans (le_of_eq ?_)
      simp only [G₁, G₂, G₃]; ring
  refine (lintegral_mono_ae (key.mono fun X hX => ENNReal.ofReal_le_ofReal hX)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hU.div_const _) (key.mono fun X hX => (histLoss_nonneg f X _).trans hX)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_div, div_le_iff₀ hn', mul_assoc, ← rpow_add_one hn'.ne']
  norm_num at hUm ⊢
  exact hUm
end OracleCount.OneFraction
