import OneFraction.Mean
import OneFraction.Loss
import PricedTree.Numbers
import Mathlib.Tactic

/-! # The usual rate above the critical price -/
open Real MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal PricedTree

variable {f g : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {η m M : ℝ}

theorem size_pos (s : Score) (hM : 0 < M) : 0 < size s M := by cases s <;> simp [size, hM]

/-- The error terms are small when all heights are close to the density. -/
theorem small_height {M ε : ℝ} (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧ heightError a M ≤ ε := by
  have h : Tendsto (fun a : ℝ => heightError a M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => 288*max M (18/a)/a) atTop (𝓝 0) := by
      have h2 : Tendsto (fun a : ℝ => max M (18/a)) atTop (𝓝 (max M 0)) :=
        tendsto_const_nhds.max (tendsto_const_nhds.div_atTop tendsto_id)
      exact (h2.const_mul 288).div_atTop tendsto_id
    have h3 := (h1.sqrt).const_mul 6
    simpa [heightError] using h3
  obtain ⟨a, h1, h2⟩ := ((h.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
  exact ⟨a, h2, h1⟩

theorem small_up {c v p : ℝ} (h : v*c < p) : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1/8 ∧ (1+8*ω)*(1+ω)^3*c/(1-ω)*v < p := by
  have h1 : ContinuousAt (fun ω : ℝ => (1+8*ω)*(1+ω)^3*c/(1-ω)*v) 0 :=
    ((by fun_prop : ContinuousAt (fun ω : ℝ => (1+8*ω)*(1+ω)^3*c) 0).div (by fun_prop) (by norm_num)).mul
      continuousAt_const
  have h2 : (1+8*(0:ℝ))*(1+0)^3*c/(1-0)*v < p := by norm_num; linarith
  have h3 := (h1.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _).eventually_lt_const h2
  obtain ⟨ω, a, b, d⟩ := (h3.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num))).exists
  exact ⟨ω, b, d.le, a⟩

/-- **The usual rate above the critical price.** Every bin has one prescribed cut, at the share F l r
of its width. The price per bin is above `critical` for likelihood and above `critical` times an upper
bound of the density for least squares. Then the best tree, and the best pruning of a fully grown tree,
have mean loss at most C n^(-2/3), if n w_n / log n → ∞ and n^(1/3) w_n → 0. -/
theorem above (s : Score) (hf : H1Density f) (hm0 : 0 < m) (hm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hF : Away F η) {price : ℝ} (hp : critical*size s M < price) :
    ∃ C : ℝ, ∀ w : ℕ → ℝ, Tendsto (fun n : ℕ => n*w n/log n) atTop atTop →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins, Fits s price (w n) (fun _ => one F) fit →
        ∫⁻ X, ENNReal.ofReal (histLoss f X (fit X)) ∂GeneralPilot.sampleLaw f n ≤ ENNReal.ofReal (C*(n:ℝ)^(-(2/3):ℝ)) := by
  have hprob := hf.prob
  have η0 := hF.pos
  have η1 : η ≤ 1/2 := by linarith [hF.low 0 0, hF.high 0 0]
  have hmM : m ≤ M := (hm 0 (by simp)).trans (hM 0 (by simp))
  have M0 : 0 < M := hm0.trans_le hmM
  set c := size s M
  have c0 : 0 < c := size_pos s M0
  -- a price between the critical one and the given one
  obtain ⟨v, v1, v2⟩ := _root_.exists_between ((lt_div_iff₀ c0).2 hp)
  rw [lt_div_iff₀ c0] at v2
  have hv : Bounded v := (bounded_critical ⟨_, Grid.up_bounded⟩ v).2 v1.le
  have v0 : 0 ≤ v-1 := (mean_nonneg v 0).trans ((bounded_iff v).1 hv 0)
  -- the constants
  obtain ⟨ω, hω0, hω, hωv⟩ := small_up v2
  obtain ⟨κ, N₀, hκ, hN₀, hcut⟩ := cut_up (η := η*m/M) (δ := ω) (by positivity) hω0 (by linarith)
  set ε := min (ω*m/16) (κ*m/6)
  obtain ⟨a, ha, hθ⟩ := small_height (M := M) (show 0 < ε by positivity)
  obtain ⟨K, hK, hnoise⟩ := sample_noise ha M0
  set D := ext f
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  set S := slopeEnergy g
  have hS : 0 ≤ S := slopeEnergy_nonneg g
  have hDm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ D x := fun x hx => by simp only [D]; rw [ext_eq hx]; exact hm x hx
  have hDM : ∀ x ∈ Icc (0:ℝ) 1, D x ≤ M := fun x hx => by simp only [D]; rw [ext_eq hx]; exact hM x hx
  set A := (1+8*ω)*(1+ω)^3*c/(1-ω)
  have hω1 : 0 < 1-ω := by linarith
  have A0 : 0 ≤ A := by positivity
  set B := biasC m ω
  have B0 : 0 ≤ B := by simp only [B, biasC]; positivity
  set q := price-A*v
  have q0 : 0 < q := sub_pos.2 hωv
  have cr : 1 ≤ critical := by linarith [critical_bounds.1]
  have p0 : 0 ≤ price := by nlinarith
  obtain ⟨C₁, hC₁, hloss⟩ := loss_card (K := K) (price := price) s η0 η1 ha hK.le hm0 M0 hf ⟨hM, fun _ => hm⟩ p0
  set C₂ := 2*M^2+2/a
  have hC₂ : 0 ≤ C₂ := by positivity
  set G₁ := C₁*(1+1/η+(B*S+1)/q)
  set G₂ := C₁*A/q
  have hG₁ : 0 ≤ G₁ := by positivity
  have hG₂ : 0 ≤ G₂ := by positivity
  refine ⟨G₁+G₂*((v-1)/η)+C₂, fun w hw1 hw2 => ?_⟩
  have hS2 : Tendsto (fun n : ℕ => 1/(n:ℝ)^(1/3:ℝ)*S*16^2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    simpa using (h1.mul_const S).mul_const (16^2)
  have hlog : Tendsto (fun n : ℕ => a*log (n:ℝ)*(m/2)) atTop atTop :=
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha).atTop_mul_const (by positivity)
  filter_upwards [hnoise D g hf.dens hDM, scale_facts a, hloss, hw1.eventually_ge_atTop a, hw2.eventually_le_const η0,
    hS2.eventually_le_const (show 0 < (ω*m)^2 by positivity), hlog.eventually_ge_atTop (N₀:ℝ)]
    with n ⟨Bad, hBad, hBadp, hcalm⟩ ⟨hn3, hL, hT, hLT, hT3, hsτ⟩ hloss hwn hwη hSn hNn fit hfit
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
  set tot := fun X : Fin n → ℝ => total F (1/T) (fun x y => best F (payUp D F ω κ N₀) v J x y (seen F X J x y)) k 0 1
  obtain ⟨tot_i, tot_m⟩ := total_mean (n := n) (δ := ω) (κ := κ) (N₀ := N₀) hf.dens hm0 hDm hDM hF hcut hv hτ hτ1 J k
  rw [hf.law_ext] at tot_i tot_m
  change Integrable tot (GeneralPilot.sampleLaw f n) at tot_i
  change ∫ X, tot X ∂GeneralPilot.sampleLaw f n ≤ _ at tot_m
  let U : (Fin n → ℝ) → ℝ := fun X => (G₁*T + G₂*tot X) + Bad.indicator (fun _ => C₂*(n:ℝ)^2) X
  have iB : Integrable (Bad.indicator fun _ : Fin n → ℝ => C₂*(n:ℝ)^2) (GeneralPilot.sampleLaw f n) := (integrable_const _).indicator hBad
  have i1 : Integrable (fun X => G₁*T + G₂*tot X) (GeneralPilot.sampleLaw f n) := (integrable_const _).add (tot_i.const_mul G₂)
  have hU : Integrable U (GeneralPilot.sampleLaw f n) := i1.add iB
  have tot0 (X : Fin n → ℝ) : 0 ≤ tot X := total_nonneg (fun _ _ => best_nonneg _ _ _ _) k 0 1
  have hUm : ∫ X, U X ∂GeneralPilot.sampleLaw f n ≤ (G₁+G₂*((v-1)/η)+C₂)*T := by
    have e : ∫ X, U X ∂GeneralPilot.sampleLaw f n = G₁*T + G₂*∫ X, tot X ∂GeneralPilot.sampleLaw f n + (GeneralPilot.sampleLaw f n).real Bad*(C₂*(n:ℝ)^2) := by
      change ∫ X, ((G₁*T + G₂*tot X) + Bad.indicator (fun _ => C₂*(n:ℝ)^2) X) ∂GeneralPilot.sampleLaw f n = _
      rw [integral_add i1 iB, integral_add (integrable_const _) (tot_i.const_mul G₂), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_indicator_const _ hBad, smul_eq_mul]
    have h1 : (GeneralPilot.sampleLaw f n).real Bad*(C₂*(n:ℝ)^2) ≤ C₂ := by
      refine (mul_le_mul_of_nonneg_right hBadp (by positivity)).trans_eq ?_
      field_simp
    have h2 := mul_le_mul_of_nonneg_left tot_m hG₂
    have h3 : (v-1)*(1/(η*(1/T))) = (v-1)/η*T := by field_simp
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left hT hC₂
    rw [e]; linarith
  have key : ∀ᵐ X ∂GeneralPilot.sampleLaw f n, histLoss f X (fit X) ≤ U X/n := by
    filter_upwards [sample_unit hf n] with X hX
    have hb := fits_best η0 hF.one hfit X
    obtain ⟨⟨t, ht, htw, hft⟩, hbest⟩ := hb
    have hbal := ht.balanced hF.one
    have hfree := bins_free η0 hbal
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
      have hfew := few_bins (X := X) (w := w n) (v := v) (A := A) (B := B) (J := J) (k := k) (E := payUp D F ω κ N₀) s hf.dens hF A0 B0 hωv hn hX
        hτ hτ1 ht htw ⟨⟨t, ht, htw, rfl⟩, hft ▸ hbest⟩ (fun x y a1 a2 a3 a4 => by
          obtain ⟨x0, xy, y1, wxy, T0⟩ := cell _ _ a1
          obtain ⟨-, k1, -, -, T1⟩ := cell _ _ a2
          obtain ⟨-, k2, -, -, T2⟩ := cell _ _ a3
          obtain ⟨b1, -, b3, b4⟩ := good_cut (κ := κ) s hf.dens hm0 hDm hF hω0 hω x0 xy y1 hn a4
            (by have := hθ.trans (min_le_left _ _); linarith) (by have := hθ.trans (min_le_right _ _); linarith) hSn T0 T1 T2
          have UM := (avg_range hf.dens.cont hDm hDM x0 k1 (k2.le.trans y1)).2
          refine (b1 M UM).trans (add_le_add_left (le_of_eq ?_) _)
          have hN : N₀ ≤ num X (Ico x y) := by
            have h1 : a*log n ≤ n*(y-x) := by rw [div_le_iff₀ hn'] at wxy; linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ m/2 by positivity)
            exact_mod_cast hNn.trans (h2.trans b4)
          have e : payUp D F ω κ N₀ x y (num X (Ico x (cut F x y))) (num X (Ico (cut F x y) y)) =
              (1-ω)*cutSt D F X x y^2 := by
            simp only [payUp, upE, cutSt]
            rw [← num_split X k1 k2, ite_eq_left ⟨hN, b3⟩]
          rw [e]; simp only [A]; field_simp; rfl) hJ hk
      have hl := hloss (w n) hw hwη X hX hc (one F) (fun e => ⟨⟨_, rfl⟩, hF.one e⟩) (fit X) (fits_best η0 hF.one hfit X)
      refine hl.trans ?_
      have e1 : (n:ℝ)*(1/T)^2 = T := by rw [← hT3]; field_simp
      have e2 : 1/(η*(1/T)) = 1/η*T := by field_simp
      rw [e1, e2] at hfew
      change _ ≤ 1/η*T + (A*tot X + B*(T*S)+1)/q at hfew
      rw [hft]
      have h5 : (A*tot X + B*(T*S)+1)/q ≤ (A*tot X + (B*S+1)*T)/q := by
        gcongr ?_/q; linarith
      have h6 : T + ((t.bins 0 1).card:ℝ) ≤ (1+1/η+(B*S+1)/q)*T + A/q*tot X := by
        refine (add_le_add_right (hfew.trans (add_le_add_right h5 _)) T).trans (le_of_eq ?_)
        ring
      refine (mul_le_mul_of_nonneg_left h6 hC₁).trans (le_of_eq ?_)
      simp only [G₁, G₂]; ring
  refine (lintegral_mono_ae (key.mono fun X hX => ENNReal.ofReal_le_ofReal hX)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hU.div_const _) (key.mono fun X hX => (histLoss_nonneg f X _).trans hX)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_div, div_le_iff₀ hn', mul_assoc, ← rpow_add_one hn'.ne']
  norm_num at hUm ⊢
  exact hUm
end OracleCount.OneFraction
