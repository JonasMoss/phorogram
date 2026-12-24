module

public import StringSlope.Point
public import SharpCount.BorelCompleted
import Mathlib.Tactic

/-! # The slope of the taut string is consistent

`string_slope_consistent`: for every density f in H¹[0,1] and the radius r n^{-1/2}, if
k/log n → ∞ and k²(log n/n)^{1/2} → 0 then ∫ (ŝ - f')² → 0 in probability. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString SharpCount SharpRisk

variable {f : ℝ → ℝ} {k : ℕ → ℕ} {M z r0 η : ℝ}

/-! ### The sizes -/

theorem log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_pow_div (j : ℕ) : Tendsto (fun n : ℕ => Real.log n ^ j / n) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := j)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem sqrt_tendsto {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => √(a n)) atTop (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h
  rwa [Real.sqrt_zero] at h1

theorem sizes_eventually (hM : 1 ≤ M) (hz : 0 ≤ z) (hr0 : 0 < r0)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop)
    (hk2 : Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0))
    {rho tau del : ℝ} (hrho : 0 < rho) (htau : 0 < tau) (htau1 : tau ≤ 1) (hdel : 0 < del) :
    ∀ᶠ n : ℕ in atTop, Sizes n (k n) M z (r0/√n) ((r0 + 80*M) * √(Real.log n / n))
      (1/Real.log n^2) (tau/k n) del rho := by
  have hC : 0 < 720*M*(1+z) := by positivity
  have t0 : Tendsto (fun n : ℕ => 1/Real.log n) atTop (𝓝 0) := by
    refine log_top.inv_tendsto_atTop.congr fun n => ?_
    simp
  have t1 : Tendsto (fun n : ℕ => 720*M*(1+z) * √(128*(Real.log n/k n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n/k n) atTop (𝓝 0) := by
      refine hk1.inv_tendsto_atTop.congr fun n => ?_
      simp
    have h2 := h1.const_mul 128
    rw [mul_zero] at h2
    have h3 := (sqrt_tendsto h2).const_mul (720*M*(1+z))
    rwa [mul_zero] at h3
  have t2 : Tendsto (fun n : ℕ => (√(M*(1/Real.log n)) + √(Real.log n^2/n))/r0) atTop (𝓝 0) := by
    have h1 := (sqrt_tendsto (by simpa using t0.const_mul M)).add (sqrt_tendsto (log_pow_div 2))
    simpa using h1.div_const r0
  have t3 : Tendsto (fun n : ℕ => √(Real.log n^9/n)) atTop (𝓝 0) := sqrt_tendsto (log_pow_div 9)
  have t2' := t2.const_mul (720*M*(1+z)*8)
  have t3' := t3.const_mul (720*M*(1+z)*8)
  have t4' := t3.const_mul (36*(r0+80*M))
  have t5' := hk2.const_mul (36*(r0+80*M)/tau^2)
  have t2'' := t2.const_mul (40*M)
  rw [mul_zero] at t2' t3' t4' t5' t2''
  have t1d := log_pow_div 1
  filter_upwards [t1.eventually_le_const hrho, t2'.eventually_le_const hrho,
    t3'.eventually_le_const hrho, t4'.eventually_le_const hrho, t5'.eventually_le_const hrho,
    t2''.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    t1d.eventually_le_const (show (0:ℝ) < 1 by norm_num), hk1.eventually_ge_atTop (81*M+3),
    t0.eventually_le_const (show 0 < min 1 del by positivity), eventually_ge_atTop 3,
    eventually_ge_atTop ⌈2*M⌉₊] with n a1 a2 a3 a4 a5 a6 a7 a8 a9 hn hnM
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hsn : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
  set L := Real.log n
  have hl : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have hL : 0 < L := by linarith
  rw [pow_one] at a7
  rw [le_div_iff₀ hL] at a8
  have hk3 : (3:ℝ) ≤ k n := by nlinarith
  have hk3' : 3 ≤ k n := by exact_mod_cast hk3
  have hk0 : (0:ℝ) < k n := by linarith
  have hKk : (k n : ℝ) ≤ (2*k n - 3 : ℕ) := by exact_mod_cast (by omega : k n ≤ 2*k n - 3)
  have hK0 : (0:ℝ) < (2*k n - 3 : ℕ) := hk0.trans_le hKk
  set q := √(L/n)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q^2 = L/n := Real.sq_sqrt (by positivity)
  have hqle : L/n ≤ q := Real.le_sqrt_of_sq_le (by
    have : 0 ≤ L/n := by positivity
    nlinarith)
  have hq9 : q*L^4 = √(L^9/n) := by
    rw [show L^9/n = (L/n)*(L^4)^2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hsq : 1/√(n:ℝ) ≤ q := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt (by gcongr)
  have hE1 : errBound n 1 ≤ 2*q := by unfold errBound; rw [one_mul]; linarith
  have hE2 : errBound n (M*(1/L^2)) = (√(M*(1/L)) + √(L^2/n))/r0 * (r0/√n) := by
    unfold errBound
    have e1 : M*(1/L^2)*(Real.log n/n) = M*(1/L)/n := by simp only [L]; field_simp
    have e2 : √(L^2/n) = L/√n := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hL.le]
    rw [e1, e2, Real.sqrt_div (by positivity)]
    have e3 : L/√n*(1/√n) = L/n := by
      rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hn0.le]
    field_simp
    have e4 : Real.log n = L := rfl
    rw [e4]
    linear_combination L * Real.sq_sqrt hn0.le
  have hε : 0 < r0/√(n:ℝ) := by positivity
  have hlam1 : 1/L^2 ≤ 1/L := by
    apply one_div_le_one_div_of_le hL; nlinarith
  refine ⟨hM, hz, hn, (Nat.le_ceil _).trans (by exact_mod_cast hnM), by omega, ?_, hε, by positivity,
    hlam1.trans (a9.trans (min_le_right _ _)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, ?_⟩
  · refine lt_of_lt_of_le ?_ hKk
    linarith
  · rw [hE2]
    calc _ = (40*M*((√(M*(1/L)) + √(L^2/n))/r0)) * (r0/√n) := by ring
      _ ≤ 1/2 * (r0/√n) := by gcongr
      _ = _ := by ring
  · have : r0/√n ≤ r0*q := by
      calc r0/√n = r0*(1/√n) := by ring
        _ ≤ _ := by gcongr
    have : 40*M*errBound n 1 ≤ 40*M*(2*q) := by gcongr
    linarith
  · refine le_trans ?_ a1
    gcongr
  · rw [hE2, ← mul_assoc, mul_div_cancel_right₀ _ hε.ne', ← mul_assoc]; exact a2
  · refine le_trans ?_ a3
    rw [← hq9]
    calc 720*M*(1+z)*(4*errBound n 1/(1/L^2)^2) = 720*M*(1+z)*4*(errBound n 1*L^4) := by field_simp
      _ ≤ 720*M*(1+z)*4*(2*q*L^4) := by gcongr
      _ = _ := by ring
  · refine le_trans (le_of_eq ?_) a4
    rw [← hq9]; field_simp
  · refine le_trans (le_of_eq ?_) a5
    field_simp
  · rw [div_le_one hk0]; linarith

/-! ### The event -/

theorem nice_rare (h : H1Density f) (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop) :
    Rare f fun n => Nice f n (k n) := by
  have hK : Tendsto (fun n : ℕ => ((2*k n - 3 : ℕ) : ℝ) / Real.log n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hk1
    filter_upwards [hk1.eventually_ge_atTop 3, eventually_ge_atTop 3] with n h1 hn
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : (3:ℝ) ≤ k n := by linarith
    have h3 : 3 ≤ k n := by exact_mod_cast h2
    gcongr
    omega
  obtain ⟨C, hC, h1⟩ : Rare f fun n X => GridErr f n X ∧ NoRun f (2*k n-3) n X :=
    (gridErr_rare h).and h (runs_rare h hK)
  refine ⟨C, hC, h1.mono fun n hn => le_trans ?_ hn⟩
  have hprob := sampleLaw_prob h n
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [sample_regular h n] with X hX hN
  change ¬ _ at hN ⊢
  exact fun h2 => hN ⟨hX.1.mem, reg_injective hX.1, h2.1, h2.2⟩

theorem nice_event (h : H1Density f) (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop) :
    Likely f fun n => Nice f n (k n) := (nice_rare h hk1).likely

/-! ### Consistency -/

theorem small_abs {g : ℝ → ℝ} (hg : MemLp g 2 unitVol) {κ : ℝ} (hκ : 0 < κ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ A : Set ℝ, MeasurableSet A → unitVol.real A ≤ δ → ∫ x in A, |g x| ∂unitVol ≤ κ := by
  have hfm : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  obtain ⟨δ, hδ, h1⟩ := small_sets hg (η := κ^2) (by positivity)
  refine ⟨min δ 1, by positivity, fun A hA hs => ?_⟩
  have h2 := h1 A hA (hs.trans (min_le_left _ _))
  have hi := hg.integrable_sq
  have h3 : ∫ x in A, |g x| ∂unitVol ≤ ∫ x in A, (g x^2/(2*κ) + κ/2) ∂unitVol := by
    refine integral_mono (hg.integrable one_le_two).abs.integrableOn
      ((hi.div_const _).add (integrable_const _)).integrableOn fun x => ?_
    have h4 := sq_abs (g x)
    dsimp only
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity), ← h4]
    nlinarith [sq_nonneg (|g x| - κ)]
  rw [integral_add (hi.div_const _).integrableOn (integrable_const _).integrableOn,
    integral_div, setIntegral_const, smul_eq_mul] at h3
  have h5 := hs.trans (min_le_right _ _)
  have h6 : (∫ x in A, g x^2 ∂unitVol)/(2*κ) ≤ κ/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  nlinarith

theorem sq_five (a b c d e : ℝ) : (a+b+c+d+e)^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d), sq_nonneg (a-e), sq_nonneg (b-c),
    sq_nonneg (b-d), sq_nonneg (b-e), sq_nonneg (c-d), sq_nonneg (c-e), sq_nonneg (d-e)]

set_option maxHeartbeats 1600000 in
/-- For large n the error is small for every sample in the event. -/
theorem nice_small (h : H1Density f) (hz : 0 ≤ z) (hr0 : 0 < r0)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop)
    (hk2 : Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0)) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Nice f n (k n) X → ∀ S m t w,
      Taut (upCdf X) (loCdf X) S (r0/√n) m t w →
        sqDist (stringSlope X (k n) z m t w) (deriv f) ≤ η := by
  have hfm : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have hv1 : unitVol.real univ = 1 := by simp [unitVol]
  have hdm : MemLp (deriv f) 2 unitVol := by
    have h1 := deriv_int h le_rfl zero_le_one le_rfl
    have h2 := h.sq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 h2
    exact (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr h2
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn (h1_contOn h)).bddAbove
    exact ⟨max 1 B, le_max_left _ _, fun x hx =>
      (hB (mem_image_of_mem f hx)).trans (le_max_right _ _)⟩
  -- the constants
  obtain ⟨G, hG0, hGm, -, hG⟩ := exists_max hdm
  obtain ⟨del, θ, hdel, hθ0, hθm, hθ2, hθ⟩ := exists_osc hdm (η := η/2160) (by positivity)
  set A := ∫ x, (G x + 2)^2 ∂unitVol
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  set β := √(η/60)
  have hβ : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hβ2 : β^2 = η/60 := Real.sq_sqrt (by positivity)
  set γ := 2*del*β/3
  have hγ : 0 < γ := by positivity
  obtain ⟨del', θ', hdel', hθ'0, hθ'm, hθ'2, hθ'⟩ :=
    exists_osc hdm (η := min ((γ/6)^2) (η/240)) (by positivity)
  obtain ⟨dk, hdk, hk⟩ := small_abs hdm (κ := γ/3) (by positivity)
  obtain ⟨dE, hdE, hE⟩ := small_sets hdm (η := η/12) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1/del)
  have hN0' : (0:ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hN0'
  have hNd : 1/(N:ℝ) ≤ del := by
    rw [div_lt_iff₀ hdel] at hN; rw [div_le_iff₀ hN0']; linarith
  set tau := min (min (dk/3) (dE/(5*N))) (min del' 1)
  have htau : 0 < tau := by positivity
  have ht1 : tau ≤ dk/3 := (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : tau ≤ dE/(5*N) := (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : tau ≤ del' := (min_le_right _ _).trans (min_le_left _ _)
  have ht4 : tau ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set rho := min (γ/3) (√(η/(60*(A+1))))
  have hrho : 0 < rho := by positivity
  have hrho1 : rho ≤ γ/3 := min_le_left _ _
  have hrho2 : rho^2*(A+1) ≤ η/60 := by
    have h1 := pow_le_pow_left₀ hrho.le (min_le_right (γ/3) (√(η/(60*(A+1))))) 2
    rw [Real.sq_sqrt (by positivity)] at h1
    calc rho^2*(A+1) ≤ η/(60*(A+1))*(A+1) := by gcongr
      _ = _ := by field_simp
  filter_upwards [sizes_eventually hM1 hz hr0 hk1 hk2 hrho htau ht4 hdel] with n P X Q S m t w T
  have hk0 : (2:ℝ) ≤ k n := by exact_mod_cast P.k2
  have hk0' : (0:ℝ) < k n := by linarith
  set mu := tau/k n
  have hmuk : k n * mu = tau := by simp only [mu]; field_simp
  have hmu : mu ≤ tau := by rw [← hmuk]; nlinarith [P.mu0]
  obtain ⟨J, hJ⟩ := exists_locates T N
  -- the slope in long pieces
  let φ (x : ℝ) : ℝ := 2*θ' x + rho
  have hφ0 (x) : 0 ≤ φ x := by have := hθ'0 x; positivity
  have hθ'i : Integrable θ' unitVol := hθ'm.integrable one_le_two
  have hφ : Integrable φ unitVol := (hθ'i.const_mul 2).add (integrable_const _)
  have hl : ∀ᵐ x ∂unitVol, ∀ i < m, mu ≤ t (i+1) - t i → x ∈ Icc (t i) (t (i+1)) →
      |deriv f x| ≤ φ x := by
    filter_upwards [hθ'] with x hx i hi h1 h2
    have h3 := long_bound T h P.mu0 (near P Q h hM T) hi h1 h2 (A := θ' x)
      fun u v a1 a2 a3 a4 a5 => hx u v a1 a2 a3 (a4.trans (hmu.trans ht3)) a5
    have := P.r5
    have := hθ'0 x
    simp only [φ]; linarith
  have hφi : ∫ x, φ x ∂unitVol ≤ 2*(γ/3) := by
    have h1 : ∫ x, θ' x ∂unitVol ≤ γ/6 := by
      have h2 : ∫ x, θ' x ∂unitVol ≤ ∫ x, (θ' x^2/(2*(γ/6)) + γ/12) ∂unitVol := by
        refine integral_mono hθ'i ((hθ'm.integrable_sq.div_const _).add (integrable_const _))
          fun x => ?_
        dsimp only
        rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (θ' x - γ/6)]
      rw [integral_add (hθ'm.integrable_sq.div_const _) (integrable_const _), integral_div,
        integral_const, hv1, one_smul, ← sq_int_eq] at h2
      have h3 : (∫ x in (0:ℝ)..1, θ' x^2)/(2*(γ/6)) ≤ γ/12 := by
        rw [div_le_iff₀ (by positivity)]
        refine (hθ'2.trans (min_le_left _ _)).trans (le_of_eq (by ring))
      linarith
    simp only [φ]
    rw [integral_add (hθ'i.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      hv1, one_smul]
    linarith
  -- the integral over a window
  have hB (a b j) (H : Stretch m w a b) (h1 : a ≤ j) (h2 : j ≤ b) :
      ∫ y in (cut m t a b (winL (k n) a b j))..(cut m t a b (winR (k n) a b j)), |deriv f y| ≤ γ := by
    refine (window_int (B := γ/3) T H h P.mu0.le hφ hφ0 hl (fun A hA hs => hk A hA (hs.trans ?_))
      h1 h2 rfl rfl).trans (by linarith)
    push_cast
    nlinarith [P.mu0]
  -- the bad set
  set E := badSet m t mu (k n) N J
  have hEm : MeasurableSet E := badSet_meas J
  have hEs : unitVol.real E ≤ dE := by
    refine (badSet_le P.mu0.le J).trans ?_
    push_cast
    rw [le_div_iff₀ (by positivity)] at ht2
    have : (4*(k n:ℝ)+1)*mu ≤ 5*tau := by nlinarith [P.mu0]
    calc (N:ℝ)*(4*k n+1)*mu = N*((4*k n+1)*mu) := by ring
      _ ≤ N*(5*tau) := by gcongr
      _ ≤ _ := by linarith
  have hEi := hE E hEm hEs
  -- the pointwise bound
  have hpt : ∀ᵐ x ∂unitVol, (stringSlope X (k n) z m t w x - deriv f x)^2 ≤
      10*(rho^2*(G x + 2)^2 + 36*θ x^2 + 4*θ' x^2 + rho^2 + β^2) +
        2*E.indicator (fun x => deriv f x^2) x := by
    have hIo : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 := by
      unfold unitVol
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with x hx hne
      exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
    filter_upwards [hIo, hG, hθ, hl] with x hx hGx hθx hlx
    have h1 := point_bound P Q h hM T hJ hN0 hNd hx (hG0 x) hGx (hθ0 x) hθx hlx (hφ0 x) hB hγ.le
    have e1 : 3/(2*del)*γ = β := by simp only [γ]; field_simp
    rw [e1] at h1
    set V := E.indicator (fun x => |deriv f x|) x
    have hV2 : V^2 = E.indicator (fun x => deriv f x^2) x := by
      by_cases hxE : x ∈ E
      · simp only [V, indicator_of_mem hxE]; exact sq_abs _
      · simp only [V, indicator_of_notMem hxE]; norm_num
    have h2 := sq_five (rho*(G x+2)) (6*θ x) (2*θ' x) rho β
    set R := rho*(G x+2) + 6*θ x + 2*θ' x + rho + β
    have h3 : |stringSlope X (k n) z m t w x - deriv f x| ≤ R + V := by
      refine h1.trans (le_of_eq ?_); simp only [φ, R]; ring
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    rw [← hV2]
    nlinarith [sq_nonneg (R - V)]
  have i1 : Integrable (fun x => (G x+2)^2) unitVol := (hGm.add (memLp_const 2)).integrable_sq
  have i2 := hθm.integrable_sq
  have i3 := hθ'm.integrable_sq
  have i4 : Integrable (E.indicator fun x => deriv f x^2) unitVol := hdm.integrable_sq.indicator hEm
  have j1 : Integrable (fun x => rho^2*(G x + 2)^2 + 36*θ x^2) unitVol :=
    (i1.const_mul _).add (i2.const_mul _)
  have j2 : Integrable (fun x => rho^2*(G x + 2)^2 + 36*θ x^2 + 4*θ' x^2) unitVol :=
    j1.add (i3.const_mul _)
  have j3 : Integrable (fun x => rho^2*(G x + 2)^2 + 36*θ x^2 + 4*θ' x^2 + rho^2) unitVol :=
    j2.add (integrable_const _)
  have j4 : Integrable (fun x => rho^2*(G x + 2)^2 + 36*θ x^2 + 4*θ' x^2 + rho^2 + β^2) unitVol :=
    j3.add (integrable_const _)
  have j5 : Integrable (fun x => 10*(rho^2*(G x + 2)^2 + 36*θ x^2 + 4*θ' x^2 + rho^2 + β^2) +
      2*E.indicator (fun x => deriv f x^2) x) unitVol := (j4.const_mul 10).add (i4.const_mul 2)
  rw [sqDist, sq_int_eq (fun x => stringSlope X (k n) z m t w x - deriv f x)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) j5 hpt).trans ?_
  rw [sq_int_eq] at hθ2 hθ'2
  rw [integral_add (j4.const_mul 10) (i4.const_mul 2), integral_const_mul, integral_const_mul,
    integral_add j3 (integrable_const _), integral_add j2 (integrable_const _),
    integral_add j1 (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, integral_const,
    hv1, one_smul, one_smul, integral_indicator hEm, hβ2]
  have h5 := hθ'2.trans (min_le_right _ _)
  change 10*(rho^2*A + _ + _ + _ + _) + _ ≤ η
  nlinarith

/-- g is the slope of a taut string of radius ε for the sample X. -/
def IsStringSlope {n : ℕ} (X : Fin n → ℝ) (ε : ℝ) (k : ℕ) (z : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ S m t w, Taut (upCdf X) (loCdf X) S ε m t w ∧ g = stringSlope X k z m t w

/-- **The slope of the taut string is consistent for every density in H¹[0,1].** -/
theorem string_slope_consistent (h : H1Density f) (hz : 0 ≤ z) (hr0 : 0 < r0)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop)
    (hk2 : Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0))
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, IsStringSlope X (r0/√n) (k n) z (s n X)) (hη : 0 < η) :
    Tendsto (fun n => (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (nice_event h hk1)
  filter_upwards [nice_small h hz hr0 hk1 hk2 hη, hs] with n h1 hn
  have hprob := sampleLaw_prob h n
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hn] with X hX h2
  obtain ⟨S, m, t, w, T, e⟩ := hX
  change η < _ at h2
  change ¬ _
  intro h3
  rw [e] at h2
  exact absurd (h1 X h3 S m t w T) (not_le.mpr h2)

end OracleCount.StringSlope
