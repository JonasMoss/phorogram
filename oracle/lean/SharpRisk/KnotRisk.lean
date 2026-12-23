module

public import SharpRisk.KnotStep
public import SharpRisk.FewBins

/-! # The sharp risk for every fine set of allowed knots

Let d n^{1/3} → 0. With one error R that tends to zero at the rate n^{-2/3} in mean, the best
histogram with knots in S has loss at most the oracle loss plus R, **for all sets S at once** that
leave no gap longer than d. So S may be computed from the sample in any way: a grid with estimated
location and scale, or the observations themselves with extra points in the gaps. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f g : ℝ → ℝ} {n N m : ℕ} {ε : ℝ}

/-- The bound for one mesh, with an explicit mean. -/
theorem knots_mean : ∃ A : ℝ, 0 < A ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n N m : ℕ) (d ε : ℝ),
    2 ≤ n → 0 < N → 0 < m → 0 ≤ d → (2 + ∫ x in (0:ℝ)..1, g x ^ 2) * d ≤ 1/2 → 0 < ε → ε ≤ 1/3 →
    d ≤ ε*(1/((N:ℝ)*m)) →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧
      n * ∫ X, U X ∂iidLaw (densLaw f) n ≤
        (1+3*ε) * (∑ J ∈ Finset.range N, ∫ X, blockOpt f X N m J ∂iidLaw (densLaw f) n) +
        m * (4*n*d/N * (∫ x in (-1:ℝ)..1, g x ^ 2) + 8*(N:ℝ)^2*m*(m+1)/ε *
          (A * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2) * d + 1/n))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ S : Set ℝ, FineKnots S d → knotLoss f X S ≤ U X := by
  obtain ⟨A, hA, herr⟩ := knot_err
  refine ⟨A, hA, fun f g hD n N m d ε hn hN hm hd hd2 hε hε1 hdm => ?_⟩
  have := hD.prob
  have hn0 : 0 < n := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hdm' : d < 1/((N:ℝ)*m) := by
    have h0 : 0 < 1/((N:ℝ)*m) := by positivity
    nlinarith
  choose! W hWi hWe hW using herr f g hD n hn d hd hd2
  set e := A * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2) * d + 1/n) / n
  let I (J : ℕ) : ℝ := ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2
  have hz (J : ℕ) (hJ : J ∈ Finset.range N) (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
      node N m J i ∈ Icc (0:ℝ) 1 := ⟨node_nonneg N m J i,
    node_le_one (Finset.mem_range.mp hJ) hm (Finset.mem_range_succ_iff.mp hi)⟩
  have hSi (J : ℕ) (hJ : J ∈ Finset.range N) : Integrable
      (fun X => ∑ i ∈ Finset.range (m+1), W (node N m J i) X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => hWi _ (hz J hJ i hi)
  have hSe (J : ℕ) (hJ : J ∈ Finset.range N) :
      (∫ X, ∑ i ∈ Finset.range (m+1), W (node N m J i) X ∂iidLaw (densLaw f) n) ≤ (m+1)*e := by
    rw [integral_finsetSum _ fun i hi => hWi _ (hz J hJ i hi)]
    refine (Finset.sum_le_card_nsmul _ _ e fun i hi => hWe _ (hz J hJ i hi)).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hb (J : ℕ) (hJ : J ∈ Finset.range N) :
      Integrable (fun X => blockOpt f X N m J) (iidLaw (densLaw f) n) :=
    integrable_blockOpt hD hn0 hm (Finset.mem_range.mp hJ)
  let V (J : ℕ) (X : Fin n → ℝ) : ℝ := (1+3*ε) * blockOpt f X N m J +
    m * (2*n*d/N * I J + 8*n*N*m/ε * ∑ i ∈ Finset.range (m+1), W (node N m J i) X)
  have hi2 (J : ℕ) (hJ : J ∈ Finset.range N) : Integrable (fun X => 2*n*d/N * I J +
      8*n*N*m/ε * ∑ i ∈ Finset.range (m+1), W (node N m J i) X) (iidLaw (densLaw f) n) :=
    (integrable_const _).add ((hSi J hJ).const_mul _)
  have hVi (J : ℕ) (hJ : J ∈ Finset.range N) : Integrable (V J) (iidLaw (densLaw f) n) :=
    ((hb J hJ).const_mul _).add ((hi2 J hJ).const_mul _)
  have hVe (J : ℕ) (hJ : J ∈ Finset.range N) : (∫ X, V J X ∂iidLaw (densLaw f) n) ≤
      (1+3*ε) * (∫ X, blockOpt f X N m J ∂iidLaw (densLaw f) n) +
        m * (2*n*d/N * I J + 8*n*N*m/ε * ((m+1)*e)) := by
    simp only [V]
    rw [integral_add ((hb J hJ).const_mul _) ((hi2 J hJ).const_mul _), integral_const_mul,
      integral_const_mul, integral_add (integrable_const _) ((hSi J hJ).const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    have := hSe J hJ
    gcongr
  refine ⟨fun X => (∑ J ∈ Finset.range N, V J X)/n, (integrable_finsetSum _ hVi).div_const _,
    ?_, ?_⟩
  · rw [integral_div, mul_div_cancel₀ _ hn'.ne', integral_finsetSum _ hVi]
    refine (Finset.sum_le_sum hVe).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : 2*n*d/N * ∑ J ∈ Finset.range N, I J ≤
        4*n*d/N * ∫ x in (-1:ℝ)..1, g x ^ 2 := by
      calc _ ≤ 2*n*d/N * (2 * ∫ x in (-1:ℝ)..1, g x ^ 2) :=
            mul_le_mul_of_nonneg_left (window_sum hD hN) (by positivity)
        _ = _ := by ring
    have h2 : (N:ℝ) * (8*n*N*m/ε * ((m+1)*e)) = 8*(N:ℝ)^2*m*(m+1)/ε *
        (A * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2) * d + 1/n)) := by
      simp only [e]; field_simp
    rw [h2]
    gcongr
  · have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ J ∈ Finset.range N, ∀ i ∈ Finset.range (m+1),
        ∀ s, 0 ≤ s → s ≤ node N m J i → node N m J i - s ≤ d →
          massErr f X s (node N m J i) ^ 2 ≤ W (node N m J i) X :=
      (Finset.eventually_all _).mpr fun J hJ => (Finset.eventually_all _).mpr fun i hi =>
        hW _ (hz J hJ i hi)
    filter_upwards [hall] with X hX S hS
    obtain ⟨ρ, h0, h1, hρ⟩ := hS.exists_down hd
    rw [le_div_iff₀ hn', mul_comm]
    refine (knotLoss_le_blocks hD X h0 h1 hρ hN hm hdm').trans (Finset.sum_le_sum fun J hJ => ?_)
    refine move_block hD X hρ hN hm hd hε hε1 hdm (Finset.mem_range.mp hJ) fun i hi => ?_
    have hi' := Finset.mem_range_succ_iff.mpr hi
    obtain ⟨-, h2, h3, h4⟩ := hρ _ (hz J hJ i hi')
    exact hX J hJ i hi' _ h2 h3 h4

/-- The error in `knots_mean` is small for a fixed mesh. -/
theorem knots_err {d : ℕ → ℝ} (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (T m : ℕ) (hT : 0 < T) (ε A Q a : ℝ) :
    Tendsto (fun n : ℕ => m * (4*n*d n/blocks T n * a + 8*(blocks T n:ℝ)^2*m*(m+1)/ε *
      (A * (Q * d n + 1/n))) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have h1 := blocks_ratio T
  have h2 := h1.inv₀ (by positivity)
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h4 := (((h2.mul hd).const_mul (4*a)).add (((h1.pow 2).mul ((hd.const_mul Q).add
    (ht.pow 2))).const_mul (8*m*(m+1)/ε*A))).const_mul (m:ℝ)
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (blocks T n:ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  have hc : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  set t := (n:ℝ)^(1/3:ℝ)
  rw [hc]
  rcases eq_or_ne ε 0 with rfl | hε
  · simp; field_simp
  · field_simp

/-- For each δ there is an integrable upper bound for all fine knot sets with risk within δ. -/
theorem dens_knots_upper (hD : Dens f g) {d : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂iidLaw (densLaw f) n ≤
        sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) + δ ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ S : Set ℝ, FineKnots S (d n) → knotLoss f X S ≤ U X := by
  obtain ⟨A, -, hA⟩ := knots_mean
  set ℓ := sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)
  obtain ⟨q, h1, hq⟩ := (((mesh_limit hD).eventually_lt_const
    (show ℓ < ℓ + δ/3 by linarith)).and (eventually_gt_atTop 0)).exists
  have hc : Tendsto (fun ε : ℝ => (1+3*ε)*(ℓ+δ/3)) (𝓝[>] 0) (𝓝 (ℓ+δ/3)) := by
    have : Tendsto (fun ε : ℝ => (1+3*ε)*(ℓ+δ/3)) (𝓝 0) (𝓝 ((1+3*0)*(ℓ+δ/3))) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, he, hε1, hε⟩ := ((hc.eventually_lt_const
    (show ℓ + δ/3 < ℓ + 2*δ/3 by linarith)).and
    ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/3))).and self_mem_nhdsWithin)).exists
  have hε0 : 0 < ε := hε
  have hm : 0 < q*q := Nat.mul_pos hq hq
  have hfine : ∀ᶠ n : ℕ in atTop, d n * ((blocks q n:ℝ)*((q*q:ℕ):ℝ)) ≤ ε := by
    have h := (hd.mul (blocks_ratio q)).mul_const ((q*q:ℕ):ℝ)
    rw [zero_mul, zero_mul] at h
    filter_upwards [h.eventually_lt_const hε0, eventually_gt_atTop 0] with n h1 hn
    have ht : (n:ℝ)^(1/3:ℝ) ≠ 0 := by
      have : (0:ℝ) < n := by exact_mod_cast hn
      positivity
    refine (le_of_eq ?_).trans h1.le
    field_simp
  have hsmall : ∀ᶠ n : ℕ in atTop, (2 + ∫ x in (0:ℝ)..1, g x ^ 2) * d n ≤ 1/2 := by
    have h := hd.const_mul (2 + ∫ x in (0:ℝ)..1, g x ^ 2)
    rw [mul_zero] at h
    filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
      eventually_ge_atTop 1] with n h1 hn
    have ht : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hQ : 0 ≤ (2 + ∫ x in (0:ℝ)..1, g x ^ 2) * d n := by
      have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one (α := ℝ))
        fun x => sq_nonneg (g x)
      have := h0 n
      positivity
    nlinarith
  filter_upwards [(blockSum_tendsto hD hq hq).eventually_lt_const h1, eventually_ge_atTop 2, hfine,
    hsmall, (knots_err hd q (q*q) hq ε A (2 + ∫ x in (0:ℝ)..1, g x ^ 2)
      (∫ x in (-1:ℝ)..1, g x ^ 2)).eventually_lt_const (show 0 < δ/3 by linarith)]
    with n h2 hn h3 h3' h4
  have hn0 : 0 < n := by omega
  have hN := blocks_pos hq hn0
  have hNm : (0:ℝ) < (blocks q n:ℝ)*((q*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hN hm
  obtain ⟨U, hUi, hUe, hU⟩ := hA f g hD n (blocks q n) (q*q) (d n) ε hn hN hm (h0 n) h3' hε0 hε1
    (by rw [mul_one_div, le_div_iff₀ hNm]; exact h3)
  refine ⟨U, hUi, ?_, hU⟩
  have ht : (0:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have h5 := div_le_div_of_nonneg_right hUe ht
  rw [scaled_eq hn0]
  rw [add_div, mul_div_assoc (1+3*ε)] at h5
  have h6 : (1+3*ε) * ((∑ J ∈ Finset.range (blocks q n),
      ∫ X, blockOpt f X (blocks q n) (q*q) J ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) ≤
      (1+3*ε)*(ℓ+δ/3) := mul_le_mul_of_nonneg_left h2.le (by linarith)
  linarith

theorem knotLoss_ext (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) :
    knotLoss (ext f) X S = knotLoss f X S :=
  congrArg iInf (funext fun C => histLoss_ext f X C.val)

theorem fine_univ {d : ℝ} (hd : 0 ≤ d) : FineKnots univ d :=
  ⟨mem_univ _, mem_univ _, fun z _ _ => ⟨z, mem_univ _, by linarith, le_rfl⟩⟩

/-- **Any fine set of allowed knots is enough, however it was chosen.** Let d n^{1/3} → 0. There is
one error R, depending on the sample only, with mean o(n^{-2/3}), such that for almost every sample
and for **every** set S that leaves no gap longer than d, the best histogram with knots in S has loss
at most R above the unrestricted oracle. -/
theorem knots_uniform (h : H1Density f) {d : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ S : Set ℝ, FineKnots S (d n) →
        knotLoss f X S ≤ oracleLoss f X + R n X := by
  classical
  have hp := sampleLaw_prob h
  obtain ⟨C, -, hC⟩ := oracle_risk h
  set ℓ := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) with hℓ
  let P (n : ℕ) (U : (Fin n → ℝ) → ℝ) : Prop := Integrable U (sampleLaw f n) ∧
    ∀ᵐ X ∂sampleLaw f n, ∀ S : Set ℝ, FineKnots S (d n) → knotLoss f X S ≤ U X
  have hup (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ U, P n U ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw f n ≤ ℓ + δ := by
    have h1 := dens_knots_upper h.dens h0 hd hδ
    simp only [ext_integral, h.law_ext, knotLoss_ext] at h1
    exact h1.mono fun n ⟨U, h2, h3, h4⟩ => ⟨U, ⟨h2, h4⟩, h3⟩
  have hlow (n : ℕ) (U) (hU : P n U) : ∀ᵐ X ∂sampleLaw f n, oracleLoss f X ≤ U X :=
    hU.2.mono fun X hX => ((fine_univ (h0 n)).oracle_le f X).trans (hX _ (fine_univ (h0 n)))
  -- For each n an upper bound with nearly the smallest mean.
  have hch (n : ℕ) : ∃ U, (∃ V, P n V) → P n U ∧ ∀ V, P n V →
      ∫ X, U X ∂sampleLaw f n ≤ ∫ X, V X ∂sampleLaw f n + 1/(n+1) := by
    by_cases hne : ∃ V, P n V
    · let A : Set ℝ := {v | ∃ V, P n V ∧ ∫ X, V X ∂sampleLaw f n = v}
      have hA : A.Nonempty := let ⟨V, hV⟩ := hne; ⟨_, V, hV, rfl⟩
      have hb : BddBelow A := by
        refine ⟨0, ?_⟩
        rintro _ ⟨V, hV, rfl⟩
        exact integral_nonneg_of_ae ((hlow n V hV).mono fun X hX => (oracleLoss_nonneg f X).trans hX)
      obtain ⟨_, ⟨U, hU, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hA
        (lt_add_of_pos_right (sInf A) (show (0:ℝ) < 1/(n+1) by positivity))
      exact ⟨U, fun _ => ⟨hU, fun V hV => hlt.le.trans
        (add_le_add (csInf_le hb ⟨V, hV, rfl⟩) le_rfl)⟩⟩
    · exact ⟨0, fun h => absurd h hne⟩
  choose U hU using hch
  have hP : ∀ᶠ n in atTop, P n (U n) :=
    (hup 1 one_pos).mono fun n ⟨V, hV, _⟩ => (hU n ⟨V, hV⟩).1
  have hUlim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n) atTop (𝓝 ℓ) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [(oracle_tendsto h).eventually_const_lt ha, hP, eventually_gt_atTop 0]
        with n h1 h2 hn
      exact h1.trans_le (mul_le_mul_of_nonneg_left
        (integral_mono_ae (hC n hn).1 h2.1 (hlow n _ h2)) (by positivity))
    · have h2 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
        have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
        refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h3
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0:ℝ) < n := by exact_mod_cast hn
        have h4 : (n:ℝ)^(-(1/3):ℝ) = (n:ℝ)^(2/3:ℝ) * (1/n) := by
          rw [one_div (n:ℝ), ← Real.rpow_neg_one (n:ℝ), ← Real.rpow_add hn']; norm_num
        rw [h4]
        gcongr
        linarith
      have hδ : 0 < (a-ℓ)/2 := by linarith
      filter_upwards [hup _ hδ, h2.eventually_lt_const hδ] with n ⟨V, hV, h3⟩ h4
      have h5 := mul_le_mul_of_nonneg_left ((hU n ⟨V, hV⟩).2 V hV)
        (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
      rw [mul_add] at h5
      linarith
  refine ⟨fun n X => max (U n X - oracleLoss f X) 0, fun n X => le_max_right _ _, ?_, ?_, ?_⟩
  · filter_upwards [hP, eventually_gt_atTop 0] with n h1 hn
    exact (h1.1.sub (hC n hn).1).pos_part
  · have h1 := hUlim.sub (oracle_tendsto h)
    rw [← hℓ, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hP, eventually_gt_atTop 0] with n h2 hn
    rw [← mul_sub, ← integral_sub h2.1 (hC n hn).1]
    refine congrArg _ (integral_congr_ae ((hlow n _ h2).mono fun X hX => ?_))
    exact (max_eq_left (sub_nonneg.mpr hX)).symm
  · filter_upwards [hP] with n h1
    filter_upwards [h1.2] with X hX S hS
    linarith [hX S hS, le_max_left (U n X - oracleLoss f X) 0]

end OracleCount.SharpRisk
