module

public import SharpCount.RegionBlocks

/-! # Loss on a region (Lemma 3)

Section 3.2 of `oracle/notes/sharp-count-lean.md`. The loss outside a fixed closed set Z is at least
the sharp oracle risk of that part, up to a small error. So a near fit has at most the sharp risk of
Z as its loss on Z. The bound holds for all near fits at once. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {Z : Set ℝ}

/-- The block comparison for any set of blocks, with one random error for all partitions. -/
theorem compare_part : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ {ς : ℝ}, 0 < ς →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T k : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ → 0 < k →
      0 < ε → ε ≤ 1/3 → 0 ≤ η → η ≤ 1 → 1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∃ D : (Fin n → ℝ) → ℝ, Integrable D (iidLaw (densLaw f) n) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤
        8*T/(ε*η^2) * (blocks T n * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k +
          (blocks T n:ℝ)*T/n))) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → ∀ S ⊆ Finset.range (blocks T n),
        ∑ J ∈ S, blockOpt f X (blocks T n) (T*k) J ≤
          (1+3*ε) * (n * ∑ J ∈ S, ∫ x in (J:ℝ)/blocks T n..((J:ℝ)+1)/blocks T n,
            (histogram X B x - f x)^2) + D X := by
  obtain ⟨M, hM, he⟩ := block_errors
  refine ⟨M, hM, fun f g hD ς hς => ?_⟩
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  refine ⟨δ, hδ, fun T k ε η hT hTδ hk hε hε1 hη0 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have := hD.prob
  filter_upwards [he f g hD T k hT hk, eventually_gt_atTop 0] with n h1 hn
  have hN := blocks_pos hT0 hn
  set N := blocks T n
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  choose! ω R hω hR hωi hRi hb hωe hRe using h1
  set P := iidLaw (densLaw f) n
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  have hω2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  let c := 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς)
  let e₁ (J : ℕ) := ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2
  let e₂ (J : ℕ) := (∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
        ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2
  have h3NT : 0 ≤ 3/((N:ℝ)*T) := by positivity
  have he₁ (J : ℕ) : 0 ≤ e₁ J := intervalIntegral.integral_nonneg_of_forall
    (by gcongr; linarith) fun _ => sq_nonneg _
  have he₂ (J : ℕ) : 0 ≤ e₂ J := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _)
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _)
  have hs1 : ∑ J ∈ Finset.range N, e₁ J = ∫ x in (0:ℝ)..1, g x ^ 2 := sum_blocks hN (hD.sq 0 1)
  -- the end zones have small total energy
  have hs2 : ∑ J ∈ Finset.range N, e₂ J ≤ 2*ς := by
    have hwd : 3/((N:ℝ)*T) ≤ 1/N := by
      rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
    have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
      refine le_of_eq_of_le ?_ hTδ; field_simp
    have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
      rw [div_le_one hN']; exact_mod_cast hJ
    have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
      gcongr; exact_mod_cast hij
    have h1 := hw N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) h3NT hNw
      (fun J hJ => ⟨by positivity, by
        have := hcell J hJ; rw [add_div] at this; linarith⟩)
      fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
    have h2 := hw N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) h3NT hNw
      (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                       rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
      fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
    simp only [sub_add_cancel] at h2
    simp only [e₂, Finset.sum_add_distrib]
    linarith
  have hA := hωi'.const_mul (8*T/(ε*η^2))
  refine ⟨fun X => 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) +
    (∑ J ∈ Finset.range N, R J X) + c, (hA.add hRi').add (integrable_const c), ?_, ?_⟩
  · have e : (∫ X, 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) +
        (∑ J ∈ Finset.range N, R J X) + c ∂P) =
        8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ∫ X, ω J X ∂P) +
          (∑ J ∈ Finset.range N, ∫ X, R J X ∂P) + c := by
      have a := integral_add (hA.add hRi') (integrable_const (μ := P) c)
      simp only [Pi.add_apply] at a
      rw [a, integral_add hA hRi', integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
        integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)]
    rw [e]
    have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
    have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
    rw [Finset.card_range, nsmul_eq_mul] at h3 h4
    have h5 := mul_le_mul_of_nonneg_left h3 hω2
    simp only [c]
    linarith
  · filter_upwards [(Finset.range N).eventually_all.mpr fun J hJ => hb J (Finset.mem_range.mp hJ),
      hD.reg n] with X hX hr B hB S hS
    have h3 := Finset.sum_le_sum fun J (hJ : J ∈ S) =>
      block_compare hD hn (fun i => (hr.mem i).1.le) hB hT hk (Finset.mem_range.mp (hS hJ))
        (hX J (hS hJ)) hε hε1 hη hkη
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    have s {u : ℕ → ℝ} (hu : ∀ J, J ∈ Finset.range N → 0 ≤ u J) :
        ∑ J ∈ S, u J ≤ ∑ J ∈ Finset.range N, u J :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun J hJ _ => hu J hJ
    have a1 := mul_le_mul_of_nonneg_left
      (s (u := fun J => ω J X) fun J hJ => hω J (Finset.mem_range.mp hJ) X) hω2
    have a2 := s (u := fun J => R J X) fun J hJ => hR J (Finset.mem_range.mp hJ) X
    have a3 := mul_le_mul_of_nonneg_left ((s fun J _ => he₁ J).trans_eq hs1)
      (by positivity : 0 ≤ 2*η*n/((N:ℝ)^2*T))
    have a4 := mul_le_mul_of_nonneg_left ((s fun J _ => he₂ J).trans hs2)
      (by positivity : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2)
    simp only [e₁, e₂, Finset.sum_add_distrib] at a3 a4
    dsimp only [c] at a1 a2 ⊢
    linarith

/-- The integrand of the constant is integrable. -/
theorem rate_integrable (hD : Dens f g) :
    IntegrableOn (fun x => (f x * |g x|)^(2/3:ℝ)) (Ioc 0 1) := by
  have hg : AEMeasurable g (volume.restrict (Ioc (0:ℝ) 1)) :=
    (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  have hsq : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1) := ((hD.cont.pow 2).intervalIntegrable 0 1).1
  have h1 : IntegrableOn (fun x => 1 + (f x ^ 2 + g x ^ 2)) (Ioc 0 1) :=
    (integrable_const (1:ℝ)).add (hsq.add (hD.sq 0 1).1)
  refine h1.mono' ((hD.cont.measurable.aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable
    hg)).pow_const _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ f x * |g x| := mul_nonneg (hD.nonneg x) (abs_nonneg _)
  have h2 : (f x * |g x|)^(2/3:ℝ) ≤ 1 + f x * |g x| := by
    rcases le_total (f x * |g x|) 1 with h | h
    · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
      rw [Real.rpow_one] at this; linarith
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (f x - |g x|), sq_abs (g x), sq_nonneg (f x), sq_nonneg (g x)]

/-- `mesh_ge` for the part outside Z. -/
theorem mesh_outside (hD : Dens f g) (hZ : IsClosed Z) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) :
    sharpC * (∫ x in Ioc 0 1 ∩ Zᶜ, (f x * |g x|)^(2/3:ℝ)) ≤
      (∫ x, Zᶜ.indicator (fun x => modelRisk |g x| (f x) (1/k) (T*k)) x ∂unitVol) / T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h2 : IntegrableOn (fun x => modelRisk |g x| (f x) (1/k) (T*k)) (Ioc 0 1) := by
    have hm := aemeasurable_risk hD (1/k) (T*k)
    rw [uIoc_of_le zero_le_one] at hm
    refine (((hD.sq 0 1).div_const 12).add (hD.cont.intervalIntegrable _ _) |>.const_mul
      (T:ℝ)).1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h3 := modelRisk_nonneg |g x| (hD.nonneg x) (one_div_pos.mpr hk').le (T*k)
    have h4 := modelRisk_le (a := |g x|) (hD.nonneg x) hT hk
    rw [sq_abs] at h4
    rwa [Real.norm_of_nonneg h3]
  rw [unitVol, setIntegral_indicator hZ.isOpen_compl.measurableSet, le_div_iff₀ hT', mul_right_comm,
    ← integral_const_mul]
  refine setIntegral_mono (((rate_integrable hD).mono_set inter_subset_left).const_mul _)
    (h2.mono_set inter_subset_left) fun x => ?_
  have h3 := modelRisk_ge (abs_nonneg (g x)) (hD.nonneg x) (one_div_pos.mpr hk')
    (Nat.mul_pos hT hk)
  refine le_of_eq_of_le ?_ h3
  rw [mul_comm |g x|]; push_cast; field_simp

/-- Lemma 3 for a density on the line, with a factor close to one. -/
theorem region_factor (hD : Dens f g) (hi : ∀ n : ℕ, 1 ≤ n →
      Integrable (oracleLoss f) (iidLaw (densLaw f) n)) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) atTop
      (𝓝 L)) (hZ : IsClosed Z) (hZ1 : Z ⊆ Icc 0 1) {ε ς : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ (n:ℝ)^(1/3:ℝ) * (L + ς -
        (sharpC * (∫ x in Ioc 0 1 ∩ Zᶜ, (f x * |g x|)^(2/3:ℝ)) - 22*ς)/(1+3*ε)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B e, Excess f X B e →
        (n:ℝ) * (∫ x in Z, (histogram X B x - f x)^2) ≤ R X + e * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨M, hM, h⟩ := compare_part
  obtain ⟨δ, hδ, h⟩ := h f g hD hς
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M) hγ hε hς hδ
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have := hD.prob
  have hsum := (blocks_ratio T).mul (average_outside hD hZ hT0 hk)
  rw [one_div_mul_eq_div] at hsum
  have hlim := hsum.sub (errors_tendsto hT0 (8*T/(ε*η^2)) (√(M*T*k))
    ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : sharpC * (∫ x in Ioc 0 1 ∩ Zᶜ, (f x * |g x|)^(2/3:ℝ)) - 22*ς <
      (∫ x, Zᶜ.indicator (fun x => modelRisk |g x| (f x) (1/k) (T*k)) x ∂unitVol) / T -
        (8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h1 := mesh_outside hD hZ hT0 hk
    have h2 : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, h T k ε η hT hTδ hk hε hε1 hη.le hη1 hkη,
    hL.eventually_lt_const (lt_add_of_pos_right L hς),
    eventually_gt_atTop 0] with n h1 ⟨D, hDi, hDe, hDb⟩ h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hNn := blocks_pos hT0 hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast hNn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  have hp : 0 < 1+3*ε := by positivity
  set P := iidLaw (densLaw f) n
  let V (X : Fin n → ℝ) := ∑ J ∈ outside Z (blocks T n), blockOpt f X (blocks T n) (T*k) J
  let U (X : Fin n → ℝ) := n * oracleLoss f X - (V X - D X)/(1+3*ε)
  have hJ (J) (h : J ∈ outside Z (blocks T n)) := Finset.mem_range.mp (outside_sub _ _ h)
  have hVi : Integrable V P := integrable_finsetSum _ fun J h =>
    integrable_blockOpt hD hn (Nat.mul_pos hT0 hk) (hJ J h)
  have hOi := (hi n hn).const_mul (n:ℝ)
  have hUi : Integrable U P := hOi.sub ((hVi.sub hDi).div_const _)
  -- the comparison, with the loss on Z added
  have hmain : ∀ᵐ X ∂P, ∀ B, FreePartition B →
      V X - D X ≤ (1+3*ε) * (n * (histLoss f X B - ∫ x in Z, (histogram X B x - f x)^2)) := by
    filter_upwards [hDb] with X hX B hB
    have h3 := hX B hB _ (outside_sub Z _)
    have h4 := outside_integral (Z := Z) (fun x => sq_nonneg (histogram X B x - f x))
      (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl) hZ hZ1 hNn
    have h5 : (∑ J ∈ outside Z (blocks T n), ∫ x in (J:ℝ)/blocks T n..((J:ℝ)+1)/blocks T n,
        (histogram X B x - f x)^2) ≤ histLoss f X B - ∫ x in Z, (histogram X B x - f x)^2 :=
      le_sub_iff_add_le.mpr h4
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hn'.le) hp.le
    change V X ≤ _ at h3
    linarith
  have hU0 : ∀ᵐ X ∂P, 0 ≤ U X := by
    filter_upwards [hmain] with X hX
    have hne : Nonempty {C : Bins // FreePartition C} :=
      ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
    have h3 : (V X - D X)/((1+3*ε)*n) ≤ oracleLoss f X := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ (by positivity)]
      have h4 : 0 ≤ ∫ x in Z, (histogram X B.val x - f x)^2 := integral_nonneg fun _ => sq_nonneg _
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_self (histLoss f X B.val) h4) hn'.le) hp.le
      linarith [hX B B.property]
    rw [← div_div, div_le_iff₀ hn'] at h3
    simp only [U]
    linarith
  refine ⟨fun X => max (U X) 0, fun X => le_max_right _ _, hUi.pos_part, ?_, ?_⟩
  · rw [integral_congr_ae (hU0.mono fun X hX => max_eq_left hX :
      (fun X => max (U X) 0) =ᵐ[P] U)]
    have e : ∫ X, U X ∂P = n * (∫ X, oracleLoss f X ∂P) -
        ((∑ J ∈ outside Z (blocks T n), ∫ X, blockOpt f X (blocks T n) (T*k) J ∂P) -
          ∫ X, D X ∂P)/(1+3*ε) := by
      have a := integral_sub hOi ((hVi.sub hDi).div_const (1+3*ε))
      simp only [Pi.sub_apply] at a
      simp only [U]
      rw [a, integral_const_mul, integral_div, integral_sub hVi hDi, integral_finsetSum _ fun J h =>
          integrable_blockOpt hD hn (Nat.mul_pos hT0 hk) (hJ J h)]
    rw [e, mul_sub]
    refine sub_le_sub ?_ ?_
    · rw [scaled_eq hn, div_lt_iff₀' ht] at h2
      exact h2.le
    · rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hp.le
      have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
          2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
            9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
      rw [div_mul_div_cancel₀' hN.ne', ← sub_div, lt_div_iff₀' ht, h3] at h1
      linarith
  · filter_upwards [hmain] with X hX B e hB
    have h3 := hX B hB.1
    rw [← div_le_iff₀' hp] at h3
    have h4 := hB.2
    have h5 := le_max_left (U X) 0
    simp only [U] at h5 ⊢
    linarith

/-- The constant can absorb a factor close to one. -/
theorem factor_choice {a b ς : ℝ} (hb : 0 ≤ b) (hς : 0 < ς) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/3 ∧
    a + b + ς/46 - (b - 22*(ς/46))/(1+3*ε) ≤ a + ς := by
  refine ⟨min (1/3) (ς/(6*(b+1))), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  set ε := min (1/3) (ς/(6*(b+1)))
  have h0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have h1 : ε ≤ ς/(6*(b+1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 : b + ς/46 - ς ≤ (b - 22*(ς/46))/(1+3*ε) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem integral_inter_unit {h : ℝ → ℝ} (hZ1 : Z ⊆ Icc 0 1) :
    ∫ x in Ioc 0 1 ∩ Z, h x = ∫ x in Z, h x := by
  refine setIntegral_congr_set ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  exact ⟨fun h => h.2, fun h => ⟨⟨(hZ1 h).1.lt_of_ne hx.symm, (hZ1 h).2⟩, h⟩⟩

/-- The integrand of the constant does not change under the extension to the line. -/
theorem rate_ext {f : ℝ → ℝ} (hZ : MeasurableSet Z) (hZ1 : Z ⊆ Icc 0 1) :
    ∫ x in Ioc 0 1 ∩ Z, (ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(2/3:ℝ) =
      ∫ x in Z, (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [← integral_inter_unit hZ1]
  refine setIntegral_congr_fun (measurableSet_Ioc.inter hZ) fun x hx => ?_
  simp only [ext_eq (Ioc_subset_Icc_self hx.1), indicator_of_mem hx.1]

/-- **Lemma 3** for every closed subset of [0,1]. -/
theorem region_loss_closed {f : ℝ → ℝ} (h : H1Density f) (hZ : IsClosed Z) (hZ1 : Z ⊆ Icc 0 1)
    {ς : ℝ} (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw f n) ∧
      (∫ X, R X ∂sampleLaw f n) ≤
        (n:ℝ)^(1/3:ℝ) * (sharpC * (∫ x in Z, (f x * |deriv f x|)^(2/3:ℝ)) + ς) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
        (n:ℝ) * (∫ x in Z, (histogram X B x - f x)^2) ≤ R X + e * (n:ℝ)^(1/3:ℝ) := by
  have hD := h.dens
  let u (x : ℝ) := (ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(2/3:ℝ)
  have hu0 (x : ℝ) : 0 ≤ u x := Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _
  have hui := rate_integrable hD
  have hsplit : (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) =
      (∫ x in Z, (f x * |deriv f x|)^(2/3:ℝ)) + ∫ x in Ioc 0 1 ∩ Zᶜ, u x := by
    rw [← ext_integral, intervalIntegral.integral_of_le zero_le_one,
      ← integral_inter_add_sdiff hZ.measurableSet hui]
    congr 1
    exact rate_ext hZ.measurableSet hZ1
  have hb : 0 ≤ sharpC * ∫ x in Ioc 0 1 ∩ Zᶜ, u x :=
    mul_nonneg sharpC_nonneg (integral_nonneg hu0)
  obtain ⟨ε, hε, hε1, hfin⟩ := factor_choice (a := sharpC * ∫ x in Z,
    (f x * |deriv f x|)^(2/3:ℝ)) hb hς
  have hL := oracle_tendsto h
  simp only [← ext_risk h] at hL
  filter_upwards [region_factor hD (ext_integrable h) hL hZ hZ1 hε hε1
    (div_pos hς (by norm_num : (0:ℝ) < 46))] with n ⟨R, hR, hRi, hRe, hRb⟩
  rw [h.law_ext] at hRi hRe hRb
  refine ⟨R, hR, hRi, hRe.trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hsplit, mul_add]
    exact hfin
  · filter_upwards [hRb] with X hX B e hB
    have h1 : histLoss (ext f) X B = histLoss f X B := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [ext_eq hx]
    have h2 := hX B e ⟨hB.1, by rw [oracleLoss_ext, h1]; exact hB.2⟩
    have h3 : (∫ x in Z, (histogram X B x - ext f x)^2) = ∫ x in Z, (histogram X B x - f x)^2 :=
      setIntegral_congr_fun hZ.measurableSet fun x hx => by simp only [ext_eq (hZ1 hx)]
    rwa [h3] at h2

/-- **Lemma 3.** -/
theorem region_loss {f : ℝ → ℝ} (h : H1Density f) {Z : Set ℝ} (hZ : ∃ s : Finset (ℝ × ℝ),
      Z = ⋃ p ∈ s, Icc p.1 p.2) (hZ' : Z ⊆ Icc 0 1) {ς : ℝ} (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw f n) ∧
      (∫ X, R X ∂sampleLaw f n) ≤
        (n:ℝ)^(1/3:ℝ) * (sharpC * (∫ x in Z, (f x * |deriv f x|)^(2/3:ℝ)) + ς) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
        (n:ℝ) * (∫ x in Z, (histogram X B x - f x)^2) ≤ R X + e * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨s, rfl⟩ := hZ
  exact region_loss_closed h (s.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc) hZ' hς

end OracleCount.SharpCount
