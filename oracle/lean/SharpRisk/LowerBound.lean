module

public import SharpRisk.UpperBound
public import SharpRisk.LowerParts
public import SharpRisk.Errors

/-! # The lower bound for the oracle risk

The block comparison is summed over the blocks and holds for every partition at once, so it holds
for the infimum. After taking expectations and dividing by n^{1/3}, the errors have an explicit
limit, which is small for a suitable choice of T, then η, then k. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f g : ℝ → ℝ}

/-- The constant in the lower bound is dominated by every mesh risk. -/
theorem mesh_ge (hD : Dens f g) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) :
    sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) ≤
      (∫ x in (0:ℝ)..1, modelRisk |g x| (f x) (1/k) (T*k)) / T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hg : AEMeasurable g (volume.restrict (uIoc (0:ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]; exact (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  have hsq : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    (hD.cont.pow 2).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun x => (f x * |g x|)^(2/3:ℝ)) volume 0 1 := by
    refine ((intervalIntegrable_const (c := (1:ℝ))).add (hsq.add (hD.sq 0 1))).mono_fun
      ((hD.cont.measurable.aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable
        hg)).pow_const _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h0 : 0 ≤ f x * |g x| := mul_nonneg (hD.nonneg x) (abs_nonneg _)
    have h2 : (f x * |g x|)^(2/3:ℝ) ≤ 1 + f x * |g x| := by
      rcases le_total (f x * |g x|) 1 with h | h
      · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
      · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
        rw [Real.rpow_one] at this; linarith
    dsimp only
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (f x - |g x|), sq_abs (g x), sq_nonneg (f x), sq_nonneg (g x)]
  have h2 : IntervalIntegrable (fun x => modelRisk |g x| (f x) (1/k) (T*k)) volume 0 1 := by
    refine (((hD.sq 0 1).div_const 12).add (hD.cont.intervalIntegrable _ _) |>.const_mul
      (T:ℝ)).mono_fun (aemeasurable_risk hD _ _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h3 := modelRisk_nonneg |g x| (hD.nonneg x) (one_div_pos.mpr hk').le (T*k)
    have h4 := modelRisk_le (a := |g x|) (hD.nonneg x) hT hk
    rw [sq_abs] at h4
    dsimp only
    rw [Real.norm_of_nonneg h3]
    exact h4.trans (le_abs_self _)
  rw [le_div_iff₀ hT', mul_right_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (h1.const_mul _) h2 fun x _ => ?_
  have h3 := modelRisk_ge (abs_nonneg (g x)) (hD.nonneg x) (one_div_pos.mpr hk')
    (Nat.mul_pos hT hk)
  refine le_of_eq_of_le ?_ h3
  rw [mul_comm |g x|]; push_cast; field_simp

/-- The comparison in expectation, with the error in terms of N, n and the parameters. -/
theorem compare_mean : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → (∀ n : ℕ, 1 ≤ n →
      Integrable (oracleLoss f) (iidLaw (densLaw f) n)) →
    ∀ {ς : ℝ}, 0 < ς → ∃ δ : ℝ, 0 < δ ∧ ∀ (T k : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ → 0 < k →
      0 < ε → ε ≤ 1/3 → η ≤ 1 → 1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ Finset.range (blocks T n), ∫ X, blockOpt f X (blocks T n) (T*k) J
          ∂iidLaw (densLaw f) n ≤
        (1+3*ε) * (n * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) +
        8*T/(ε*η^2) * (blocks T n * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k +
          (blocks T n:ℝ)*T/n))) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by
  obtain ⟨M, hM, he⟩ := block_errors
  refine ⟨M, hM, fun f g hD hi ς hς => ?_⟩
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  refine ⟨δ, hδ, fun T k ε η hT hTδ hk hε hε1 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have := hD.prob
  filter_upwards [he f g hD T k hT hk, eventually_gt_atTop 0] with n h1 hn
  have hN := blocks_pos hT0 hn
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  choose! ω R hω hR hωi hRi hb hωe hRe using h1
  set P := iidLaw (densLaw f) n
  have hV : ∀ J ∈ Finset.range N, Integrable (fun X => blockOpt f X N (T*k) J) P := fun J hJ =>
    integrable_blockOpt hD hn hm (Finset.mem_range.mp hJ)
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockBounds f X N T k J (ω J X) (R J X) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let c := 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς)
  have hpt : ∀ᵐ X ∂P, ∑ J ∈ Finset.range N, blockOpt f X N (T*k) J ≤
      (1+3*ε) * (n * oracleLoss f X) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) +
        (∑ J ∈ Finset.range N, R J X) + c := by
    filter_upwards [hb', hD.reg n] with X hX hr
    have hne : Nonempty {C : Bins // FreePartition C} :=
      ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
    have hp : 0 < (1+3*ε) * (n:ℝ) := by positivity
    have h2 : (∑ J ∈ Finset.range N, blockOpt f X N (T*k) J -
        (8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) + (∑ J ∈ Finset.range N, R J X) + c)) /
          ((1+3*ε) * n) ≤ oracleLoss f X := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ hp]
      have h3 := compare_sum hD hw hn (fun i => (hr.mem i).1.le) hN hT hTδ hk hX hε hε1 hη hkη
        B.property
      linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have hω2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  have hA := ((hi n hn).const_mul (n:ℝ)).const_mul (1+3*ε)
  have hB := hωi'.const_mul (8*T/(ε*η^2))
  have h2 := integral_mono_ae (integrable_finsetSum _ hV)
    (((hA.add hB).add hRi').add (integrable_const c)) hpt
  rw [integral_finsetSum _ hV, integral_add' ((hA.add hB).add hRi') (integrable_const c),
    integral_add' (hA.add hB) hRi', integral_add' hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
    integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 hω2
  simp only [c] at h2
  linarith

/-- The limit of the errors after division by n^{1/3}. -/
theorem errors_tendsto {T : ℕ} (hT : 0 < T) (A Q S W Z V : ℝ) :
    Tendsto (fun n : ℕ => (A * (blocks T n * (Q * (S + (blocks T n:ℝ)*T/n))) +
      blocks T n * (W * (Z + 2*((blocks T n:ℝ)*T/n))) + V*n/(blocks T n:ℝ)^2) /
        (n:ℝ)^(1/3:ℝ)) atTop (𝓝 (A * (Q * S) / T + W * Z / T + V * T^2)) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have h1 := blocks_ratio T
  have h2 : Tendsto (fun n : ℕ => ((n:ℝ)^(1/3:ℝ))⁻¹) atTop (𝓝 0) :=
    cbrt_tendsto.inv_tendsto_atTop
  have h3 := (h1.mul_const (T:ℝ)).mul (h2.pow 2)
  have h4 := (((h1.mul ((h3.const_add S).const_mul Q)).const_mul A).add
    (h1.mul (((h3.const_mul 2).const_add Z).const_mul W))).add
    ((h1.pow 2).inv₀ (by positivity) |>.const_mul V)
  have e : A * (1/(T:ℝ) * (Q * (S + 1/T*T*0^2))) + 1/T * (W * (Z + 2*(1/T*T*0^2))) +
      V * ((1/(T:ℝ))^2)⁻¹ = A * (Q * S) / T + W * Z / T + V * T^2 := by
    field_simp; ring
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  have hc : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  set t := (n:ℝ)^(1/3:ℝ)
  rw [hc]
  field_simp

/-- The lower bound for a density on the line, with a factor close to one. -/
theorem dens_lower_factor (hD : Dens f g) (hi : ∀ n : ℕ, 1 ≤ n →
      Integrable (oracleLoss f) (iidLaw (densLaw f) n)) {ε ς : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
      (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) - 22*ς ≤
      (1+3*ε) * ((n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) := by
  obtain ⟨M, hM, h⟩ := compare_mean
  obtain ⟨δ, hδ, h⟩ := h f g hD hi hς
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M) hγ hε hς hδ
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hlim := (blockSum_tendsto hD hT0 hk).sub (errors_tendsto hT0 (8*T/(ε*η^2)) (√(M*T*k))
    ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) - 22*ς <
      (∫ x in (0:ℝ)..1, modelRisk |g x| (f x) (1/k) (T*k)) / T -
        (8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h1 := mesh_ge hD hT0 hk
    have h2 : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, h T k ε η hT hTδ hk hε hε1 hη1 hkη,
    eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT0 hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  refine h1.le.trans ?_
  rw [scaled_eq hn, ← sub_div, ← mul_div_assoc (1+3*ε)]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
      2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
  rw [h3]
  linarith

/-- The lower bound for a density on the line. -/
theorem dens_lower (hD : Dens f g) (hi : ∀ n : ℕ, 1 ≤ n →
      Integrable (oracleLoss f) (iidLaw (densLaw f) n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n := by
  set Λ := sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ))
  have hΛ : 0 ≤ Λ := mul_nonneg sharpC_nonneg
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun x =>
      Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _)
  let e := min (1/3) (ε/(6*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 6*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(6*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [dens_lower_factor hD hi he (min_le_left _ _) (div_pos hε (by norm_num :
    (0:ℝ) < 44))] with n h1
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

/-- **Lower bound.** -/
theorem oracle_lower {f : ℝ → ℝ} (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) - ε ≤
      (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n := by
  have h1 := dens_lower h.dens (ext_integrable h) hε
  simpa only [ext_integral, ext_risk h] using h1

end OracleCount.SharpRisk
