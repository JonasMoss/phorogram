import BiasShare.Limit
import Mathlib.Tactic

/-! # The lower bound for the weighted loss of every histogram

`weighted_lower`: there is a function W of the sample that is at most the weighted loss of every
histogram, and whose mean times n^{2/3} is nearly C (q t²)^{2/3} ∫ (f |f'|)^{2/3}. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.BiasShare
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {q t : ℝ}

theorem weighted_factor (hD : Dens f g) (h : Allowed f q t) (t1 : t ≤ 1) {ε ς : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/3) (hς : 0 < ς) : ∀ᶠ n : ℕ in atTop, ∃ W : (Fin n → ℝ) → ℝ,
      Integrable W (iidLaw (densLaw f) n) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → W X ≤ (1+3*ε) * lossW q t f X B) ∧
      (q*t^2)^(2/3:ℝ) * (sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) - 22*ς ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, W X ∂iidLaw (densLaw f) n := by
  obtain ⟨M, hM, he⟩ := block_errors
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M) hγ hε hς hδ
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  have := hD.prob
  have hlim := errors_tendsto hT0 (8*T/(ε*η^2)) (√(M*T*k))
    ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)
  have hlt : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 < 21*ς + ς/2 := by
    have h2 : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3]
    linarith
  filter_upwards [he f g hD T k hT hk, eventually_gt_atTop 0, hlim.eventually_lt_const hlt,
    averageW hD h.q0 h.q1 h.t0 t1 hT0 hk (show 0 < T*(ς/2) by positivity)] with n h1 hn h2 h3
  have hN := blocks_pos hT0 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have hNT := blocks_mul_ge hT0 n
  set N := blocks T n
  choose! ω R hω hR hωi hRi hb hωe hRe using h1
  set P := iidLaw (densLaw f) n
  have hV : ∀ J ∈ Finset.range N, Integrable (fun X => n * optW q t f X N (T*k) J) P :=
    fun J hJ => (integrable_blockOpt hD hn hm (Finset.mem_range.1 hJ)).mono'
      ((measurable_optW n _ _ _).const_mul _).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (optW_nonneg _ _ _))]
        exact optW_le hD.cont h.q0 h.q1 h.t0 t1 hN hm)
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
  let U (X : Fin n → ℝ) : ℝ := ∑ J ∈ Finset.range N, n * optW q t f X N (T*k) J -
    8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) - (∑ J ∈ Finset.range N, R J X) - c
  have hA := integrable_finsetSum _ hV
  have hB := hωi'.const_mul (8*T/(ε*η^2))
  have hU : Integrable U P := ((hA.sub hB).sub hRi').sub (integrable_const c)
  refine ⟨fun X => (n:ℝ)⁻¹ * U X, hU.const_mul _, ?_, ?_⟩
  · filter_upwards [hb', hD.reg n] with X hX hr B hB
    have h4 := compare_weighted hD h t1 hw hn (fun i => ⟨(hr.mem i).1.le, (hr.mem i).2⟩) hN hT hTδ
      hk hX hε hε1 hη hη1 hkη hB
    rw [inv_mul_le_iff₀ hn']
    simp only [U, c]
    linarith
  · have h5 : ∫ X, U X ∂P = ∑ J ∈ Finset.range N, ∫ X, n * optW q t f X N (T*k) J ∂P -
        8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ∫ X, ω J X ∂P) -
        (∑ J ∈ Finset.range N, ∫ X, R J X ∂P) - c := by
      have a1 := integral_sub' ((hA.sub hB).sub hRi') (integrable_const c)
      rw [integral_sub' (hA.sub hB) hRi', integral_sub' hA hB] at a1
      refine a1.trans ?_
      rw [integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_finsetSum _ hV, integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
        integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)]
    have h6 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
    have h7 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
    rw [Finset.card_range, nsmul_eq_mul] at h6 h7
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 8*(T:ℝ)/(ε*η^2) by positivity)
    have hs : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
    set A := (q*t^2)^(2/3:ℝ) * (sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ))
    set V := ∑ J ∈ Finset.range N, ∫ X, n * optW q t f X N (T*k) J ∂P
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun J _ => integral_nonneg fun X =>
      mul_nonneg n.cast_nonneg (optW_nonneg _ _ _)
    have h9 : (A - ς/2) * (n:ℝ)^(1/3:ℝ) ≤ V := by
      rcases le_total (A - ς/2) 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h hs.le).trans hV0
      · rw [le_div_iff₀ hN'] at h3
        have := mul_le_mul_of_nonneg_left hNT h
        linarith
    rw [div_lt_iff₀ hs] at h2
    rw [scaled_eq hn, integral_const_mul, mul_inv_cancel_left₀ hn'.ne', le_div_iff₀ hs, h5]
    have h10 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(N:ℝ)^2 = c := by
      simp only [c]; field_simp; ring
    rw [h10] at h2
    linarith

/-- **The weighted lower bound.** -/
theorem weighted_lower (hD : Dens f g) (h : Allowed f q t) (t1 : t ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ W : (Fin n → ℝ) → ℝ, Integrable W (iidLaw (densLaw f) n) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B → W X ≤ lossW q t f X B) ∧
      (q*t^2)^(2/3:ℝ) * (sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) - ε ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, W X ∂iidLaw (densLaw f) n := by
  set A := (q*t^2)^(2/3:ℝ) * (sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ))
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (mul_nonneg h.q0 (sq_nonneg t)) _)
    (mul_nonneg sharpC_nonneg (intervalIntegral.integral_nonneg_of_forall zero_le_one fun x =>
      Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _))
  let e := min (1/3) (ε/(6*(A+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 6*(e*A) ≤ ε := by
    have h1 : e ≤ ε/(6*(A+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [weighted_factor hD h t1 he (min_le_left _ _) (div_pos hε (by norm_num :
    (0:ℝ) < 44))] with n ⟨W, h1, h2, h3⟩
  have h4 : 0 < 1+3*e := by linarith
  refine ⟨fun X => (1+3*e)⁻¹ * W X, h1.const_mul _, ?_, ?_⟩
  · filter_upwards [h2] with X hX B hB
    rw [inv_mul_le_iff₀ h4]; exact hX B hB
  · rw [integral_const_mul, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ h4]
    refine le_trans ?_ h3
    have := mul_pos he hε
    linarith

end OracleCount.BiasShare
