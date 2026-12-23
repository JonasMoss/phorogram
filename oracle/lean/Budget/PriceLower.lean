module

public import Budget.PriceUpper
public import SharpRisk.LowerBound
import Mathlib.Tactic

/-! # The lower bound for the priced loss

The comparison with a price is summed over the blocks and holds for every partition at once, so it
holds for the infimum. The price adds 3t for each block. This is small for long blocks. The rest is
the proof of `SharpRisk.LowerBound`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {t : ℝ}

/-- The comparison in expectation, with the error in terms of N, n and the parameters. -/
theorem compare_meanP (ht : 0 ≤ t) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g →
    ∀ {ς : ℝ}, 0 < ς → ∃ δ : ℝ, 0 < δ ∧ ∀ (T k : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ → 0 < k →
      0 < ε → ε ≤ 1/3 → η ≤ 1 → 1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ Finset.range (blocks T n), ∫ X, blockP t f X (blocks T n) (T*k) J
          ∂iidLaw (densLaw f) n ≤
        (1+3*ε) * (∫ X, pricedLoss f t X ∂iidLaw (densLaw f) n) +
        8*T/(ε*η^2) * (blocks T n * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k +
          (blocks T n:ℝ)*T/n))) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) + t*(3*blocks T n) := by
  obtain ⟨M, hM, he⟩ := block_errors
  refine ⟨M, hM, fun f g hD ς hς => ?_⟩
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
  have hV : ∀ J ∈ Finset.range N, Integrable (fun X => blockP t f X N (T*k) J) P := fun J hJ =>
    integrable_blockP ht hD hn hm (Finset.mem_range.mp hJ)
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockBounds f X N T k J (ω J X) (R J X) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let c := 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς) +
    t*(3*N)
  have hpt : ∀ᵐ X ∂P, ∑ J ∈ Finset.range N, blockP t f X N (T*k) J ≤
      (1+3*ε) * pricedLoss f t X + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) +
        (∑ J ∈ Finset.range N, R J X) + c := by
    filter_upwards [hb', hD.reg n] with X hX hr
    have hp : 0 < 1+3*ε := by positivity
    have h2 : (∑ J ∈ Finset.range N, blockP t f X N (T*k) J -
        (8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J X) + (∑ J ∈ Finset.range N, R J X) + c)) /
          (1+3*ε) ≤ pricedLoss f t X := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ hp]
      have h3 := compare_sumP ht hD hw hn (fun i => (hr.mem i).1.le) hN hT hTδ hk hX hε hε1 hη hkη
        B.property
      have h4 : 0 ≤ 3*ε*(t*B.1.card) := by positivity
      linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have hω2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  have hA := (integrable_priced ht hD hn).const_mul (1+3*ε)
  have hB := hωi'.const_mul (8*T/(ε*η^2))
  have h2 := integral_mono_ae (integrable_finsetSum _ hV)
    (((hA.add hB).add hRi').add (integrable_const c)) hpt
  rw [integral_finsetSum _ hV, integral_add' ((hA.add hB).add hRi') (integrable_const c),
    integral_add' (hA.add hB) hRi', integral_add' hA hB,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
    integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 hω2
  simp only [c] at h2
  linarith

/-- The lower bound for a density on the line, with a factor close to one. -/
theorem priced_lower_factor (ht : 0 ≤ t) (hD : Dens f g) {ε ς : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
      (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, (∫ x in (0:ℝ)..1, priceD f g t x) - 23*ς ≤
      (1+3*ε) * ((∫ X, pricedLoss f t X ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) := by
  obtain ⟨M, hM, h⟩ := compare_meanP ht
  obtain ⟨δ, hδ, h⟩ := h f g hD hς
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M) hγ hε hς
      (lt_min hδ (show 0 < ς/(t+1) by positivity))
  have e4 : t*3/T ≤ ς := by
    have h1 : 3/(T:ℝ) ≤ ς/(t+1) := hTδ.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 ht
    have h3 : t*(ς/(t+1)) ≤ ς := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    rw [mul_div_assoc]; exact h2.trans h3
  replace hTδ := hTδ.trans (min_le_left _ _)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hlim := ((blockSumP_tendsto ht hD hT0 hk).sub ((blocks_ratio T).const_mul (t*3))).sub
    (errors_tendsto hT0 (8*T/(ε*η^2)) (√(M*T*k))
    ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : (∫ x in (0:ℝ)..1, priceD f g t x) - 23*ς <
      (∫ x in (0:ℝ)..1, priceRisk t |g x| (f x) (1/k) (T*k)) / T - t*3*(1/T) -
        (8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h1 := mesh_geP hD ht hT0 hk
    have h2 : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3, mul_one_div]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, h T k ε η hT hTδ hk hε hε1 hη1 hkη,
    eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT0 hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  refine h1.le.trans ?_
  rw [← mul_div_assoc (t*3), ← sub_div, ← sub_div, ← mul_div_assoc (1+3*ε)]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
      2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
  rw [h3]
  linarith

/-- The lower bound for a density on the line. -/
theorem priced_lower (ht : 0 ≤ t) (hD : Dens f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ x in (0:ℝ)..1, priceD f g t x) - ε ≤
      (∫ X, pricedLoss f t X ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ) := by
  set Λ := ∫ x in (0:ℝ)..1, priceD f g t x
  have hΛ : 0 ≤ Λ := intervalIntegral.integral_nonneg_of_forall zero_le_one
    fun x => priceD_nonneg hD ht x
  let e := min (1/3) (ε/(6*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 6*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(6*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [priced_lower_factor ht hD he (min_le_left _ _) (div_pos hε (by norm_num :
    (0:ℝ) < 46))] with n h1
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

end OracleCount.Budget
