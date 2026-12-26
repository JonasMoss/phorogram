module

public import PseudoRegular.RunMean
public import PseudoRegular.RunSum
public import SharpRisk.LowerBound
import Mathlib.Tactic

/-! # The run-priced lower bound from the block comparison

The mesh is chosen after fixing all error tolerances. Each block pays at most
six additional run prices, whose aggregate contribution is negligible for long blocks. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {t : ℝ}

local instance : Nonempty {B : Bins // FreePartition B} := by
  obtain ⟨B,hB,_⟩ := feasible one_pos
  exact ⟨B,hB⟩

/-- The comparison in expectation, with the error in terms of N, n and the parameters. -/
theorem compare_meanU (ht : 0 ≤ t) (hD : Dens f g) (herr : RunErrors t f g) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ {ς : ℝ}, 0 < ς → ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ →
      0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ Finset.range (blocks T n), ∫ X, blockU t f X (blocks T n) (T*k) J
          ∂iidLaw (densLaw f) n ≤
        (1+3*ε) * (∫ X, runPricedLoss f t X ∂iidLaw (densLaw f) n) +
        blocks T n * (T*ς) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) + t*(6*blocks T n) := by
  obtain ⟨M, hM, he⟩ := herr
  refine ⟨M, hM, fun {ς} hς => ?_⟩
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  refine ⟨δ, hδ, fun T ε η hT hTδ hε hε1 hη hη1 => ?_⟩
  obtain ⟨k, hk, hek⟩ := he T ε η ς hT hε hε1 hη hη1 hς
  refine ⟨k, hk, ?_⟩
  have hT0 : 0 < T := by omega
  have := hD.prob
  filter_upwards [hek, eventually_gt_atTop 0] with n h1 hn
  have hN := blocks_pos hT0 hn
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  choose! ω R hω hR hωi hRi hb hωe hRe using h1
  set P := iidLaw (densLaw f) n
  have hV : ∀ J ∈ Finset.range N, Integrable (fun X => blockU t f X N (T*k) J) P := fun J hJ =>
    integrable_blockU ht hD hn hm (Finset.mem_range.mp hJ)
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockGood t f g X N T k J ε η (ω J X) (R J X) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [hb J hJ] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let c := 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς) +
    t*(6*N)
  have hpt : ∀ᵐ X ∂P, ∑ J ∈ Finset.range N, blockU t f X N (T*k) J ≤
      (1+3*ε) * runPricedLoss f t X + (∑ J ∈ Finset.range N, ω J X) +
        (∑ J ∈ Finset.range N, R J X) + c := by
    filter_upwards [hb', hD.reg n] with X hX hr
    have hp : 0 < 1+3*ε := by positivity
    have h2 : (∑ J ∈ Finset.range N, blockU t f X N (T*k) J -
        ((∑ J ∈ Finset.range N, ω J X) + (∑ J ∈ Finset.range N, R J X) + c)) /
          (1+3*ε) ≤ runPricedLoss f t X := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ hp]
      have h3 := compare_sumU ht hD hw hn (fun i => (hr.mem i).1.le) hN hT hTδ hk hX
        B.property
      have h4 : 0 ≤ 3*ε*(t*runs B.1) := by positivity
      linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have hA := (integrable_runPriced ht hD hn).const_mul (1+3*ε)
  have hB := hωi'
  have h2 := integral_mono_ae (integrable_finsetSum _ hV)
    (((hA.add hB).add hRi').add (integrable_const c)) hpt
  rw [integral_finsetSum _ hV, integral_add' ((hA.add hB).add hRi') (integrable_const c),
    integral_add' (hA.add hB) hRi', integral_add' hA hB,
    integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ),
    integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)] at h2
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hωe J (Finset.mem_range.mp hJ)
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => hRe J (Finset.mem_range.mp hJ)
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  simp only [c] at h2
  linarith

/-- The lower bound for a density on the line, with a factor close to one. -/
theorem runPriced_lower_factor (ht : 0 ≤ t) (hD : Dens f g) (herr : RunErrors t f g) {ε ς : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
      (hς : 0 < ς) :
    ∀ᶠ n : ℕ in atTop, (∫ x in (0:ℝ)..1, runD f g t x) - 23*ς ≤
      (1+3*ε) * ((∫ X, runPricedLoss f t X ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) := by
  obtain ⟨M, hM, h⟩ := compare_meanU ht hD herr
  obtain ⟨δ, hδ, h⟩ := h hς
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, _, η, hT, _, hη, hη1, _, hTδ, _, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M) hγ hε hς
      (lt_min hδ (show 0 < ς/(2*t+1) by positivity))
  have e4 : 2*t*3/T ≤ ς := by
    have h1 : 3/(T:ℝ) ≤ ς/(2*t+1) := hTδ.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*t)
    have h3 : 2*t*(ς/(2*t+1)) ≤ ς := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    rw [mul_div_assoc]; exact h2.trans h3
  replace hTδ := hTδ.trans (min_le_left _ _)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  obtain ⟨k, hk, hcomp⟩ := h T ε η hT hTδ hε hε1 hη hη1
  have hlim := ((blockSumU_tendsto ht hD hT0 hk).sub ((blocks_ratio T).const_mul (2*t*3))).sub
    (errors_tendsto hT0 1 1 (T*ς) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : (∫ x in (0:ℝ)..1, runD f g t x) - 23*ς <
      (∫ x in (0:ℝ)..1, runRisk t |g x| (f x) (1/k) (T*k)) / T - 2*t*3*(1/T) -
        (1 * (1 * (T*ς)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h1 := mesh_geU hD ht hT0 hk
    have h2 : 1 * (1 * (T*ς)) / T = ς := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3, mul_one_div]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, hcomp,
    eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT0 hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  refine h1.le.trans ?_
  rw [← mul_div_assoc (2*t*3), ← sub_div, ← sub_div, ← mul_div_assoc (1+3*ε)]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
      2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
  rw [h3]
  have hex : 0 ≤ (blocks T n:ℝ)*((blocks T n:ℝ)*T/n) := by positivity
  linarith

/-- The lower bound for a density on the line. -/
theorem runPriced_lower (ht : 0 ≤ t) (hD : Dens f g) (herr : RunErrors t f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ x in (0:ℝ)..1, runD f g t x) - ε ≤
      (∫ X, runPricedLoss f t X ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ) := by
  set Λ := ∫ x in (0:ℝ)..1, runD f g t x
  have hΛ : 0 ≤ Λ := intervalIntegral.integral_nonneg_of_forall zero_le_one
    fun x => runD_nonneg hD ht x
  let e := min (1/3) (ε/(6*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 6*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(6*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [runPriced_lower_factor ht hD herr he (min_le_left _ _) (div_pos hε (by norm_num :
    (0:ℝ) < 46))] with n h1
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

end OracleCount.PseudoRegular
