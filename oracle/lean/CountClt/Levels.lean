module

public import CountClt.PoissonWindow
import CountClt.Covariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Moments from a sequence of levels

D is bounded by U k outside the event F k, for k = 0, 1, …, N, and F N is empty. Then the moments of
D are at most a sum over k of Pr(F k)^{1/2} times a norm of U (k+1). -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- The Cauchy-Schwarz inequality for an event. -/
theorem event_moment [IsProbabilityMeasure Q] {U : Ω → ℝ} {A : ℕ → ℝ} (hU : Moments Q U A)
    {F : Set Ω} (hF : MeasurableSet F) {p : ℝ} (hp : Q.real F ≤ p) (r : ℕ) :
    ∫ ω, F.indicator (fun ω => U ω ^ r) ω ∂Q ≤ √p * √(A (2*r)) := by
  have m1 : MemLp (F.indicator fun _ => (1:ℝ)) 2 Q := (memLp_const 1).indicator hF.nullMeasurableSet
  have m2 : MemLp (fun ω => U ω ^ r) 2 Q := by
    refine (memLp_two_iff_integrable_sq (hU.meas.pow_const r).aestronglyMeasurable).mpr ?_
    refine (hU.int (r*2)).congr (ae_of_all _ fun ω => ?_)
    simp only [pow_mul]
  have h := cauchy_schwarz m1 m2
  have e1 : ∫ ω, F.indicator (fun _ => (1:ℝ)) ω ^ 2 ∂Q = Q.real F := by
    rw [← integral_indicator_one hF]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ F <;> simp [hω]
  have e2 : ∫ ω, (U ω ^ r) ^ 2 ∂Q ≤ A (2*r) := by
    refine le_trans (le_of_eq ?_) (hU.le (2*r))
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [← pow_mul, mul_comm]
  have e3 : (fun ω => F.indicator (fun _ => (1:ℝ)) ω * U ω ^ r) = F.indicator fun ω => U ω ^ r := by
    ext ω; by_cases hω : ω ∈ F <;> simp [hω]
  rw [e1, e3] at h
  have hp0 : 0 ≤ p := measureReal_nonneg.trans hp
  rw [← Real.sqrt_mul hp0]
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  exact mul_le_mul hp e2 (integral_nonneg fun ω => sq_nonneg _) hp0

/-- **Moments from levels.** D is zero outside F k for the first levels k ≤ h. -/
theorem levels [IsProbabilityMeasure Q] {D : Ω → ℝ} (hD : Measurable D) {F : ℕ → Set Ω}
    {U : ℕ → Ω → ℝ} {A : ℕ → ℕ → ℝ} {p : ℕ → ℝ} {N h r : ℕ} (hr : r ≠ 0)
    (hU : ∀ k ≤ N, Moments Q (U k) (A k)) (hN : F N = ∅) (hp : ∀ k ≤ N, Q.real (F k) ≤ p k)
    (h1 : ∀ k ≤ N, ∀ᵐ ω ∂Q, ω ∉ F k → |D ω| ≤ U k ω)
    (h0 : ∀ k ≤ N, k ≤ h → ∀ ω ∉ F k, D ω = 0) :
    Integrable (fun ω => |D ω|^r) Q ∧
      ∫ ω, |D ω|^r ∂Q ≤ ∑ k ∈ Finset.Ico h N, √(p k) * √(A (k+1) (2*r)) := by
  let F' (k : ℕ) := toMeasurable Q (F k)
  have mF (k) : MeasurableSet (F' k) := measurableSet_toMeasurable _ _
  have pF (k) (hk : k ≤ N) : Q.real (F' k) ≤ p k := by
    simp only [F', Measure.real, measure_toMeasurable]; exact hp k hk
  let V (ω : Ω) : ℝ := ∑ k ∈ Finset.Ico h N, (F' k).indicator (fun ω => U (k+1) ω ^ r) ω
  have iV (k) (hk : k ∈ Finset.Ico h N) :
      Integrable ((F' k).indicator fun ω => U (k+1) ω ^ r) Q :=
    ((hU (k+1) (Finset.mem_Ico.mp hk).2).int r).indicator (mF k)
  have hV : Integrable V Q := integrable_finsetSum _ iV
  have hle : ∀ᵐ ω ∂Q, |D ω|^r ≤ V ω := by
    have h1' : ∀ᵐ ω ∂Q, ∀ k, k ≤ N → ω ∉ F k → |D ω| ≤ U k ω := by
      rw [ae_all_iff]; intro k
      by_cases hk : k ≤ N
      · filter_upwards [h1 k hk] with ω hω _ using hω
      · exact ae_of_all _ fun ω h => absurd h hk
    filter_upwards [h1'] with ω hω
    have nn (k) (hk : k ∈ Finset.Ico h N) :
        0 ≤ (F' k).indicator (fun ω => U (k+1) ω ^ r) ω :=
      indicator_nonneg (fun ω _ => pow_nonneg ((hU (k+1) (Finset.mem_Ico.mp hk).2).nonneg ω) r) ω
    by_cases hz : D ω = 0
    · rw [hz, abs_zero, zero_pow hr]; exact Finset.sum_nonneg nn
    classical
    have hex : ∃ k, ω ∉ F k := ⟨N, by simp [hN]⟩
    have hkN : Nat.find hex ≤ N := Nat.find_min' hex (by simp [hN])
    have hk := Nat.find_spec hex
    have hh : h < Nat.find hex := by
      by_contra hlt; exact hz (h0 _ hkN (not_lt.mp hlt) ω hk)
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m+1 := ⟨Nat.find hex - 1, by omega⟩
    have hmF : ω ∈ F m := not_not.mp (Nat.find_min hex (by omega : m < Nat.find hex))
    have hmI : m ∈ Finset.Ico h N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    refine le_trans ?_ (Finset.single_le_sum nn hmI)
    rw [indicator_of_mem (subset_toMeasurable _ _ hmF)]
    have h2 := hω _ hkN hk
    rw [hm] at h2
    exact pow_le_pow_left₀ (abs_nonneg _) h2 r
  have iD : Integrable (fun ω => |D ω|^r) Q := by
    refine hV.mono' (hD.norm.pow_const r).aestronglyMeasurable ?_
    filter_upwards [hle] with ω hω
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨iD, (integral_mono_ae iD hV hle).trans ?_⟩
  rw [integral_finsetSum _ iV]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_Ico.mp hk
  exact event_moment (hU _ hk'.2) (mF k) (pF k hk'.2.le) r

/-- The sums over the levels converge. -/
theorem level_summable {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Summable fun k : ℕ => ((k:ℝ)+1)^m * Real.exp (-(c*√k)) := by
  have h1 : Tendsto (fun x : ℝ => (x^2+1)^(m+2) * Real.exp (-(c*x))) atTop (nhds 0) := by
    have h2 (j : ℕ) : Tendsto (fun x : ℝ => x^j * Real.exp (-c*x)) atTop (nhds 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j:ℝ) c hc
    have e : (fun x : ℝ => (x^2+1)^(m+2) * Real.exp (-(c*x))) = fun x =>
        ∑ j ∈ Finset.range (m+2+1), ((m+2).choose j : ℝ) * (x^(2*j) * Real.exp (-c*x)) := by
      ext x
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, pow_mul]; ring_nf
    rw [e]
    have := tendsto_finsetSum (Finset.range (m+2+1)) fun j _ =>
      (h2 (2*j)).const_mul ((m+2).choose j : ℝ)
    simpa using this
  have h3 : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h4 := (h1.comp h3).eventually_le_const zero_lt_one
  have h5 : Summable fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_norm_bounded_eventually_nat h5 ?_
  filter_upwards [h4] with k hk
  simp only [Function.comp, Real.sq_sqrt (Nat.cast_nonneg k)] at hk
  rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
  calc _ = ((k:ℝ)+1)^(m+2) * Real.exp (-(c*√k)) := by ring
    _ ≤ 1 := hk

end OracleCount.CLT
