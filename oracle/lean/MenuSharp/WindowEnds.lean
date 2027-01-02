module

public import MenuSharp.WindowMean
public import MenuSharp.Equi
public import MenuSharp.PatternLoss
import Mathlib.Tactic

/-! # The highest point of a window is seldom near its ends

`ends_mean`: the probability that a window passes its level with the highest point within K steps of
an end is small against the length of the window. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The highest point is near an end. -/
def Ends (n K : ℕ) : Set (ℕ → ℝ) := {s | ∃ j ∈ Finset.range (n+1), Peak n j s ∧ ¬ (K ≤ j ∧ K ≤ n-j)}

theorem ends_measurable (n K : ℕ) : MeasurableSet (Ends n K) := by
  have e : Ends n K = ⋃ j ∈ Finset.range (n+1), ({s | Peak n j s} ∩ {_s | ¬ (K ≤ j ∧ K ≤ n-j)}) := by
    ext s; simp only [Ends, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun j _ => (peak_measurable n j).inter (MeasurableSet.const _)

theorem ends_prob {n h K : ℕ} (hn : h + K ≤ n) : gaussLaw.real (Ends n K) ≤ 2*K*upR h := by
  classical
  refine le_trans ?_ (ends_small hn)
  have e : Ends n K = ⋃ j ∈ Finset.range (n+1), ({s | Peak n j s} ∩ {_s | ¬ (K ≤ j ∧ K ≤ n-j)}) := by
    ext s; simp only [Ends, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  by_cases h1 : K ≤ j ∧ K ≤ n-j
  · rw [ite_eq_left h1, mul_zero]
    have : {s : ℕ → ℝ | Peak n j s} ∩ {_s | ¬ (K ≤ j ∧ K ≤ n-j)} = ∅ := by
      ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]; tauto
    rw [this, measureReal_empty]
  · rw [ite_eq_right h1, mul_one]
    refine (measureReal_mono inter_subset_left (measure_ne_top _ _)).trans ?_
    rw [measureReal_def, peak_prob (by have := Finset.mem_range.1 hj; omega), ENNReal.toReal_mul]
    rfl

theorem weight_sq : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∃ D : (ℕ → ℝ) → ℝ, Measurable D ∧
    Integrable D gaussLaw ∧ ∫ s, D s ∂gaussLaw ≤ C*(N:ℝ)^2 ∧ ∀ s, (countWeight N s)^2 ≤ D s := by
  obtain ⟨C, hC, H⟩ := osc_four
  refine ⟨81*(1+C), by positivity, fun N hN => ?_⟩
  obtain ⟨i1, i2⟩ := H N hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hs := Real.sqrt_pos.2 hN0
  have e1 : √(N:ℝ)^2 = N := Real.sq_sqrt hN0.le
  refine ⟨fun s => 81*((N:ℝ)^2 + (osc N s)^4), ?_, ((integrable_const _).add i1).const_mul _, ?_,
    fun s => ?_⟩
  · exact (((osc_measurable N).pow_const 4).const_add _).const_mul _
  · rw [integral_const_mul, integral_add (integrable_const _) i1]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  · have hw : 0 ≤ osc N s/√N := div_nonneg (osc_nonneg N s) hs.le
    have h1 := countWeight_le (N := N) (s := s) (r := √(N:ℝ))
      (Real.one_le_sqrt.2 (by exact_mod_cast hN))
      (w := osc N s/√N) (by field_simp) hw
    have h2 := countWeight_nonneg N s
    have h3 := four_le hw
    have h4 : (osc N s/√N)^4*(N:ℝ)^2 = (osc N s)^4 := by
      rw [div_pow, show √(N:ℝ)^4 = (√(N:ℝ)^2)^2 by ring, e1]; field_simp
    rw [e1] at h1
    calc (countWeight N s)^2 ≤ (N*(1+2*(osc N s/√N))^2)^2 := by gcongr
      _ = (N:ℝ)^2*(1+2*(osc N s/√N))^4 := by ring
      _ ≤ (N:ℝ)^2*(81*(1+(osc N s/√N)^4)) := by gcongr
      _ = 81*((N:ℝ)^2 + (osc N s/√N)^4*(N:ℝ)^2) := by ring
      _ = _ := by rw [h4]

/-- The weighted probability is small against N. -/
theorem ends_weight (K : ℕ) {y : ℝ} (hy : 0 < y) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → 1 ≤ N →
    ∫⁻ s, ENNReal.ofReal ((Ends (N-1) K).indicator (fun _ => 1) s * countWeight N s) ∂gaussLaw ≤
      ENNReal.ofReal (y*N) := by
  obtain ⟨C, hC, H⟩ := weight_sq
  -- B = C/(2y)
  have hp : 0 < y^2/(C*(2*K+1)) := by positivity
  obtain ⟨h, hh⟩ := (upR_tendsto.eventually (gt_mem_nhds hp)).exists
  refine ⟨h+K+1, fun N hN hN1 => ?_⟩
  obtain ⟨D, d1, d2, d3, d4⟩ := H N hN1
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hP := ends_prob (n := N-1) (h := h) (K := K) (by omega)
  set A := Ends (N-1) K
  have mA : MeasurableSet A := ends_measurable _ _
  have iA : Integrable (A.indicator fun _ => (1:ℝ)) gaussLaw := (integrable_const _).indicator mA
  have hBN : 0 < C*N/(2*y) := by positivity
  have pt (s : ℕ → ℝ) : A.indicator (fun _ => (1:ℝ)) s * countWeight N s ≤
      C*N/(2*y)*A.indicator (fun _ => 1) s + y/(2*C*N)*D s := by
    have hD : 0 ≤ D s := (sq_nonneg _).trans (d4 s)
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs, one_mul, mul_one]
      have h1 : y/(2*C*N)*(countWeight N s)^2 ≤ y/(2*C*N)*D s := by gcongr; exact d4 s
      have h2 : C*N/(2*y) + y/(2*C*N)*(countWeight N s)^2 - countWeight N s =
          (C*N - y*countWeight N s)^2/(2*y*C*N) := by field_simp; ring
      have h3 : 0 ≤ (C*N - y*countWeight N s)^2/(2*y*C*N) := by positivity
      linarith
    · rw [indicator_of_notMem hs, zero_mul, mul_zero, zero_add]; positivity
  refine (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (pt s)).trans ?_
  have i3 : Integrable (fun s => C*N/(2*y)*A.indicator (fun _ => (1:ℝ)) s + y/(2*C*N)*D s) gaussLaw :=
    (iA.const_mul _).add (d2.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ fun s => by
    have h1 : 0 ≤ A.indicator (fun _ => (1:ℝ)) s := indicator_nonneg (fun _ _ => zero_le_one) s
    have h2 : 0 ≤ D s := (sq_nonneg _).trans (d4 s)
    simp only [Pi.zero_apply]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (iA.const_mul _) (d2.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_const _ mA, smul_eq_mul, mul_one]
  have h4 : gaussLaw.real A ≤ y^2/C := by
    refine hP.trans ?_
    have h5 : (2*K:ℝ)*upR h ≤ (2*K+1)*(y^2/(C*(2*K+1))) := by
      have := (upR_pos h).le
      gcongr; linarith
    refine h5.trans (le_of_eq ?_); field_simp
  calc C*N/(2*y)*gaussLaw.real A + y/(2*C*N)*∫ s, D s ∂gaussLaw
      ≤ C*N/(2*y)*(y^2/C) + y/(2*C*N)*(C*(N:ℝ)^2) := by gcongr
    _ = _ := by field_simp; ring

/-- **The highest point is seldom near an end** in a window that passes its level. -/
theorem ends_mean : ∀ Kw w Y : ℝ, 0 < Kw → 0 < w → 0 < Y → ∀ K : ℕ, ∀ y : ℝ, 0 < y → ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (a : ℕ) (m : (ℕ → ℝ) → ℝ),
      0 < δ → δ ≤ δ₀ → Even a → Measurable m →
      (∀ g, Quiet δ Y a g → m g < high a N g → Under δ Kw w a N g) →
        gaussLaw {g | m g < high a N g ∧ stepsFrom a g ∈ Ends (N-1) K} ≤ ENNReal.ofReal (y*(N*δ)) := by
  classical
  intro Kw w Y hKw hw hY K y hy
  obtain ⟨K₁, δ₁, hK₁, hδ₁, count⟩ := under_count Kw w hKw hw
  obtain ⟨δ₂, hδ₂, quiet⟩ := quiet_prob Y hY
  obtain ⟨N₀, H⟩ := ends_weight K (y := y/(2*K₁)) (by positivity)
  refine ⟨N₀, fun N hN₀ hN hN2 => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨min (min δ₁ δ₂) (min 1 (y*N/2)), by positivity, fun δ a m hδ hδ₀ ha hm hU => ?_⟩
  have d1 : δ ≤ δ₁ := hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ ≤ δ₂ := hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ ≤ 1 := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ ≤ y*N/2 := hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  set A := Ends (N-1) K
  have mA : MeasurableSet A := ends_measurable _ _
  let E : Set (ℕ → ℝ) := {g | m g < high a N g ∧ stepsFrom a g ∈ A}
  have mE : MeasurableSet E := (measurableSet_lt hm (high_measurable a N)).inter
    ((steps_measurable a) mA)
  have hA (s s' : ℕ → ℝ) (h : ∀ l < N, s l = s' l) : s ∈ A → s' ∈ A := by
    have h1 : ∀ i ≤ N-1, MeshExcess.psum s i = MeshExcess.psum s' i := fun i hi =>
      Finset.sum_congr rfl fun l hl => h l (by have := Finset.mem_range.1 hl; omega)
    rintro ⟨j, hj, ⟨h2, h3⟩, h4⟩
    exact ⟨j, hj, ⟨h2, fun i hi => by rw [← h1 i hi, ← h1 j h2]; exact h3 i hi⟩, h4⟩
  have h1 := PhiFinite.split_count (F := E.indicator 1) (f := A.indicator fun _ => 1) (u := fun _ => 0)
    (fun F => count δ a N F hδ d1 ha hN hN2) (quiet δ a hδ d2) hδ (measurable_const.indicator mA)
    (fun s => indicator_nonneg (fun _ _ => zero_le_one) s)
    (fun s s' hs => ?_) (integrable_const _) measurable_const (fun _ => le_rfl)
    (fun g hg => ?_) (fun g => ?_) (c := 0) (by simp)
  · rw [lintegral_indicator_one mE] at h1
    refine h1.trans ((add_le_add (mul_le_mul' le_rfl (H N hN₀ hN)) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : K₁*δ*(y/(2*K₁)*N) = y*(N*δ)/2 := by field_simp
    have h3 : δ^2*(0+1) ≤ y*(N*δ)/2 := by nlinarith
    linarith
  · by_cases h3 : s ∈ A
    · rw [indicator_of_mem h3, indicator_of_mem (hA s s' hs h3)]
    · rw [indicator_of_notMem h3, indicator_of_notMem fun h4 =>
        h3 (hA s' s (fun l hl => (hs l hl).symm) h4)]
  · by_cases h2 : g ∈ E
    · have h3 : g ∈ {g | Under δ Kw w a N g} := hU g hg h2.1
      rw [indicator_of_mem h2, indicator_of_mem h3, indicator_of_mem (show stepsFrom a g ∈ A from h2.2)]
      simp
    · rw [indicator_of_notMem h2]; exact bot_le
  · have h2 : (1:ℝ) ≤ δ^2*0 + 1/δ^2 := by
      rw [mul_zero, zero_add, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_one₀ hδ.le d3
    refine (indicator_le_self' (fun _ _ => zero_le_one) g).trans ?_
    exact ENNReal.ofReal_one.ge.trans (ENNReal.ofReal_le_ofReal h2)

end OracleCount.MenuSharp
