module
public import HaarRisk.ShiftMove
public import Information.Concentration
import Mathlib.Tactic

/-! The expected number of observations near the edges of a grid, a union bound over a
finite family of scores, and a lower bound for the lower integral. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
public section
namespace OracleCount.HaarRisk
open Information

variable {f : ℝ → ℝ} {B s u D : ℝ} {n : ℕ}

private theorem crosses_cover {N : ℕ} (hu : 0 < u) (hN : N*u = 1) (h0 : 0 ≤ s) (hs : s < u)
    (hD : 0 ≤ D) : {x | crosses s u D x = 1} ∩ Ioc 0 1 ⊆
      ⋃ k ∈ Finset.range (N+2), Ico (s+((k:ℝ)-1)*u) (s+((k:ℝ)-1)*u+D) := by
  rintro x ⟨hx,h1,h2⟩
  have hne : ⌊(x-s)/u⌋ ≠ ⌊(x-D-s)/u⌋ := by
    intro h
    simp [crosses, h] at hx
  have hlo : -1 ≤ ⌊(x-s)/u⌋ := by
    rw [Int.le_floor, le_div_iff₀ hu]; push_cast; linarith
  have hhi : ⌊(x-s)/u⌋ < N+1 := by
    rw [Int.floor_lt, div_lt_iff₀ hu]; push_cast; linarith
  have hlt : ⌊(x-D-s)/u⌋ < ⌊(x-s)/u⌋ :=
    lt_of_le_of_ne (Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hu.le)) hne.symm
  rw [Int.floor_lt, div_lt_iff₀ hu] at hlt
  have hle := (le_div_iff₀ hu).mp (Int.floor_le ((x-s)/u))
  simp only [mem_iUnion, Finset.mem_range]
  refine ⟨(⌊(x-s)/u⌋+1).toNat, by omega, ?_⟩
  have hc : (((⌊(x-s)/u⌋+1).toNat : ℕ):ℝ) = ⌊(x-s)/u⌋+1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [hc, add_sub_cancel_right]
  exact ⟨by linarith, by linarith⟩

private theorem crosses_prob [IsProbabilityMeasure (densLaw f)] (hB : ∀ x, f x ≤ B) (hB0 : 0 ≤ B)
    {N : ℕ} (hu : 0 < u) (hN : N*u = 1) (h0 : 0 ≤ s) (hs : s < u) (hD : 0 ≤ D) :
    ∫ x, crosses s u D x ∂densLaw f ≤ B*((N+2)*D) := by
  let E := {x | crosses s u D x = 1}
  have hE : MeasurableSet E := crosses_measurable s u D (measurableSet_singleton 1)
  have e : crosses s u D = E.indicator 1 := by
    ext x
    unfold E
    by_cases h : ⌊(x-s)/u⌋ = ⌊(x-D-s)/u⌋ <;> simp [crosses, indicator, h]
  rw [e, integral_indicator_one hE, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc densLaw f E = ∫⁻ x in E, ENNReal.ofReal (f x) ∂volume.restrict (Ioc 0 1) := by
        rw [densLaw, withDensity_apply _ hE]
    _ ≤ ∫⁻ _ in E, ENNReal.ofReal B ∂volume.restrict (Ioc 0 1) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hB x)
    _ = ENNReal.ofReal B * volume (E ∩ Ioc 0 1) := by
        rw [setLIntegral_const, Measure.restrict_apply hE]
    _ ≤ ENNReal.ofReal B * ∑ k ∈ Finset.range (N+2),
          volume (Ico (s+((k:ℝ)-1)*u) (s+((k:ℝ)-1)*u+D)) := by
        gcongr
        exact (measure_mono (crosses_cover hu hN h0 hs hD)).trans (measure_biUnion_finset_le _ _)
    _ = _ := by
        simp only [Real.volume_Ico, add_sub_cancel_left, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        rw [ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul (by positivity)]
        congr 2
        exact_mod_cast (ENNReal.ofReal_natCast (N+2)).symm

/-- On average at most B(N+2)Dn observations are within D of an edge. -/
theorem crosses_mean [IsProbabilityMeasure (densLaw f)] (hB : ∀ x, f x ≤ B) (hB0 : 0 ≤ B)
    {N : ℕ} (hu : 0 < u) (hN : N*u = 1) (h0 : 0 ≤ s) (hs : s < u) (hD : 0 ≤ D) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => ∑ i, crosses s u D (X i)) (iidLaw (densLaw f) n) ∧
    ∫ X, ∑ i, crosses s u D (X i) ∂iidLaw (densLaw f) n ≤ n*(B*((N+2)*D)) := by
  have hi : Integrable (crosses s u D) (densLaw f) :=
    Integrable.of_bound (crosses_measurable s u D).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (crosses_nonneg _ _ _ _)]; exact crosses_le _ _ _ _)
  have hp (i : Fin n) : MeasurePreserving (fun X : Fin n → ℝ => X i) (iidLaw (densLaw f) n)
      (densLaw f) := measurePreserving_eval (fun _ : Fin n => densLaw f) i
  have hi' (i : Fin n) : Integrable (fun X : Fin n → ℝ => crosses s u D (X i))
      (iidLaw (densLaw f) n) := (hp i).integrable_comp_of_integrable hi
  refine ⟨integrable_finsetSum _ fun i _ => hi' i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi' i]
  have he (i : Fin n) : ∫ X : Fin n → ℝ, crosses s u D (X i) ∂iidLaw (densLaw f) n =
      ∫ x, crosses s u D x ∂densLaw f := by
    have h := integral_map (μ := iidLaw (densLaw f) n) (hp i).measurable.aemeasurable
      (crosses_measurable s u D).aestronglyMeasurable
    rw [(hp i).map_eq] at h
    exact h.symm
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (crosses_prob hB hB0 hu hN h0 hs hD) (Nat.cast_nonneg n)

/-- Union bound for finitely many scores with bounded differences c·m/n, where m³ = n. -/
theorem family_tail {P : Measure ℝ} [IsProbabilityMeasure P] {ι : Type*} (S : Finset ι)
    {G : ι → (Fin n → ℝ) → ℝ} {c m V v : ℝ} (hc : 0 < c) (hm : 0 < m) (hmn : m^3 = n)
    (hG : ∀ i ∈ S, Measurable (G i)) (hb : ∀ i ∈ S, ∃ C, ∀ X, |G i X| ≤ C)
    (hd : ∀ i ∈ S, ∀ (k : Fin n) (X Y : Fin n → ℝ), (∀ j, j ≠ k → X j = Y j) →
      |G i X - G i Y| ≤ c*m/n)
    (hV : ∀ i ∈ S, V ≤ ∫ X, G i X ∂iidLaw P n) (hv : 0 ≤ v) :
    iidLaw P n (⋃ i ∈ S, {X | G i X ≤ V - v}) ≤
      ENNReal.ofReal (S.card * Real.exp (-(2*v^2/c^2)*m)) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h i (hi : i ∈ S) : iidLaw P n {X | G i X ≤ V - v} ≤
      ENNReal.ofReal (Real.exp (-(2*v^2/c^2)*m)) := by
    obtain ⟨C,hC⟩ := hb i hi
    have ht := lower_tail (P := P) (hG i hi) hC (d := c*m/n) (by positivity) (hd i hi) hv
    rw [show -2*v^2/(n*(c*m/n)^2) = -(2*v^2/c^2)*m by rw [← hmn]; field_simp] at ht
    rw [measureReal_def, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (Real.exp_pos _).le] at ht
    refine (measure_mono ?_).trans ht
    intro X hX
    exact le_trans hX (sub_le_sub_right (hV i hi) v)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- A bound off a small measurable set passes to the lower integral. L need not be measurable. -/
theorem lower_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) {L : Ω → ℝ≥0∞} {v : ℝ≥0∞} (h : ∀ x ∉ A, v ≤ L x) :
    v * (1 - μ A) ≤ ∫⁻ x, L x ∂μ := by
  rw [← prob_compl_eq_one_sub hA, ← lintegral_indicator_const hA.compl]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ A
  · simp [hx]
  · simpa [hx] using h x hx

end OracleCount.HaarRisk
