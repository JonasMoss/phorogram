module

public import TameBins.ZoneMapMain
public import TameBins.ZoneCutsUnits
public import TameBins.GapCuts
import Mathlib.Tactic

/-!
# A row of blocks in a zone has a cut

`zoneCuts_poisson`: in the Poisson model, off an event of the data in the zone with a probability of
at most `C exp (-c √k)`, a part of a zone with `k` units has a cut. By `zoneMap` a zone is a part of a
density of one class, and `Rigid.exists_row` gives a cut for this density, with constants for the
class. The event that there is no cut need not be measurable. As it depends on the data in the zone
only, it lies in an event of the data in the zone with the same bound (`local_hull`). So
`transfer_window` takes the bound to exactly `n` observations (`zoneCuts`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Zone
open OracleCount (Batch poissonSample H1Density densLaw countIn draw iidLaw measurable_draw)
open OracleCount.CLT
open Rigid (LocalCut)
namespace Cut

/-- The samples with the field of the data in `A`. -/
def Local (_ : Set ℝ) : Type := Batch

instance (A : Set ℝ) : MeasurableSpace (Local A) := countField A

/-- **A hull in the field of the data in `A`.** Let the set `F'` have at most the probability `β`,
for all variables with the law of the counts. Let `F` be a set such that all samples with the same
data in `A` as a sample in `F` are in `F'`. Then `F` lies in an event of the data in `A` with a
probability of at most `β`. No set needs to be measurable. -/
theorem local_hull {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ} {A : Set ℝ} {β : ℝ}
    (hA : MeasurableSet A) {F F' : Set Batch}
    (hF' : ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (W : Ω → Batch), HasCounts Q W ν n → Q.real {ω | W ω ∈ F'} ≤ β)
    (hF : ∀ w ∈ F, ∀ w' : Batch,
      (∀ S, MeasurableSet S → S ⊆ A → countIn S w' = countIn S w) → w' ∈ F') :
    ∃ E, MeasurableSet[countField A] E ∧ F ⊆ E ∧ (poissonSample ν n).real E ≤ β := by
  set P := poissonSample ν n
  let Q₁ : Measure (Local A) := P.trim (countField_le A)
  have tr {E : Set Batch} (hE : MeasurableSet[countField A] E) : Q₁ E = P E :=
    trim_measurableSet_eq (countField_le A) hE
  have : IsProbabilityMeasure Q₁ := ⟨by rw [← measure_univ (μ := P)]; exact tr MeasurableSet.univ⟩
  let W (ω : Local A × Batch) : Batch := mix A ((ω.1 : Batch), ω.2)
  have hW : Measurable[_, countField (Ico 0 1)] W := by
    refine measurable_comap_iff.mpr (Measurable.of_eval fun S => ?_)
    change Measurable fun ω : Local A × Batch => countIn S.1 (mix A ((ω.1 : Batch), ω.2))
    simp only [countIn_mix]
    have k1 : Measurable fun w : Local A => countIn (S.1 ∩ A) (w : Batch) :=
      countIn_field (S.2.1.inter hA) inter_subset_right
    exact (k1.comp measurable_fst).add
      ((OracleCount.measurable_countIn (S.2.1.inter hA.compl)).comp measurable_snd)
  have hc : HasCounts (Q₁.prod P) W ν n := by
    refine ⟨hW, fun E hE => ?_⟩
    have h1 : SameOn A ν ν := fun _ _ _ => rfl
    have h2 := h1.couple hA n
    have e1 : MeasurableSet (W ⁻¹' E) := hW hE
    have e2 : MeasurableSet (mix A ⁻¹' E) := h2.1 hE
    rw [← h2.2 E hE, Measure.prod_apply_symm e1, Measure.prod_apply_symm e2]
    exact lintegral_congr fun v => tr (measurable_mix_left hA _ v hE)
  have h1 := hF' (Q₁.prod P) W hc
  set B := {ω | W ω ∈ F'}
  set M := toMeasurable (Q₁.prod P) B
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have h2 : ∫⁻ v, Q₁ ((fun w => (w, v)) ⁻¹' M) ∂P = (Q₁.prod P) B := by
    rw [← Measure.prod_apply_symm hM, measure_toMeasurable]
  obtain ⟨v, hv⟩ := exists_le_lintegral (μ := P)
    (measurable_measure_prodMk_right (μ := Q₁) hM).aemeasurable
  rw [h2] at hv
  have hE : MeasurableSet[countField A] ((fun w : Local A => (w, v)) ⁻¹' M) :=
    measurable_prodMk_right hM
  refine ⟨(fun w : Local A => (w, v)) ⁻¹' M, hE, fun w hw => ?_, ?_⟩
  · refine subset_toMeasurable (Q₁.prod P) B (hF w hw _ fun S _ hS => ?_)
    rw [countIn_mix, inter_eq_left.mpr hS,
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right_iff_subset.mpr hS)]
    simp [countIn]
  · refine le_trans ?_ h1
    rw [Measure.real, ← tr hE]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hv

/-- **From the Poisson model to a fixed size**, for an event of the data in `S`. -/
theorem transfer_event {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Set ℝ), MeasurableSet S → δ ≤ 1 - μ.real S →
      ∀ E : Set Batch, MeasurableSet[countField S] E →
        (iidLaw μ n).real {X | draw n X ∈ E} ≤ C * (poissonSample μ n).real E := by
  obtain ⟨C, hC, h⟩ := Normal.transfer_window hδ
  refine ⟨C, hC, h.mono fun n h μ _ S hS hδS E hE => ?_⟩
  have hE' : MeasurableSet E := countField_le _ _ hE
  have h1 := h μ S hS hδS (E.indicator fun _ => 1) (by
    let _ : MeasurableSpace Batch := countField S
    exact measurable_const.indicator hE) (indicator_nonneg fun _ _ => zero_le_one)
    ((integrable_const (1 : ℝ)).indicator hE')
  rw [integral_indicator_const _ hE', smul_eq_mul, mul_one] at h1
  have h2 := integral_indicator_const (μ := iidLaw μ n) (1 : ℝ) (measurable_draw n hE')
  rw [smul_eq_mul, mul_one] at h2
  exact h2.symm.trans_le h1

end Cut

/-- **Cuts in a zone, in the Poisson model.** Let `[p₀,q₀]` be a part of the zone with `k` units. Off
an event of the data in the zone with a probability of at most `C exp (-c √k)` there is a cut in it
for all problems on intervals between `[p₀,q₀]` and the zone: all best partitions have this knot,
with its left count. The size `n` may be any positive number, and the zone may have any probability.
`Map.cuts_of_localCut` and `Map.add_of_localCut` are the consequences for best parts of histograms
and for the counts. -/
theorem zoneCuts_poisson : ∃ C c K₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (f : ℝ → ℝ) (φ s a b : ℝ) (n : ℕ), Density f → 0 < n → IsZone f φ s a b →
      K₀ ≤ units n φ s a b → ∀ p₀ q₀ : ℝ, a ≤ p₀ → p₀ < q₀ → q₀ ≤ b →
        ∃ Bad : Set Batch, MeasurableSet[countField (Ico a b)] Bad ∧
          (poissonSample (law f) n).real Bad ≤
            C * Real.exp (-(c * √(units n φ s p₀ q₀))) ∧
          ∀ w ∉ Bad, ∃ τ, LocalCut f n w a b p₀ q₀ τ := by
  obtain ⟨lo, hi, Λ, κ, c, C, K₀, hlo, hhi, hκ, hΛ, hc, hmap⟩ := zoneMap
  obtain ⟨d, C₀, c₀, hd, hC₀, hc₀, hrow⟩ := Rigid.exists_row (S := Λ) hlo hhi hκ hΛ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hrow
  set c' := c₀ * √c with hc'
  have hc'0 : 0 < c' := mul_pos hc₀ (Real.sqrt_pos.2 hc)
  refine ⟨max C₀ (Real.exp (c' * √(d / c))), c', max K₀ ((N : ℝ) ^ (1 / 3 : ℝ) / c),
    lt_max_of_lt_left hC₀, hc'0, fun f φ s a b n hf hn h hK p₀ q₀ hp hpq hq => ?_⟩
  obtain ⟨hK, hK2⟩ := max_le_iff.1 hK
  have := hf.prob
  have hU := unit_pos hn h.pos h.slope_pos
  have hu0 : 0 ≤ units n φ s p₀ q₀ := div_nonneg (sub_pos.2 hpq).le hU.le
  -- short intervals
  rcases lt_or_ge (c * units n φ s p₀ q₀) d with hshort | hlong
  · refine ⟨univ, MeasurableSet.univ, measureReal_le_one.trans ?_, fun w hw =>
      absurd (mem_univ w) hw⟩
    have h1 : units n φ s p₀ q₀ ≤ d / c := by rw [le_div_iff₀ hc]; linarith
    calc (1 : ℝ) = Real.exp (c' * √(d / c)) * Real.exp (-(c' * √(d / c))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := by gcongr; exact le_max_right _ _
  obtain ⟨g, n', t, σ, hB, hg, hd1, hk, hn', hσ, h0, h1, he, e1, -, e3⟩ :=
    hmap f φ s a b n hn h hK
  have P : Map.Part f g n n' t σ a b := ⟨hn, hn', hσ, h.lt, h0, h1, he⟩
  have := hd1.prob
  have hm := (zoom_mono (t := t) hσ).monotone
  have hNn : N ≤ n' := by
    have k1 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n' : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hc] at hK2; linarith
    exact_mod_cast (Real.rpow_le_rpow_iff N.cast_nonneg n'.cast_nonneg (by norm_num)).1 k1
  have hlen : c * units n φ s p₀ q₀ ≤
      (n' : ℝ) ^ (1 / 3 : ℝ) * (t + σ * q₀ - (t + σ * p₀)) := by
    have e : (n' : ℝ) ^ (1 / 3 : ℝ) * (t + σ * q₀ - (t + σ * p₀)) =
        units n φ s p₀ q₀ * (σ * unit n φ s * (n' : ℝ) ^ (1 / 3 : ℝ)) := by
      rw [units]; field_simp; ring
    rw [e, mul_comm c]
    exact mul_le_mul_of_nonneg_left e1 hu0
  -- a set of samples `v` for `g` is bad if no sample `w` with the moved data `v` has a cut
  obtain ⟨E, hE, hFE, hEle⟩ := Cut.local_hull (ν := densLaw g) (n := n')
    (A := Ico (t + σ * a) (t + σ * b)) (β := C₀ * Real.exp (-(c' * √(units n φ s p₀ q₀))))
    (F := zoom t σ '' {w | ¬ ∃ τ, LocalCut f n w a b p₀ q₀ τ})
    (F' := {w | ¬ ∃ τ, LocalCut g n' w 0 1 (t + σ * p₀) (t + σ * q₀) τ}) measurableSet_Ico
    (fun Q _ W hW => by
      refine (hN n' hNn g univ hB hg hd1 hk Q W hW _ _ (h0.trans (hm hp)) ((hm hq).trans h1)
        (subset_univ _) (hlong.trans hlen)).trans ?_
      have k1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen) hc₀.le
      rw [Real.sqrt_mul hc.le, ← mul_assoc] at k1
      gcongr)
    (fun v hv w' hw' => by
      obtain ⟨w, hw, rfl⟩ := hv
      rintro ⟨τ, hτ⟩
      exact hw ⟨_, P.localCut hpq hw' hτ⟩)
  -- back to `f`
  have hE' : MeasurableSet E := countField_le _ _ hE
  have hΦ : Measurable[countField (Ico (t + σ * a) (t + σ * b))] fun w => w ∈ E :=
    (@measurable_mem _ _ (countField _)).mpr hE
  refine ⟨zoom t σ ⁻¹' E, ?_, ?_, fun w hw => ?_⟩
  · exact (@measurable_mem _ _ (countField _)).mp (Normal.zoom_field hσ t a b hΦ)
  · have h2 := congrArg (fun m => m {True}) (P.law hf hd1 hΦ)
    have h3 : Measurable fun w => w ∈ E := measurable_mem.mpr hE'
    rw [Measure.map_apply (h3.comp (zoom_meas t σ)) (measurableSet_singleton _),
      Measure.map_apply h3 (measurableSet_singleton _)] at h2
    have h4 : (poissonSample (law f) n) (zoom t σ ⁻¹' E) = poissonSample (densLaw g) n' E := by
      convert h2 using 2 <;> · ext w; simp
    rw [Measure.real, h4]
    refine hEle.trans ?_
    gcongr
    exact le_max_left _ _
  · by_contra h5; exact hw (hFE ⟨w, h5, rfl⟩)

/-- **Cuts in a zone**, for exactly `n` observations. -/
theorem zoneCuts : ZoneCuts := by
  obtain ⟨C, c, K₀, hC, hc, h⟩ := zoneCuts_poisson
  obtain ⟨C₁, hC₁, htr⟩ := Cut.transfer_event (δ := 1 / 2) (by norm_num)
  refine ⟨(C₁ + 1) * C, c, K₀, by positivity, hc, ?_⟩
  filter_upwards [htr, eventually_gt_atTop 0] with n htr hn f φ s a b hf hz hhalf hK p₀ q₀ hp hpq hq
  have := hf.prob
  obtain ⟨E, hE, hle, hcut⟩ := h f φ s a b n hf hn hz hK p₀ q₀ hp hpq hq
  have h2 := htr (law f) (Ico a b) measurableSet_Ico (by
    have : (law f).real (Ico a b) ≤ (law f).real (Icc a b) :=
      measureReal_mono Ico_subset_Icc_self
    linarith) E hE
  have mE : MeasurableSet {X : Fin n → ℝ | draw n X ∈ E} :=
    measurable_draw n (countField_le _ _ hE)
  have hinj : samples f n {X | ¬ Function.Injective X} = 0 := ae_iff.1 (ae_injective f n)
  obtain ⟨Z, hZ, mZ, hZ0⟩ := exists_measurable_superset_of_null hinj
  refine ⟨{X | draw n X ∈ E} ∪ Z, mE.union mZ, ?_, fun X hX D hD => ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hZ0, add_zero]
    change iidLaw (law f) n _ ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top (iidLaw (law f) n) _)]
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    calc _ ≤ (C₁ + 1) * (C * Real.exp (-(c * √(units n φ s p₀ q₀)))) := by gcongr; linarith
      _ = _ := by ring
  · rw [mem_union, not_or] at hX
    obtain ⟨τ, hτ⟩ := hcut _ hX.1
    exact ⟨τ, Map.cuts_of_localCut (Map.zone_cont hz) hz.lt.le
      (by by_contra h5; exact hX.2 (hZ h5)) hD hτ⟩

end TameBins.Zone
