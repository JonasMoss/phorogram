module

public import RegularSecond.Half.Shell
public import RegularSecond.Shared.Risk

/-! # Bins arbitrarily far out

Finitely many pieces are large and are bounded one by one. Elsewhere a bin gains only if it holds an
observation, and then at most 2l. The sum of these is at most a multiple of the number of
observations there, whatever the grid. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- The windows of the small pieces in 𝓕. -/
def smallZone (f f' : ℝ → ℝ) (q e : ℝ) (𝓕 : Set ℤ) : Set ℝ :=
  ⋃ i ∈ {i ∈ 𝓕 | ¬ Large (pMass f) (pEnergy f f') q e i}, pieceWindow i

theorem measurableSet_smallZone (f f' : ℝ → ℝ) (q e : ℝ) (𝓕 : Set ℤ) :
    MeasurableSet (smallZone f f' q e 𝓕) :=
  .biUnion (to_countable _) fun _ _ => measurableSet_Icc

theorem le_on_smallZone (hf : DensityHalf f f') {q e x : ℝ} {𝓕 : Set ℤ}
    (hx : x ∈ smallZone f f' q e 𝓕) : f x ≤ height q e := by
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  exact (le_height hf hx).trans (small_height (pMass_nonneg hf.toDensity) hi.2)

/-- The number of observations in Z. -/
def hits {n : ℕ} (Z : Set ℝ) (X : Fin n → ℝ) : ℝ := ∑ i, Z.indicator 1 (X i)

theorem hits_nonneg {n : ℕ} (Z : Set ℝ) (X : Fin n → ℝ) : 0 ≤ hits Z X :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem integral_hits (hf : Density f f') {Z : Set ℝ} (hZ : MeasurableSet Z) (n : ℕ) :
    Integrable (hits Z) (sampleLaw f n) ∧ ∫ X, hits Z X ∂sampleLaw f n = n * ∫ x in Z, f x := by
  have := hf.isProbability_sample n
  have hm : Measurable (Z.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hZ
  have hi (i : Fin n) : Integrable (fun X : Fin n → ℝ => Z.indicator (1 : ℝ → ℝ) (X i))
      (sampleLaw f n) :=
    Integrable.of_bound (hm.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (.of_forall fun X => by
        by_cases hx : X i ∈ Z <;> simp [hx])
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold hits
  rw [integral_finsetSum _ fun i _ => hi i]
  have h1 : ∫ x, f x * Z.indicator (1 : ℝ → ℝ) x = ∫ x in Z, f x := by
    rw [← integral_indicator hZ]
    congr 1; ext x
    by_cases hx : x ∈ Z <;> simp [hx]
  simp_rw [integral_eval hf hm, h1]
  simp

/-- Bins inside Z gain at most 2φ/n per observation in Z. -/
theorem gain_le_hits (hf : Density f f') {n : ℕ} (hn : 0 < n) {h a φ : ℝ} (hh : 0 < h) {Z : Set ℝ}
    (hZ : ∀ x ∈ Z, f x ≤ φ) {J : Finset ℤ} (hJ : ∀ j ∈ J, cell h a j ⊆ Z) (X : Fin n → ℝ) :
    gainOn f h a X J ≤ 2 * φ / n * hits Z X := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ j ∈ J, binGain (n * mass f h a j) (count h a X j) ≤
      ∑ i, if bin h a (X i) = j then 2 * (n * (h * φ)) * Z.indicator 1 (X i) else 0 := by
    intro j hj
    have h2 : ∑ i, (if bin h a (X i) = j then 2 * (n * (h * φ)) * Z.indicator 1 (X i) else 0) =
        count h a X j * (2 * (n * (h * φ))) := by
      rw [count_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : bin h a (X i) = j
      · have : X i ∈ Z := hJ j hj ((bin_eq_iff hh).mp hi)
        simp [hi, this]
      · simp [hi]
    rw [h2]
    have h3 : n * mass f h a j ≤ n * (h * φ) := by
      gcongr
      exact mass_le_sup hf hh fun x hx => hZ x (hJ j hj hx)
    have h4 : 0 ≤ n * mass f h a j := mul_nonneg hn'.le (density_mass_nonneg hf h a j)
    rcases Nat.eq_zero_or_pos (count h a X j) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]; exact binGain_zero_le _
    · have : (1:ℝ) ≤ count h a X j := by exact_mod_cast h0
      nlinarith [binGain_le h4 (count h a X j)]
  unfold gainOn
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  rcases isEmpty_or_nonempty (Fin n) with h0 | h0
  · simp [hits]
  have hterm (i : Fin n) : ∑ j ∈ J, (if bin h a (X i) = j then
      2 * (n * (h * φ)) * Z.indicator 1 (X i) else 0) ≤
      2 * (n * (h * φ)) * Z.indicator (1 : ℝ → ℝ) (X i) := by
    rw [Finset.sum_ite_eq]
    split_ifs with h5
    · rfl
    · by_cases hx : X i ∈ Z
      · have : 0 ≤ φ := (hf.nonneg _).trans (hZ _ hx)
        simp only [indicator_of_mem hx, Pi.one_apply]
        positivity
      · simp [indicator_of_notMem hx]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, hits]
  field_simp

/-- **The far bins.** The set 𝓕 of pieces may be infinite. -/
theorem far_bound (hf : DensityHalf f f') : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} {𝓕 : Set ℤ} {H s r Q A : ℝ}, 0 < n → 1 / (n:ℝ) ≤ H → 0 ≤ s → 0 < r → 0 < Q → 0 < A →
    (∀ I : Finset ℤ, (∀ i ∈ I, i ∈ 𝓕) → ∑ i ∈ I, pMass f i ≤ Q ∧ ∑ i ∈ I, pEnergy f f' i ≤ A) →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ 2 * r * (K * n ^ 12 * exp (-2 * s)) ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → ∀ u v : ℤ, (∀ j ∈ Finset.Ico u v, ⌊a + j * h⌋ ∈ 𝓕) →
        gainOn f h a X (Finset.Ico u v) ≤
          16 * √(2 * (s * r * (height (Q / r) (A / r) * Q))) / (n * √h) +
            32 * (s * r * height (Q / r) (A / r)) / n + 4 * r / (n ^ 3 * h) +
          2 * height (Q / r) (A / r) / n * hits (smallZone f f' (Q / r) (A / r) 𝓕) X := by
  classical
  obtain ⟨K, hK, H₂⟩ := large_bound hf
  refine ⟨K, hK, ?_⟩
  intro n 𝓕 H s r Q A hn hnH hs hr hQ hA hI
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  have hP := pMass_nonneg hf.toDensity
  have hE := pEnergy_nonneg f f'
  have hfin : {i ∈ 𝓕 | Large (pMass f) (pEnergy f f') (Q / r) (A / r) i}.Finite := by
    by_contra hinf
    obtain ⟨T, hT1, hT2⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊2 * r⌋₊ + 1)
    have h1 := hI T fun i hi => (hT1 hi).1
    have h2 := (large_card hr hQ hA hP hE (fun i hi => (hT1 hi).2) h1.1 h1.2).1
    rw [hT2] at h2
    push_cast at h2
    linarith [Nat.lt_floor_add_one (2 * r)]
  let T := hfin.toFinset
  have hT (i : ℤ) : i ∈ T ↔ i ∈ 𝓕 ∧ Large (pMass f) (pEnergy f f') (Q / r) (A / r) i := by
    simp [T]
  have h1 := hI T fun i hi => ((hT i).mp hi).1
  obtain ⟨E, b1, b2⟩ := H₂ (n := n) (T := T) (H := H) (s := s) (r := r) (Q := Q) (A := A)
    hn hnH hs hr hQ hA (fun i hi => ((hT i).mp hi).2) h1.1 h1.2
  refine ⟨E, b1, ?_⟩
  intro X hX h a hh1 hh2 u v huv
  have hh : 0 < h := hH.trans_le hh1
  let J : ℤ → Finset ℤ := fun i => (Finset.Ico u v).filter fun j : ℤ => ⌊a + j * h⌋ = i
  have c1 := b2 X hX h a hh1 hh2 J fun i _ => by
    obtain ⟨j₀, m, hm⟩ := owner_block (a := a) hh u v i
    refine ⟨j₀, m, hm, ?_⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact Or.inr h0
    · obtain ⟨k1, k2⟩ := block_edges h0 fun j hj =>
        (Finset.mem_filter.mp (show j ∈ (Finset.Ico u v).filter fun j : ℤ => ⌊a + j * h⌋ = i by
          rw [hm]; exact hj)).2
      exact Or.inl ⟨by linarith, by linarith⟩
  have c2 : gainOn f h a X (Finset.Ico u v) = ∑ i ∈ T, gainOn f h a X (J i) +
      gainOn f h a X ((Finset.Ico u v).filter fun j : ℤ => ¬ ⌊a + j * h⌋ ∈ T) := by
    unfold gainOn
    rw [← Finset.sum_div, ← add_div]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico u v) (fun j : ℤ => ⌊a + j * h⌋ ∈ T)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (t := T) (g := fun j : ℤ => ⌊a + j * h⌋)
      fun j hj => (Finset.mem_filter.mp hj).2]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, J]
    constructor
    · rintro ⟨⟨x1, _⟩, x2⟩; exact ⟨x1, x2⟩
    · rintro ⟨x1, x2⟩; exact ⟨⟨x1, x2 ▸ hi⟩, x2⟩
  rw [c2]
  refine add_le_add c1 (gain_le_hits hf.toDensity hn hh (fun x hx => le_on_smallZone hf hx) ?_ X)
  intro j hj
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
  have h3 := huv j hj1
  have h4 : ¬ Large (pMass f) (pEnergy f f') (Q / r) (A / r) ⌊a + j * h⌋ :=
    fun h => hj2 ((hT _).mpr ⟨h3, h⟩)
  refine Subset.trans ?_ (subset_biUnion_of_mem (u := pieceWindow) (show ⌊a + j * h⌋ ∈
    {i ∈ 𝓕 | ¬ Large (pMass f) (pEnergy f f') (Q / r) (A / r) i} from ⟨h3, h4⟩))
  rintro x ⟨hx1, hx2⟩
  have h5 := Int.floor_le (a + j * h)
  have h6 := Int.lt_floor_add_one (a + j * h)
  exact ⟨by linarith, by linarith⟩

end OracleCount.RegularSecond
