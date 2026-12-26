module

public import RegularSecond.Half.Joint
public import RegularSecond.Half.TopRest

/-! # One block of bins

The small pieces are bounded together at level s and the at most 2r large ones one by one at
level s₁. With r = s/s₁ both cost the same. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- The gain of the bins in J, in units of the loss. -/
def gainOn {n : ℕ} (f : ℝ → ℝ) (h a : ℝ) (X : Fin n → ℝ) (J : Finset ℤ) : ℝ :=
  (∑ j ∈ J, binGain (n * mass f h a j) (count h a X j)) / (n ^ 2 * h)

theorem pieceWindow_subset (i : ℤ) : pieceWindow i ⊆ wide i :=
  Icc_subset_Icc (by linarith) (by linarith)

theorem pieceWindow_mass_le (hf : Density f f') (i : ℤ) : ∫ x in pieceWindow i, f x ≤ pMass f i :=
  setIntegral_mono_set hf.integrable.integrableOn (.of_forall hf.nonneg)
    (Filter.EventuallySubset.of_subset (pieceWindow_subset i))

/-- The large pieces of a list, for any choice of blocks of bins. -/
theorem large_bound (hf : DensityHalf f f') : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} {T : Finset ℤ} {H s r Q A : ℝ}, 0 < n → 1 / (n:ℝ) ≤ H → 0 ≤ s → 0 < r → 0 < Q →
    0 < A → (∀ i ∈ T, Large (pMass f) (pEnergy f f') (Q / r) (A / r) i) →
    ∑ i ∈ T, pMass f i ≤ Q → ∑ i ∈ T, pEnergy f f' i ≤ A →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ 2 * r * (K * n ^ 12 * exp (-2 * s)) ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → ∀ J : ℤ → Finset ℤ,
        (∀ i ∈ T, ∃ (j₀ : ℤ) (m : ℕ), J i = Finset.Ico j₀ (j₀ + m) ∧ ((i:ℝ) - 1 ≤ a + j₀ * h ∧
          a + (j₀ + m) * h ≤ i + 2 + h ∨ m = 0)) →
        ∑ i ∈ T, gainOn f h a X (J i) ≤
          16 * √(2 * (s * r * (height (Q / r) (A / r) * Q))) / (n * √h) +
            32 * (s * r * height (Q / r) (A / r)) / n + 4 * r / (n ^ 3 * h) := by
  obtain ⟨F, hF1, hF⟩ := exists_sup hf
  obtain ⟨K, hK, H⟩ := single_bound hf.toDensity hF1 hF
  refine ⟨K, hK, ?_⟩
  intro n T H₀ s r Q A hn hnH hs hr hQ hA hT h1 h2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hP := pMass_nonneg hf.toDensity
  have hE := pEnergy_nonneg f f'
  have hq : 0 < Q / r := by positivity
  have he : 0 < A / r := by positivity
  obtain ⟨c1, c2⟩ := large_card hr hQ hA hP hE hT h1 h2
  set w := weight (pMass f) (pEnergy f f') (Q / r) (A / r)
  set φ := height (Q / r) (A / r)
  have hφ : 0 < φ := height_pos hq he
  have hw (i) : 1 ≤ w i := one_le_weight hq he hP hE i
  have hw0 (i) : 0 < w i := zero_lt_one.trans_le (hw i)
  obtain ⟨E, e1, e2⟩ := H (n := n) (T := T) (H := H₀) (s := s) (φ := fun i => φ * w i)
    (Q := fun i => Q / r * w i) hn hnH hs
    (fun i _ => ⟨mul_pos hφ (hw0 i), mul_pos hq (hw0 i)⟩)
    (fun i _ x hx => (le_height hf hx).trans (height_le_weight hq he hP hE i))
    (fun i _ => (pieceWindow_mass_le hf.toDensity i).trans (mass_le_weight hq he hE i))
  refine ⟨E, e1.trans (by gcongr), ?_⟩
  intro X hX h a hh1 hh2 J hJ
  have hh : 0 < h := lt_of_lt_of_le (by positivity) (hnH.trans hh1)
  have hB0 : 0 ≤ gainBound s (2 * (n * h * φ)) (n * (Q / r)) := by unfold gainBound; positivity
  have h3 : ∀ i ∈ T, ∑ j ∈ J i, binGain (n * mass f h a j) (count h a X j) ≤
      w i * gainBound s (2 * (n * h * φ)) (n * (Q / r)) + 2 / n := by
    intro i hi
    obtain ⟨j₀, m, g1, g2⟩ := hJ i hi
    have hwi := hw0 i
    rcases g2 with ⟨g2, g3⟩ | g2
    · rw [g1, ← gainBound_weight hwi.le]
      refine (e2 X hX h a hh1 hh2 i hi j₀ m g2 g3).trans (le_of_eq ?_)
      ring_nf
    · rw [g1, g2]
      simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty]
      positivity
  unfold gainOn
  rw [← Finset.sum_div]
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h4
  have h5 : (∑ i ∈ T, w i) * gainBound s (2 * (n * h * φ)) (n * (Q / r)) + T.card * (2 / n) ≤
      4 * r * gainBound s (2 * (n * h * φ)) (n * (Q / r)) + 2 * r * (2 / n) := by gcongr
  refine (div_le_div_of_nonneg_right (h4.trans h5) (by positivity)).trans (le_of_eq ?_)
  rw [add_div, mul_div_assoc, gainBound_div hn' hh]
  have h6 : √(2 * (s * r * (φ * Q))) = r * √(2 * (s * (φ * (Q / r)))) := by
    rw [show 2 * (s * r * (φ * Q)) = r ^ 2 * (2 * (s * (φ * (Q / r)))) by field_simp,
      sqrt_mul (sq_nonneg r), sqrt_sq hr.le]
  rw [h6]
  field_simp
  ring

/-- **One block of bins.** -/
theorem shell_bound (hf : DensityHalf f f') : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} {u v : ℤ} {I : Finset ℤ} {M H s s₁ r Q A : ℝ}, 0 < n → 1 / (n:ℝ) ≤ H → 1 ≤ M →
    0 ≤ s → 0 ≤ s₁ → 0 < r → 0 < Q → 0 < A →
    (∀ j ∈ Finset.Ico u v, |(j:ℝ)| ≤ M ∧ |(j:ℝ) + 1| ≤ M) →
    (∀ j ∈ Finset.Ico u v, ∀ h a, H ≤ h → h ≤ 1 → 0 ≤ a → a ≤ 3 → ⌊a + j * h⌋ ∈ I) →
    ∑ i ∈ I, pMass f i ≤ Q → ∑ i ∈ I, pEnergy f f' i ≤ A →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤
        K * n ^ 7 * M ^ 4 * exp (-2 * s) + 2 * r * (K * n ^ 12 * exp (-2 * s₁)) ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → 0 ≤ a → a ≤ 1 →
        gainOn f h a X (Finset.Ico u v) ≤
          (4 * √(2 * (s * (height (Q / r) (A / r) * Q))) +
            16 * √(2 * (s₁ * r * (height (Q / r) (A / r) * Q)))) / (n * √h) +
          (8 * s + 32 * (s₁ * r)) * height (Q / r) (A / r) / n + (2 + 4 * r) / (n ^ 3 * h) := by
  classical
  obtain ⟨F, hF1, hF⟩ := exists_sup hf
  obtain ⟨K₁, hK₁, H₁⟩ := joint_bound hf.toDensity hF1 hF
  obtain ⟨K₂, hK₂, H₂⟩ := large_bound hf
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro n u v I M H s s₁ r Q A hn hnH hM hs hs₁ hr hQ hA hJ hI hPQ hEA
  have hs' := hf.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  have hP := pMass_nonneg hf.toDensity
  have hE := pEnergy_nonneg f f'
  have hq : 0 < Q / r := by positivity
  have he : 0 < A / r := by positivity
  let T := I.filter fun i => Large (pMass f) (pEnergy f f') (Q / r) (A / r) i
  let R := I.filter fun i => ¬ Large (pMass f) (pEnergy f f') (Q / r) (A / r) i
  obtain ⟨E₁, a1, a2⟩ := H₁ (n := n) (u := u) (v := v) (R := R) (M := M) (H := H) (s := s)
    (φ := height (Q / r) (A / r)) (Q := Q) hn hnH hM hs (height_pos hq he) hQ hJ
    (fun i hi x hx => (le_height hf hx).trans (small_height hP (Finset.mem_filter.mp hi).2))
    ((Finset.sum_le_sum fun i _ => pieceWindow_mass_le hf.toDensity i).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => hP i).trans hPQ))
  obtain ⟨E₂, b1, b2⟩ := H₂ (n := n) (T := T) (H := H) (s := s₁) (r := r) (Q := Q) (A := A)
    hn hnH hs₁ hr hQ hA (fun i hi => (Finset.mem_filter.mp hi).2)
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => hP i).trans hPQ)
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => hE i).trans hEA)
  refine ⟨E₁ ∪ E₂, (measureReal_union_le _ _).trans (add_le_add (a1.trans ?_) (b1.trans ?_)), ?_⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _
  intro X hX h a h1 h2 h3 h4
  have hh : 0 < h := hH.trans_le h1
  obtain ⟨h₀, a₀, g1, g2, g3, g4, g5, g6⟩ := a2 X (fun hx => hX (Or.inl hx)) h a h1 h2 h3 h4
  have hh₀ : 0 < h₀ := hH.trans_le g1
  let J : ℤ → Finset ℤ := fun i => (Finset.Ico u v).filter fun j : ℤ => ⌊a₀ + j * h₀⌋ = i
  have c1 := b2 X (fun hx => hX (Or.inr hx)) h a h1 h2 J fun i _ => by
    obtain ⟨j₀, m, hm⟩ := owner_block (a := a₀) hh₀ u v i
    refine ⟨j₀, m, hm, ?_⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact Or.inr h0
    · have hmem (j : ℤ) (hj : j ∈ Finset.Ico j₀ (j₀ + m)) := Finset.mem_filter.mp (hm ▸ hj)
      have k1 := Int.floor_eq_iff.mp (hmem j₀ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).2
      have k2 := Int.floor_eq_iff.mp (hmem (j₀ + m - 1) (Finset.mem_Ico.mpr
        ⟨by omega, by omega⟩)).2
      have k3 := abs_le.mp (g5 _ (hmem j₀ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).1)
      have k4 := abs_le.mp (g5 _ (hmem (j₀ + m - 1) (Finset.mem_Ico.mpr
        ⟨by omega, by omega⟩)).1)
      push_cast at k2 k4
      exact Or.inl ⟨by linarith, by linarith⟩
  have c2 : gainOn f h a X (Finset.Ico u v) =
      gainOn f h a X ((Finset.Ico u v).filter fun j : ℤ => ⌊a₀ + j * h₀⌋ ∈ R) +
        ∑ i ∈ T, gainOn f h a X (J i) := by
    unfold gainOn
    rw [← Finset.sum_div, ← add_div]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico u v)
      (fun j : ℤ => ⌊a₀ + j * h₀⌋ ∈ R)]
    congr 1
    have e1 : (Finset.Ico u v).filter (fun j : ℤ => ¬ ⌊a₀ + j * h₀⌋ ∈ R) =
        (Finset.Ico u v).filter fun j : ℤ => ⌊a₀ + j * h₀⌋ ∈ T := by
      refine Finset.filter_congr fun j hj => ?_
      have := hI j hj h₀ a₀ g1 g2 g3 g4
      simp [R, T, this]
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := T) (g := fun j : ℤ => ⌊a₀ + j * h₀⌋)
      fun j hj => (Finset.mem_filter.mp hj).2]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, J]
    constructor
    · rintro ⟨⟨x1, _⟩, x2⟩; exact ⟨x1, x2⟩
    · rintro ⟨x1, x2⟩; exact ⟨⟨x1, x2 ▸ hi⟩, x2⟩
  have c3 := div_le_div_of_nonneg_right g6 (show 0 ≤ (n:ℝ) ^ 2 * h by positivity)
  rw [add_div, gainBound_div hn' hh] at c3
  rw [c2]
  refine (add_le_add c3 c1).trans (le_of_eq ?_)
  field_simp
  ring

end OracleCount.RegularSecond
