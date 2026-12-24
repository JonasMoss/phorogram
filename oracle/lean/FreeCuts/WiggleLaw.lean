module

public import FreeCuts.WiggleOptimal
public import FreeCuts.Central

/-!
# The law of the numbers of bins for a wiggling density

The pair `(mMin, mMax)` depends only on the cells `[k/n, (k+1)/n)` of the observations. Every
wiggling density gives each cell the mass `1/n`. So the pair has the same law for all of them.
-/

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f f' : ℝ → ℝ} {κ κ' : ℝ}

/-- The law of one observation with density `f`. -/
def obsLaw (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

theorem IsDensity.isProbabilityMeasure (hf : IsDensity f) : IsProbabilityMeasure (obsLaw f) := by
  constructor
  rw [obsLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (.of_forall hf.nonneg),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0 : ℝ) 1) hf.outside,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hf.total,
    ENNReal.ofReal_one]

/-- Almost surely an observation is in (0,1) and not a multiple of `1/n`. -/
theorem IsDensity.obs_ae (hf : IsDensity f) (n : ℕ) :
    ∀ᵐ x ∂obsLaw f, x ∈ Ioo (0 : ℝ) 1 ∧ ∀ k : ℕ, x ≠ k / n := by
  have hm : Measurable fun x => ENNReal.ofReal (f x) := hf.meas.ennreal_ofReal
  rw [obsLaw, ae_withDensity_iff hm]
  have h : ∀ᵐ x : ℝ, ∀ k : ℕ, x ≠ k / n :=
    ae_all_iff.2 fun k => Measure.ae_ne volume _
  filter_upwards [h, Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume (1 : ℝ)] with x h h0 h1 hx
  have hI : x ∈ Icc (0 : ℝ) 1 := by
    by_contra hx'; exact hx (by rw [hf.outside x hx', ENNReal.ofReal_zero])
  exact ⟨⟨hI.1.lt_of_ne' h0, hI.2.lt_of_ne h1⟩, h⟩

theorem IsDensity.sample_ae (hf : IsDensity f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, (∀ i, X i ∈ Ioo (0 : ℝ) 1) ∧ ∀ i, ∀ k : ℕ, X i ≠ (k : ℝ) / n := by
  have := hf.isProbabilityMeasure
  have h : ∀ i, ∀ᵐ X ∂Measure.pi fun _ : Fin n => obsLaw f,
      X i ∈ Ioo (0 : ℝ) 1 ∧ ∀ k : ℕ, X i ≠ (k : ℝ) / n := fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => obsLaw f) (i := i)).eventually (hf.obs_ae n)
  filter_upwards [ae_all_iff.2 h] with X hX
  exact ⟨fun i => (hX i).1, fun i => (hX i).2⟩

theorem IsWiggle.ae_eq (hn : 0 < n) (hκ : κ < 1 / 2) (hf : IsWiggle f n κ) :
    ∀ᵐ X ∂sampleLaw f n, mMin f X = 1 ∧ mMax f X = 1 + (levels X).card := by
  filter_upwards [hf.density.sample_ae n] with X hX using hf.mMin_mMax hn hκ hX.1 hX.2

/-! ## Cells -/

/-- A union of neighbouring cells has the same mass as for the uniform density. -/
theorem IsWiggle.obs_Ico (hn : 0 < n) (hf : IsWiggle f n κ) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    obsLaw f (Ico ((i : ℝ) / n) (j / n)) = ENNReal.ofReal (((j : ℝ) - i) / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (i : ℝ) / n < j / n := by gcongr
  have h2 : (j : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hj
  have h := hf.abs_integral_le hn (p := ((i : ℝ) / n, i)) (q := ((j : ℝ) / n, j))
    (by positivity) h1 h2
  simp only [dev, sub_self, abs_zero, mul_zero, abs_nonpos_iff] at h
  rw [obsLaw, withDensity_apply _ measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal hf.density.integrable.integrableOn
      (.of_forall hf.density.nonneg),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1.le, sub_eq_zero.1 h, sub_div]

/-- The number of the cell of an observation. -/
def cell (n : ℕ) (x : ℝ) : ℤ := ⌊(n : ℝ) * x⌋

theorem measurable_cell : Measurable (cell n) := (measurable_id.const_mul _).floor

theorem IsWiggle.obs_cell (hn : 0 < n) (hf : IsWiggle f n κ) (k : ℤ) :
    obsLaw f (cell n ⁻¹' {k}) = if 0 ≤ k ∧ k < n then ENNReal.ofReal (1 / n) else 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    have hi : i < n := by exact_mod_cast h.2
    have : cell n ⁻¹' {(i : ℤ)} = Ico ((i : ℝ) / n) ((i + 1 : ℕ) / n) := by
      ext x
      simp only [cell, mem_preimage, mem_singleton_iff, Int.floor_eq_iff, mem_Ico]
      rw [div_le_iff₀' n0, lt_div_iff₀' n0]; push_cast; rfl
    rw [this, hf.obs_Ico hn (Nat.lt_succ_self i) hi]; congr 2; push_cast; ring
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hf.density.obs_ae n] with x hx hk
    apply h
    simp only [cell, mem_preimage, mem_singleton_iff] at hk
    rw [← hk]
    refine ⟨Int.floor_nonneg.2 (mul_nonneg n0.le hx.1.1.le), Int.floor_lt.2 ?_⟩
    push_cast; nlinarith [hx.1.2]

/-- The number of levels, computed from the cells. -/
def cellLevels (n : ℕ) (v : Fin n → ℤ) : ℕ :=
  ((Finset.Ioo 0 n).filter fun i : ℕ => (Finset.univ.filter fun j => v j < i).card = i).card

theorem levels_eq (hn : 0 < n) (X : Fin n → ℝ) :
    (levels X).card = cellLevels n fun j => cell n (X j) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : ∀ i : ℕ, below X ((i : ℝ) / n) =
      (Finset.univ.filter fun j => cell n (X j) < i).card := by
    intro i
    unfold below; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cell, Int.floor_lt]
    rw [lt_div_iff₀' n0]; push_cast; rfl
  simp only [levels, cellLevels, this]

/-- **The same law for all wiggling densities.** -/
theorem IsWiggle.law_eq (hn : 0 < n) (hκ : κ < 1 / 2) (hf : IsWiggle f n κ) (hκ' : κ' < 1 / 2)
    (hf' : IsWiggle f' n κ') (A : Set (ℕ × ℕ)) :
    sampleLaw f n {X | (mMin f X, mMax f X) ∈ A} =
      sampleLaw f' n {X | (mMin f' X, mMax f' X) ∈ A} := by
  have hm : Measurable fun (X : Fin n → ℝ) i => cell n (X i) :=
    Measurable.of_eval fun i => measurable_cell.comp (measurable_pi_apply i)
  set B : Set (Fin n → ℤ) := {v | (1, 1 + cellLevels n v) ∈ A}
  have key : ∀ (f : ℝ → ℝ) (κ : ℝ), κ < 1 / 2 → IsWiggle f n κ →
      sampleLaw f n {X | (mMin f X, mMax f X) ∈ A} =
        Measure.pi (fun _ : Fin n => (obsLaw f).map (cell n)) B := by
    intro f κ hκ hf
    have := hf.density.isProbabilityMeasure
    rw [← Measure.pi_map_pi fun _ => measurable_cell.aemeasurable, Measure.map_apply hm
      (Set.to_countable B).measurableSet]
    refine measure_congr ?_
    filter_upwards [hf.ae_eq hn hκ] with X hX
    change (mMin f X, mMax f X) ∈ A ↔ (1, 1 + cellLevels n fun j => cell n (X j)) ∈ A
    rw [hX.1, hX.2, levels_eq hn]
  rw [key f κ hκ hf, key f' κ' hκ' hf']
  have : (obsLaw f).map (cell n) = (obsLaw f').map (cell n) := by
    refine Measure.ext_of_singleton fun k => ?_
    rw [Measure.map_apply measurable_cell (measurableSet_singleton k),
      Measure.map_apply measurable_cell (measurableSet_singleton k),
      hf.obs_cell hn, hf'.obs_cell hn]
  rw [this]

/-! ## The expected gap -/

/-- The number of observations in a set is binomial. -/
theorem pi_card_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (n i : ℕ) :
    Measure.pi (fun _ : Fin n => μ) {X | (Finset.univ.filter fun j => X j ∈ S).card = i} =
      n.choose i * μ S ^ i * μ Sᶜ ^ (n - i) := by
  have h1 : {X : Fin n → ℝ | (Finset.univ.filter fun j => X j ∈ S).card = i} =
      ⋃ T ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
        Set.univ.pi fun j => if j ∈ T then S else Sᶜ := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard_univ, mem_pi, mem_univ,
      forall_true_left, exists_prop]
    constructor
    · intro h
      refine ⟨_, h, fun j => ?_⟩
      by_cases hj : X j ∈ S <;> simp [hj]
    · rintro ⟨T, rfl, hT⟩
      congr 1; ext j
      have := hT j
      by_cases hj : j ∈ T <;> simp [hj] at this ⊢ <;> exact this
  have hd : (↑(Finset.powersetCard i (Finset.univ : Finset (Fin n))) :
      Set (Finset (Fin n))).PairwiseDisjoint
        fun T => Set.univ.pi fun j => if j ∈ T then S else Sᶜ := by
    intro T _ T' _ hne
    refine Set.disjoint_left.2 fun X hX hX' => hne ?_
    ext j
    have a := hX j (mem_univ j)
    have b := hX' j (mem_univ j)
    by_cases h : j ∈ T <;> by_cases h' : j ∈ T' <;> simp [h, h'] at a b ⊢
    · exact b a
    · exact a b
  rw [h1, measure_biUnion_finset hd fun T _ => MeasurableSet.univ_pi fun j => by
    split_ifs; exacts [hS, hS.compl]]
  have h2 : ∀ T ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
      Measure.pi (fun _ : Fin n => μ) (Set.univ.pi fun j => if j ∈ T then S else Sᶜ) =
        μ S ^ i * μ Sᶜ ^ (n - i) := by
    intro T hT
    rw [Finset.mem_powersetCard_univ] at hT
    rw [Measure.pi_pi]
    simp only [apply_ite μ]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_not]
    simp [Finset.card_sdiff, hT]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Exactly `i` observations are below `i/n` with the binomial probability of the mean. -/
theorem IsWiggle.prob_level (hf : IsWiggle f n κ) {i : ℕ} (h0 : 0 < i) (h1 : i < n) :
    sampleLaw f n {X | below X ((i : ℝ) / n) = i} =
      ENNReal.ofReal ((n.choose i : ℝ) * ((i : ℝ) / n) ^ i * (1 - (i : ℝ) / n) ^ (n - i)) := by
  have := hf.density.isProbabilityMeasure
  have hn : 0 < n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (i : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast h1.le
  have e1 : obsLaw f (Iio ((i : ℝ) / n)) = ENNReal.ofReal ((i : ℝ) / n) := by
    have := hf.obs_Ico hn h0 h1.le
    rw [Nat.cast_zero, zero_div, sub_zero] at this
    rw [← this]
    refine measure_congr ?_
    filter_upwards [hf.density.obs_ae n] with x hx
    change x < _ ↔ 0 ≤ x ∧ x < _
    simp [hx.1.1.le]
  have h := pi_card_eq (obsLaw f) (measurableSet_Iio (a := (i : ℝ) / n)) n i
  rw [prob_compl_eq_one_sub measurableSet_Iio, e1, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
  exact h

theorem measurable_below_at (t : ℝ) : Measurable fun X : Fin n → ℝ => below X t := by
  simp only [below, Finset.card_filter]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurable_pi_apply j measurableSet_Iio) measurable_const measurable_const

/-- **The expected gap** is at least `√n / 12`. -/
theorem IsWiggle.gap (hn : 2 ≤ n) (hκ : κ < 1 / 2) (hf : IsWiggle f n κ) :
    ENNReal.ofReal (1 / 12 * √n) ≤
      ∫⁻ X, ((mMax f X : ℝ≥0∞) - (mMin f X : ℝ≥0∞)) ∂sampleLaw f n := by
  have e : ∫⁻ X, ((mMax f X : ℝ≥0∞) - (mMin f X : ℝ≥0∞)) ∂sampleLaw f n =
      ∑ i ∈ Finset.Ioo 0 n, sampleLaw f n {X | below X ((i : ℝ) / n) = i} := by
    have h1 : ∀ i : ℕ, MeasurableSet {X : Fin n → ℝ | below X ((i : ℝ) / n) = i} := fun i =>
      measurable_below_at _ (measurableSet_singleton i)
    calc _ = ∫⁻ X, ∑ i ∈ Finset.Ioo 0 n,
          {X : Fin n → ℝ | below X ((i : ℝ) / n) = i}.indicator 1 X ∂sampleLaw f n := by
          refine lintegral_congr_ae ?_
          filter_upwards [hf.ae_eq (by omega) hκ] with X hX
          rw [hX.1, hX.2, Nat.cast_add, Nat.cast_one, ENNReal.add_sub_cancel_left (by simp),
            levels, Finset.card_filter]
          push_cast
          exact Finset.sum_congr rfl fun i _ => by simp [indicator]
      _ = _ := by
          rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (h1 i)]
          exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (h1 i)
  rw [e]
  refine (ENNReal.ofReal_le_ofReal (central_sum_explicit hn)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
      (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mem_Ioo] at hi
    exact (hf.prob_level hi.1 hi.2).ge
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
    have : (i : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]; exact_mod_cast hi.1.2.le
    have : 0 ≤ 1 - (i : ℝ) / n := by linarith
    positivity

end FreeCuts
