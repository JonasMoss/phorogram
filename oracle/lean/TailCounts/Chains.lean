module

public import TailCounts.Good
public import TailCounts.Centres
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Accuracy at one centre follows from countably many counts -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount
open TailCounts (hits)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {l x r κ : ℝ}

/-- The law with density f. -/
def tailLaw (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

theorem SquareDensity.law_real (hf : SquareDensity f) {A : Set ℝ} (hA : MeasurableSet A) :
    (tailLaw f).real A = ∫ t in A, f t := by
  rw [Measure.real, tailLaw, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)]

theorem SquareDensity.prob (hf : SquareDensity f) : IsProbabilityMeasure (tailLaw f) := by
  constructor
  rw [tailLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg), hf.total,
    ENNReal.ofReal_one]

theorem SquareDensity.law_Ico (hf : SquareDensity f) (l r : ℝ) :
    (tailLaw f).real (Ico l r) = mass f l r := hf.law_real measurableSet_Ico

theorem mass_eq_interval (hlr : l ≤ r) : mass f l r = ∫ t in l..r, f t := by
  rw [mass, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hlr]

theorem SquareDensity.exists_right (hf : SquareDensity f) {t : ℝ} (ht : 0 ≤ t)
    (h : t < ∫ s in Ici x, f s) : ∃ r ≥ x, mass f x r = t := by
  have hc : Continuous fun r => ∫ s in x..r, f s :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.integrable.intervalIntegrable) x
  have hlim := intervalIntegral_tendsto_integral_Ioi x hf.integrable.integrableOn tendsto_id
  rw [← integral_Ici_eq_integral_Ioi] at hlim
  obtain ⟨R, hR, hxR⟩ := ((hlim.eventually (lt_mem_nhds h)).and (eventually_ge_atTop x)).exists
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hxR hc.continuousOn
    (show t ∈ Icc _ _ from ⟨by simpa using ht, hR.le⟩)
  exact ⟨r, hr.1, by rw [mass_eq_interval hr.1]; exact he⟩

theorem SquareDensity.exists_left (hf : SquareDensity f) {t : ℝ} (ht : 0 ≤ t)
    (h : t < ∫ s in Iio x, f s) : ∃ l ≤ x, mass f l x = t := by
  have hc : Continuous fun l => ∫ s in l..x, f s := by
    rw [show (fun l => ∫ s in l..x, f s) = fun l => -∫ s in x..l, f s from
      funext fun l => intervalIntegral.integral_symm x l]
    exact (intervalIntegral.continuous_primitive
      (fun _ _ => hf.integrable.intervalIntegrable) x).neg
  have hlim := intervalIntegral_tendsto_integral_Iic x hf.integrable.integrableOn tendsto_id
  rw [integral_Iic_eq_integral_Iio] at hlim
  obtain ⟨L, hL, hxL⟩ := ((hlim.eventually (lt_mem_nhds h)).and (eventually_le_atBot x)).exists
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc' hxL hc.continuousOn
    (show t ∈ Icc _ _ from ⟨by simpa using ht, hL.le⟩)
  exact ⟨l, hl.2, by rw [mass_eq_interval hl.2]; exact he⟩

/-- Bracketing between two scales. -/
theorem bracket (ν : Measure ℝ) (hκ : 0 < κ) {A : ℕ → Set ℝ} {I : Set ℝ} {g : ℝ} (hg : κ < g)
    (low : ∀ j, scale κ j < g → A j ⊆ I ∧ n * ν.real (A j) = scale κ j)
    (high : ∀ j, g < scale κ j → I ⊆ A j) (hA : ∀ j, n * ν.real (A j) ≤ scale κ j)
    (htest : ∀ j, |hits X (A j) - n * ν.real (A j)| < scale κ j / 50) :
    |hits X I - g| ≤ g / 20 := by
  have hex : ∃ j, g ≤ scale κ j := by
    have := (tendsto_pow_atTop_atTop_of_one_lt (r := (101 / 100 : ℝ)) (by norm_num)).const_mul_atTop hκ
    exact (this.eventually_ge_atTop g).exists
  have hj := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hj
    simp only [scale, pow_zero, mul_one] at hj
    linarith
  obtain ⟨j, hje⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hlt : scale κ j < g := not_le.mp (Nat.find_min hex (by omega))
  rw [hje, Nat.succ_eq_add_one] at hj
  have s1 := scale_succ κ j
  have s2 := scale_succ κ (j + 1)
  have p0 := scale_pos hκ j
  obtain ⟨sub1, e1⟩ := low j hlt
  have sub2 := high (j + 1 + 1) (by linarith)
  have h1 := (hits_mono X sub1)
  have h2 := (hits_mono X sub2)
  have t1 := (abs_lt.mp (htest j)).1
  have t2 := (abs_lt.mp (htest (j + 1 + 1))).2
  have t3 := hA (j + 1 + 1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two families of test sets at a centre. -/
structure IsChain (f : ℝ → ℝ) (n : ℕ) (κ x : ℝ) (A : Bool → ℕ → Set ℝ) : Prop where
  meas : ∀ s j, MeasurableSet (A s j)
  mean : ∀ s j, n * (tailLaw f).real (A s j) ≤ scale κ j
  window : ∀ s j, ∀ y ∈ A s j, (x ≤ y ∧ n * mass f x y ≤ scale κ j) ∨
    (y < x ∧ n * mass f y x ≤ scale κ j)
  accurate : ∀ X : Fin n → ℝ, X ∉ badCentre (tailLaw f) κ A n → Accurate f X (101 / 100 * κ) x

theorem SquareDensity.exists_isChain (hf : SquareDensity f) (hn : 0 < n) (hκ : 0 < κ) (x : ℝ) :
    ∃ A, IsChain f n κ x A := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hprob := hf.prob
  have hR (j : ℕ) : ∃ D : Set ℝ, MeasurableSet D ∧ n * (tailLaw f).real D ≤ scale κ j ∧
      (∀ y ∈ D, x ≤ y ∧ n * mass f x y ≤ scale κ j) ∧
      (∀ r > x, scale κ j < n * mass f x r → D ⊆ Ico x r ∧ n * (tailLaw f).real D = scale κ j) ∧
      (∀ r > x, n * mass f x r < scale κ j → Ico x r ⊆ D) := by
    by_cases h : scale κ j < n * ∫ s in Ici x, f s
    · obtain ⟨u, hu, he⟩ := hf.exists_right (x := x) (t := scale κ j / n)
        (div_nonneg (scale_pos hκ j).le hnR.le) (by rwa [div_lt_iff₀' hnR])
      have he' : n * mass f x u = scale κ j := by rw [he]; field_simp
      refine ⟨Ico x u, measurableSet_Ico, by rw [hf.law_Ico, he'], fun y hy => ⟨hy.1, ?_⟩,
        fun r _ hr => ⟨Ico_subset_Ico le_rfl ?_, by rw [hf.law_Ico, he']⟩,
        fun r _ hr => Ico_subset_Ico le_rfl ?_⟩
      · rw [← he']; exact mul_le_mul_of_nonneg_left (hf.mass_mono le_rfl hy.2.le) hnR.le
      · by_contra! hlt
        rw [← he'] at hr
        exact hr.not_ge (mul_le_mul_of_nonneg_left (hf.mass_mono le_rfl hlt.le) hnR.le)
      · by_contra! hlt
        rw [← he'] at hr
        exact hr.not_ge (mul_le_mul_of_nonneg_left (hf.mass_mono le_rfl hlt.le) hnR.le)
    · push Not at h
      have hle (r) : n * mass f x r ≤ n * ∫ s in Ici x, f s :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hf.integrable.integrableOn
          (ae_of_all _ hf.nonneg) (ae_of_all _ fun _ ht => ht.1)) hnR.le
      exact ⟨Ici x, measurableSet_Ici, by rwa [hf.law_real measurableSet_Ici],
        fun y hy => ⟨hy, (hle y).trans h⟩, fun r _ hr => absurd hr ((hle r).trans h).not_gt,
        fun r _ _ => Ico_subset_Ici_self⟩
  have hL (j : ℕ) : ∃ D : Set ℝ, MeasurableSet D ∧ n * (tailLaw f).real D ≤ scale κ j ∧
      (∀ y ∈ D, y < x ∧ n * mass f y x ≤ scale κ j) ∧
      (∀ l < x, scale κ j < n * mass f l x → D ⊆ Ico l x ∧ n * (tailLaw f).real D = scale κ j) ∧
      (∀ l < x, n * mass f l x < scale κ j → Ico l x ⊆ D) := by
    by_cases h : scale κ j < n * ∫ s in Iio x, f s
    · obtain ⟨u, hu, he⟩ := hf.exists_left (x := x) (t := scale κ j / n)
        (div_nonneg (scale_pos hκ j).le hnR.le) (by rwa [div_lt_iff₀' hnR])
      have he' : n * mass f u x = scale κ j := by rw [he]; field_simp
      refine ⟨Ico u x, measurableSet_Ico, by rw [hf.law_Ico, he'], fun y hy => ⟨hy.2, ?_⟩,
        fun r _ hr => ⟨Ico_subset_Ico ?_ le_rfl, by rw [hf.law_Ico, he']⟩,
        fun r _ hr => Ico_subset_Ico ?_ le_rfl⟩
      · rw [← he']; exact mul_le_mul_of_nonneg_left (hf.mass_mono hy.1 le_rfl) hnR.le
      · by_contra! hlt
        rw [← he'] at hr
        exact hr.not_ge (mul_le_mul_of_nonneg_left (hf.mass_mono hlt.le le_rfl) hnR.le)
      · by_contra! hlt
        rw [← he'] at hr
        exact hr.not_ge (mul_le_mul_of_nonneg_left (hf.mass_mono hlt.le le_rfl) hnR.le)
    · push Not at h
      have hle (r) : n * mass f r x ≤ n * ∫ s in Iio x, f s :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hf.integrable.integrableOn
          (ae_of_all _ hf.nonneg) (ae_of_all _ fun _ ht => ht.2)) hnR.le
      exact ⟨Iio x, measurableSet_Iio, by rwa [hf.law_real measurableSet_Iio],
        fun y hy => ⟨hy, (hle y).trans h⟩, fun r _ hr => absurd hr ((hle r).trans h).not_gt,
        fun r _ _ => Ico_subset_Iio_self⟩
  choose R hRm hRv hRw hRl hRh using hR
  choose L hLm hLv hLw hLl hLh using hL
  refine ⟨fun s j => bif s then R j else L j, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (_ | _) j
    · exact hLm j
    · exact hRm j
  · rintro (_ | _) j
    · exact hLv j
    · exact hRv j
  · rintro (_ | _) j y hy
    · exact Or.inr (hLw j y hy)
    · exact Or.inl (hRw j y hy)
  · intro X hX
    have hgood (s : Bool) (j : ℕ) : |hits X (bif s then R j else L j) -
        n * (tailLaw f).real (bif s then R j else L j)| < scale κ j / 50 := by
      by_contra! h
      exact hX ⟨j, s, h⟩
    have fin (l r : ℝ) (h : |hits X (Ico l r) - n * mass f l r| ≤ n * mass f l r / 20) :
        |sampleMass X l r - mass f l r| ≤ mass f l r / 20 := by
      have e : sampleMass X l r - mass f l r = (hits X (Ico l r) - n * mass f l r) / n := by
        rw [sampleMass_eq_hits]; field_simp
      rw [e, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
      linarith
    constructor
    · intro l hl hK
      exact fin _ _ (bracket (tailLaw f) hκ (A := L) (by linarith) (fun j hj => hLl j l hl hj)
        (fun j hj => hLh j l hl hj) hLv (hgood false))
    · intro r hr hK
      exact fin _ _ (bracket (tailLaw f) hκ (A := R) (by linarith) (fun j hj => hRl j r hr hj)
        (fun j hj => hRh j r hr hj) hRv (hgood true))

end OracleCount
