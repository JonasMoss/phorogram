import RandomCuts.Model
import RandomCuts.Ratio
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # The candidate nearest the middle

Of m+1 independent uniform fractions, the one nearest 1/2 has the density (m+1)(1-|2y-1|)^m. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts

variable {m : ℕ}

/-- Candidate i is nearer to the middle than all others. -/
def Mid (U : Fin (m+1) → ℝ) (i : Fin (m+1)) : Prop := ∀ j, j ≠ i → |U i - 1/2| < |U j - 1/2|

/-- The density of the candidate nearest the middle. -/
def midDens (m : ℕ) (y : ℝ) : ℝ := (m+1) * (1-|2*y-1|)^m

theorem Mid.unique {U : Fin (m+1) → ℝ} {i j : Fin (m+1)} (hi : Mid U i) (hj : Mid U j) : i = j := by
  by_contra h
  exact lt_asymm (hi j (Ne.symm h)) (hj i h)

theorem mid_meas (i : Fin (m+1)) : MeasurableSet {U : Fin (m+1) → ℝ | Mid U i} := by
  have : {U : Fin (m+1) → ℝ | Mid U i} = ⋂ j, ⋂ _ : j ≠ i, {U | |U i - 1/2| < |U j - 1/2|} := by
    ext U; simp [Mid]
  rw [this]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt ?_ ?_ <;> fun_prop

/-- The law of m+1 uniform fractions. -/
abbrev fracs (m : ℕ) : Measure (Fin (m+1) → ℝ) := Measure.pi fun _ => uniform

theorem split_at (i : Fin (m+1)) : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
    (fracs m) (uniform.prod (Measure.pi fun _ : Fin m => uniform)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => uniform) i

theorem far_prob {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    uniform {v | |y - 1/2| < |v - 1/2|} = ENNReal.ofReal (1-|2*y-1|) := by
  set s := |y-1/2|
  have hs : s ≤ 1/2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs0 : 0 ≤ s := abs_nonneg _
  have e : |2*y-1| = 2*s := by rw [show 2*y-1 = 2*(y-1/2) by ring, abs_mul, abs_two]
  have m : MeasurableSet {v : ℝ | s < |v-1/2|} := measurableSet_lt measurable_const (by fun_prop)
  rw [uniform, Measure.restrict_apply m, e]
  have : {v : ℝ | s < |v-1/2|} ∩ Icc 0 1 = Ico 0 (1/2-s) ∪ Ioc (1/2+s) 1 := by
    ext v
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc, lt_abs]
    constructor
    · rintro ⟨h | h, h1, h2⟩
      · exact Or.inr ⟨by linarith, h2⟩
      · exact Or.inl ⟨h1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr (by linarith), h1, by linarith⟩
      · exact ⟨Or.inl (by linarith), by linarith, h2⟩
  rw [this, measure_union (disjoint_left.mpr fun v h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Ioc,
    Real.volume_Ico, Real.volume_Ioc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1; ring

/-- The part of candidate i. -/
theorem mid_part (i : Fin (m+1)) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ U, {U | Mid U i}.indicator (fun U => ψ (U i)) U ∂fracs m =
      ∫⁻ y in Ioo 0 1, ψ y * ENNReal.ofReal ((1-|2*y-1|)^m) := by
  let T : Set (ℝ × (Fin m → ℝ)) := {p | ∀ j, |p.1 - 1/2| < |p.2 j - 1/2|}
  have hT : MeasurableSet T := by
    have : T = ⋂ j, {p : ℝ × (Fin m → ℝ) | |p.1 - 1/2| < |p.2 j - 1/2|} := by ext p; simp [T]
    rw [this]
    refine MeasurableSet.iInter fun j => measurableSet_lt ?_ ?_ <;> fun_prop
  have hG : Measurable (T.indicator fun p => ψ p.1) := (hψ.comp measurable_fst).indicator hT
  have e : (fun U => {U : Fin (m+1) → ℝ | Mid U i}.indicator (fun U => ψ (U i)) U) =
      fun U => T.indicator (fun p => ψ p.1) (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i U) := by
    funext U
    have h : Mid U i ↔ MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i U ∈ T := by
      constructor
      · intro h j
        exact h _ (Fin.succAbove_ne i j)
      · intro h j hj
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact h k
    by_cases h1 : Mid U i
    · rw [indicator_of_mem (show U ∈ {U | Mid U i} from h1), indicator_of_mem (h.mp h1)]; rfl
    · rw [indicator_of_notMem (show U ∉ {U | Mid U i} from h1), indicator_of_notMem fun h2 => h1 (h.mpr h2)]
  rw [e, (split_at i).lintegral_comp hG, lintegral_prod _ hG.aemeasurable, uniform,
    ← restrict_Ioo_eq_restrict_Icc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have h1 : (fun U' : Fin m → ℝ => T.indicator (fun p => ψ p.1) (y, U')) =
      (Set.pi univ fun _ => {v | |y-1/2| < |v-1/2|}).indicator fun _ => ψ y := by
    funext U'
    by_cases h : (y, U') ∈ T
    · rw [indicator_of_mem h, indicator_of_mem (fun j _ => h j)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h2 => h fun j => Set.mem_univ_pi.mp h2 j]
  have h2 : MeasurableSet {v : ℝ | |y-1/2| < |v-1/2|} := measurableSet_lt measurable_const (by fun_prop)
  have h3 := far_prob (Ioo_subset_Icc_self hy)
  rw [uniform, ← restrict_Ioo_eq_restrict_Icc] at h3
  have h4 : 0 ≤ 1-|2*y-1| := by
    have : |2*y-1| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith
  change ∫⁻ U' : Fin m → ℝ, T.indicator (fun p => ψ p.1) (y, U') ∂_ = _
  rw [h1, lintegral_indicator (MeasurableSet.univ_pi fun _ => h2), setLIntegral_const, Measure.pi_pi]
  simp only [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow h4]

/-- Almost surely one candidate is nearest. -/
theorem exists_mid : ∀ᵐ U ∂fracs m, ∃ i, Mid U i := by
  have tie (i j : Fin (m+1)) (hij : j ≠ i) : ∀ᵐ U ∂fracs m, |U i - 1/2| ≠ |U j - 1/2| := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    have h : ∀ᵐ p ∂uniform.prod (Measure.pi fun _ : Fin m => uniform), |p.1 - 1/2| ≠ |p.2 k - 1/2| := by
      have ms : MeasurableSet {p : ℝ × (Fin m → ℝ) | |p.1 - 1/2| = |p.2 k - 1/2|} :=
        measurableSet_eq_fun (by fun_prop) (by fun_prop)
      refine (ae_iff.mpr ?_)
      simp only [ne_eq, not_not]
      rw [Measure.prod_apply_symm ms]
      refine (lintegral_congr fun U' => ?_).trans lintegral_zero
      refine measure_mono_null (t := {1/2+|U' k - 1/2|, 1/2-|U' k - 1/2|}) (fun y hy => ?_) ?_
      · have hy : |y - 1/2| = |U' k - 1/2| := hy
        rw [← hy]
        rcases abs_choice (y-1/2) with h | h <;> rw [h] <;> simp
      · exact (Measure.restrict_apply_le _ _).trans_eq (Set.Finite.measure_zero (by simp) _) |>.antisymm zero_le
    exact (split_at i).quasiMeasurePreserving.ae h
  have all : ∀ᵐ U ∂fracs m, ∀ i j, j ≠ i → |U i - 1/2| ≠ |U j - 1/2| :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      by_cases h : j = i
      · exact ae_of_all _ fun _ h' => absurd h h'
      · exact (tie i j h).mono fun _ h' _ => h'
  filter_upwards [all] with U h
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => |U i - 1/2|
  exact ⟨i, fun j hj => lt_of_le_of_ne (hi j) (h i j hj)⟩

theorem atBest_mid {β : Type} {U : Fin (m+1) → ℝ} {i : Fin (m+1)} (h : Mid U i) (g : Fin (m+1) → β) (z : β) :
    atBest (Mid U) g z = g i := by
  rcases atBest_cases (Mid U) with ⟨j, hj, e⟩ | ⟨hn, _⟩
  · rw [e, hj.unique h]
  · exact absurd h (hn i)

/-- **The law of the candidate nearest the middle.** -/
theorem mid_law {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ U, atBest (Mid U) (fun i => ψ (U i)) 0 ∂fracs m =
      ∫⁻ y in Ioo 0 1, ψ y * ENNReal.ofReal (midDens m y) := by
  have e : ∀ᵐ U ∂fracs m, atBest (Mid U) (fun i => ψ (U i)) 0 =
      ∑ i, {U | Mid U i}.indicator (fun U => ψ (U i)) U := by
    filter_upwards [exists_mid] with U ⟨i, hi⟩
    rw [atBest_mid hi, Finset.sum_eq_single i, indicator_of_mem (show U ∈ {U | Mid U i} from hi)]
    · exact fun j _ hj => indicator_of_notMem (fun h : Mid U j => hj (h.unique hi)) _
    · simp
  have hm (i : Fin (m+1)) : Measurable ({U : Fin (m+1) → ℝ | Mid U i}.indicator fun U => ψ (U i)) :=
    (hψ.comp (measurable_pi_apply i)).indicator (mid_meas i)
  rw [lintegral_congr_ae e, lintegral_finsetSum _ fun i _ => hm i]
  simp only [mid_part _ hψ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← lintegral_const_mul _ (show Measurable fun y => ψ y * ENNReal.ofReal ((1-|2*y-1|)^m) from
    hψ.mul (by fun_prop))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
  rw [midDens, ENNReal.ofReal_mul (by positivity)]
  have : ENNReal.ofReal ((m:ℝ)+1) = ((m+1:ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [this]; ring

theorem midDens_flip (m : ℕ) (y : ℝ) : midDens m (1-y) = midDens m y := by
  rw [midDens, midDens, show 2*(1-y)-1 = -(2*y-1) by ring, abs_neg]

theorem edge_mem {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : 0 < 1-|2*y-1| ∧ 1-|2*y-1| ≤ 1 := by
  have : |2*y-1| < 1 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨by linarith, by linarith [abs_nonneg (2*y-1)]⟩

theorem midDens_nonneg {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : 0 < midDens m y := by
  have := (edge_mem hy).1
  unfold midDens; positivity

theorem midDens_le {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : midDens m y ≤ m+1 := by
  have h := edge_mem hy
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h.1.le h.2)

theorem flip_int (φ : ℝ → ℝ) : ∫ y in Ioo 0 1, φ (1-y) = ∫ y in Ioo 0 1, φ y := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left]
  simp

theorem midDens_cont (m : ℕ) : Continuous (midDens m) := by unfold midDens; fun_prop

theorem midDens_int (m : ℕ) : IntegrableOn (midDens m) (Ioo 0 1) :=
  (midDens_cont m).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem midDens_one (m : ℕ) : ∫ y in Ioo 0 1, midDens m y = 1 := by
  have h := mid_law (m := m) (ψ := fun _ => 1) measurable_const
  have e : ∫⁻ U, atBest (Mid U) (fun _ => (1:ℝ≥0∞)) 0 ∂fracs m = 1 := by
    rw [lintegral_congr_ae (g := fun _ => 1), lintegral_one, measure_univ]
    filter_upwards [exists_mid] with U ⟨i, hi⟩
    rw [atBest_mid hi]
  rw [e] at h
  simp only [one_mul] at h
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
    (ae_of_all _ fun y hy => (midDens_nonneg hy).le)) (midDens_cont m).aestronglyMeasurable, ← h]
  rfl

theorem mid_shape (m : ℕ) : Shape (midDens m) where
  meas := (midDens_cont m).measurable
  pos _ hy := midDens_nonneg hy
  bound := ⟨m+1, fun _ hy => midDens_le hy⟩
  one := by
    have c : Continuous fun y => y * midDens m y := continuous_id.mul (midDens_cont m)
    have i1 : IntegrableOn (fun y => y * midDens m y) (Ioo 0 1) :=
      c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h := flip_int fun y => y * midDens m y
    simp only [midDens_flip, sub_mul, one_mul] at h
    rw [integral_sub (midDens_int m) i1, midDens_one] at h
    simp only [mul_assoc]
    rw [integral_const_mul]; linarith
  half := by
    refine ⟨2⁻¹^m, by positivity, fun y hy s hs => ?_⟩
    have h1 := edge_mem hy
    have h2 : 2⁻¹ * (1-|2*y-1|) ≤ 1-|2*s-1| := by
      have a := le_abs_self (2*y-1)
      have b := neg_abs_le (2*y-1)
      have : |2*s-1| ≤ 1 - 2⁻¹ * (1-|2*y-1|) := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hy.1, hy.2]
      linarith
    have h3 := pow_le_pow_left₀ (by linarith [h1.1]) h2 m
    rw [mul_pow] at h3
    have h4 : (0:ℝ) ≤ m+1 := by positivity
    unfold midDens
    calc _ = (m+1) * (2⁻¹^m * (1-|2*y-1|)^m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4

end OracleCount.RandomCuts
