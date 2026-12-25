module

public import RegularSecond.Sharp.Gain

/-! # The mean gain from free phases -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {h a : ℝ} {S : ℕ → Set ℝ} {n : ℕ} {W : Finset ℕ} {bad : Set ℝ} {P T : ℝ}

theorem swing_bdd (hf : Density f f') (hh : 0 < h) (hn : 0 < n) (S : Set ℝ) (X : Fin n → ℝ) :
    |swing f S h a X| ≤ 3 / h := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (quad_bdd (B := 1) (D := 2 / (n * h)) (shiftK_bdd S h a) (fun x => ?_) X).trans_eq ?_
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (n * h))]
    exact mul_le_of_le_one_right (by positivity) (shiftL_bdd hf S h a x)
  · rw [abs_of_nonneg (by positivity)]
    simp
    field_simp
    norm_num

theorem measurable_swing (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) (h a : ℝ) (n : ℕ) :
    Measurable (swing f S h a : (Fin n → ℝ) → ℝ) :=
  measurable_quad (measurable_shiftK hS h a) ((measurable_shiftL hf hS h a).const_mul _)

theorem integrable_swing (hf : Density f f') (hh : 0 < h) (hn : 0 < n) {S : Set ℝ}
    (hS : MeasurableSet S) : Integrable (swing f S h a : (Fin n → ℝ) → ℝ) (sampleLaw f n) := by
  have := hf.isProbability_sample n
  exact integrable_of_bdd (measurable_swing hf.continuous.measurable hS h a n)
    (swing_bdd hf hh hn S)

/-- Almost every sample avoids a set of small mass, up to n times the mass. -/
theorem prob_hit (hf : Density f f') {B : Set ℝ} (hB : MeasurableSet B) (n : ℕ) :
    (sampleLaw f n).real {X | ∃ i, X i ∈ B} ≤ n * ∫ x in B, f x := by
  have hp := hf.isProbability
  have := hf.isProbability_sample n
  have h1 : {X : Fin n → ℝ | ∃ i, X i ∈ B} = ⋃ i, (fun X => X i) ⁻¹' B := by ext; simp
  rw [h1]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have h2 (i : Fin n) : (sampleLaw f n).real ((fun X => X i) ⁻¹' B) = ∫ x in B, f x := by
    rw [← hf.law_real hB]
    exact (measurePreserving_eval (fun _ : Fin n => volume.withDensity
      fun x => ENNReal.ofReal (f x)) i).measureReal_preimage hB.nullMeasurableSet
  simp [h2]

theorem Flexible.gain_ge (H : Flexible f S W h a bad P T) (hf : Density f f') (hn : 0 < n)
    {𝒢 : Set (ℝ × ℝ)} (h𝒢 : ∀ t, 0 ≤ t → (h / (1 + t * h), a / (1 + t * h)) ∈ 𝒢) {ε : ℝ}
    (hε : risk f n h a ≤ bestRisk 𝒢 f n + ε) :
    ∑ j ∈ W, (∫ X, |swing f (S j) h a X| ∂sampleLaw f n -
      ∫ X, swing f (S j) h a X ∂sampleLaw f n) / 2 -
      (2 * P / h + T + ε + W.card * (3 / h) * (n * P)) ≤ gain 𝒢 f n := by
  classical
  have hh := H.pos
  have hp := hf.isProbability_sample n
  -- points outside every bump have no mass
  set off : Set ℝ := (⋃ j, S j)ᶜ ∪ bad with hoff
  have mU : MeasurableSet (⋃ j, S j) := MeasurableSet.iUnion H.meas
  have mB : MeasurableSet off := mU.compl.union H.meas_bad
  have hoffP : ∫ x in off, f x ≤ P := by
    refine le_trans (le_of_eq ?_) H.bad_le
    rw [← integral_indicator mB, ← integral_indicator H.meas_bad]
    congr 1; ext x
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx, indicator_of_mem (Or.inr hx)]
    · rw [indicator_of_notMem hx]
      by_cases hy : f x = 0
      · simp [indicator, hy]
      · obtain ⟨j, hj⟩ := H.supp x hy
        have h' : x ∉ off := by
          rw [hoff, mem_union, mem_compl_iff, not_or, not_not]
          exact ⟨mem_iUnion.mpr ⟨j, hj⟩, hx⟩
        exact indicator_of_notMem h' _
  set E : Set (Fin n → ℝ) := {X | ∃ i, X i ∈ off} with hE
  have mE : MeasurableSet E := by
    have : E = ⋃ i, (fun X => X i) ⁻¹' off := by ext; simp [hE]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurable_pi_apply i mB
  have hEP : (sampleLaw f n).real E ≤ n * P :=
    (prob_hit hf mB n).trans (by gcongr)
  set D : ℝ := W.card * (3 / h) with hD
  have hD0 : 0 ≤ D := by positivity
  have hsw (X : Fin n → ℝ) : -D ≤ ∑ j ∈ W, min 0 (swing f (S j) h a X) := by
    have : ∑ _j ∈ W, (-(3 / h)) ≤ ∑ j ∈ W, min 0 (swing f (S j) h a X) :=
      Finset.sum_le_sum fun j _ => le_min (by have := div_pos three_pos hh; linarith)
        (abs_le.mp (swing_bdd hf hh hn (S j) X)).1
    refine le_trans (le_of_eq ?_) this
    simp [hD]
  have hP0 : 0 ≤ P := (setIntegral_nonneg H.meas_bad fun x _ => hf.nonneg x).trans H.bad_le
  have hT0 : 0 ≤ T := by
    obtain ⟨t, h1, h2, -⟩ := H.grid ∅ (Finset.empty_subset _); exact h1.trans h2
  have key (X : Fin n → ℝ) : bestLoss 𝒢 f X ≤ loss f h a X +
      ∑ j ∈ W, min 0 (swing f (S j) h a X) + (2 * P / h + T) + E.indicator (fun _ => D) X := by
    by_cases hX : X ∈ E
    · rw [indicator_of_mem hX]
      have h1 := bestLoss_le f X (h𝒢 0 le_rfl)
      simp only [zero_mul, add_zero, div_one] at h1
      have : 0 ≤ 2 * P / h := by positivity
      linarith [hsw X]
    · rw [indicator_of_notMem hX, add_zero]
      refine H.select hf hn h𝒢 fun i => ?_
      have h1 : X i ∉ off := fun h' => hX ⟨i, h'⟩
      simp only [hoff, mem_union, mem_compl_iff, not_or, not_not, mem_iUnion] at h1
      exact h1
  have iZ (j : ℕ) : Integrable (fun X : Fin n → ℝ => swing f (S j) h a X) (sampleLaw f n) :=
    integrable_swing hf hh hn (H.meas j)
  have iM (j : ℕ) : Integrable (fun X : Fin n → ℝ => min 0 (swing f (S j) h a X))
      (sampleLaw f n) := (integrable_zero _ _ _).inf (iZ j)
  have iL := integrable_loss (a := a) hf hh n
  have iE : Integrable (E.indicator fun _ => D) (sampleLaw f n) :=
    (integrable_const D).indicator mE
  have i1 := iL.add (integrable_finsetSum W fun j _ => iM j)
  have h1 := integral_mono_of_nonneg (.of_forall fun X => bestLoss_nonneg 𝒢 f X)
    ((i1.add (integrable_const (2 * P / h + T))).add iE) (.of_forall key)
  have e1 : ∫ X, (((fun X : Fin n → ℝ => loss f h a X) + fun X : Fin n → ℝ =>
        ∑ j ∈ W, min 0 (swing f (S j) h a X)) +
      (fun _ : Fin n → ℝ => 2 * P / h + T) + E.indicator fun _ => D) X ∂sampleLaw f n =
      risk f n h a + ∑ j ∈ W, ∫ X, min 0 (swing f (S j) h a X) ∂sampleLaw f n +
        (2 * P / h + T) + (sampleLaw f n).real E * D := by
    rw [integral_add' (i1.add (integrable_const _)) iE, integral_add' i1 (integrable_const _),
      integral_add' iL (integrable_finsetSum W fun j _ => iM j),
      integral_finsetSum _ fun j _ => iM j, integral_indicator_const _ mE]
    simp [risk]
  rw [e1] at h1
  have h2 (j : ℕ) : ∫ X, min 0 (swing f (S j) h a X) ∂sampleLaw f n =
      -((∫ X, |swing f (S j) h a X| ∂sampleLaw f n -
        ∫ X, swing f (S j) h a X ∂sampleLaw f n) / 2) := by
    rw [← integral_sub (iZ j).abs (iZ j), ← integral_div, ← integral_neg]
    congr 1; ext X
    rcases le_total 0 (swing f (S j) h a X) with h' | h'
    · rw [min_eq_left h', abs_of_nonneg h']; ring
    · rw [min_eq_right h', abs_of_nonpos h']; ring
  simp only [h2, Finset.sum_neg_distrib] at h1
  have h3 := mul_le_mul_of_nonneg_right hEP hD0
  rw [gain]
  linarith

/-- The mean of a function of two different observations. -/
theorem integral_two (hf : Density f f') {F : ℝ → ℝ → ℝ}
    (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2)
    {B : ℝ} (hB : ∀ x y, |F x y| ≤ B) {i k : Fin n} (hik : i ≠ k) :
    ∫ X, F (X i) (X k) ∂sampleLaw f n = ∫ x, f x * ∫ y, f y * F x y := by
  have hp := hf.isProbability
  have hs := hf.isProbability_sample n
  set μ := volume.withDensity fun x => ENNReal.ofReal (f x)
  have hind : IndepFun (fun X : Fin n → ℝ => X i) (fun X => X k) (sampleLaw f n) :=
    (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ x => x)
      fun _ => aemeasurable_id).indepFun hik
  have hm : MeasurePreserving (fun X : Fin n → ℝ => (X i, X k)) (sampleLaw f n) (μ.prod μ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply k).aemeasurable).mp hind]
    congr 1
    · exact (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
    · exact (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
  rw [mp_integral hm hF, integral_prod _ (integrable_of_bdd hF fun p => hB _ _)]
  simp only [μ, hf.integral_law]

theorem mean_swing (hf : Density f f') (hh : 0 < h) (hn : 0 < n) {S : Set ℝ}
    (hS : MeasurableSet S) : ∫ X, swing f S h a X ∂sampleLaw f n =
      -((1 + 1 / n) / h * ∫ x, f x * shiftL f S h a x) := by
  have hs := hf.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set V := ∫ x, f x * shiftL f S h a x
  have mK := measurable_shiftK hS h a
  have mL := measurable_shiftL hf.continuous.measurable hS h a
  have i1 (i k : Fin n) : Integrable (fun X : Fin n → ℝ => shiftK S h a (X i) (X k))
      (sampleLaw f n) :=
    integrable_of_bdd (mK.comp (g := fun p : ℝ × ℝ => shiftK S h a p.1 p.2)
      (f := fun X : Fin n → ℝ => (X i, X k)) (by fun_prop)) fun X => shiftK_bdd _ _ _ _ _
  have i2 (i : Fin n) : Integrable (fun X : Fin n → ℝ => 2 / (n * h) * shiftL f S h a (X i))
      (sampleLaw f n) :=
    (integrable_of_bdd (mL.comp (measurable_pi_apply i)) fun X => shiftL_bdd hf _ _ _ _).const_mul _
  have e1 (i : Fin n) : ∑ k, ∫ X, shiftK S h a (X i) (X k) ∂sampleLaw f n = (n - 1) * V := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0 : ∫ X, shiftK S h a (X i) (X i) ∂sampleLaw f n = 0 := by simp [shiftK, eqb]
    rw [h0, zero_add, Finset.sum_congr rfl fun k hk =>
      integral_two hf mK (shiftK_bdd S h a) (Finset.ne_of_mem_erase hk).symm]
    change ∑ _k ∈ _, V = _
    simp [Finset.card_erase_of_mem, Nat.cast_sub (Nat.succ_le_of_lt hn)]
  have e2 (i : Fin n) : ∫ X, 2 / (n * h) * shiftL f S h a (X i) ∂sampleLaw f n =
      2 / (n * h) * V := by rw [integral_const_mul, integral_eval hf mL]
  simp only [swing, quad]
  rw [integral_sub ((integrable_finsetSum _ fun i _ => integrable_finsetSum _
    fun k _ => i1 i k).const_mul _) (integrable_finsetSum _ fun i _ => i2 i), integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i1 i k,
    integral_finsetSum _ fun i _ => i2 i, Finset.sum_congr rfl fun i _ =>
      (integral_finsetSum _ fun k _ => i1 i k).trans (e1 i), Finset.sum_congr rfl fun i _ => e2 i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end OracleCount.RegularSecond
