module

public import CountClt.LimitZoom
public import CountClt.Transfer
public import TameBins.NormalOutside
import Mathlib.Tactic

/-!
# A window on the line and a window in the unit interval

The map `x ↦ t + s x` takes the window `[a,b)` of the problem for f to a window of the problem for
g, if `f x = s g (t + s x)` in the window. The counts are the same (`win_zoom`), and the data in the
window have the same law in the Poisson model (`law_zoom`). For a fixed size of the sample, a
statistic of the data outside of the window of f may be replaced by a function of the number of
data outside of the window of g (`exists_outside`).
-/

open MeasureTheory ProbabilityTheory Set Filter Complex WithLp
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Normal
open OracleCount OracleCount.CLT OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {n : ℕ} {t s a b l r : ℝ}

/-- In the window, f is g in other units. -/
structure Scaled (f g : ℝ → ℝ) (t s a b : ℝ) : Prop where
  pos : 0 < s
  eq : ∀ x ∈ Icc a b, f x = s * g (t + s*x)

/-! ### The counts -/

theorem Scaled.cost (h : Scaled f g t s a b) (hab : a < b) {C : Bins} (hC : FreePartition C)
    (w : Batch) : winCost f n w (C.image (affBin a b)) =
      s * winCost g n (zoom t s w) (C.image (affBin (t+s*a) (t+s*b))) := by
  have hab' := zoom_mono (t := t) h.pos hab
  rw [winCost, winCost, Finset.sum_image fun e _ d _ hed => affBin_inj hab hed,
    Finset.sum_image fun e _ d _ hed => affBin_inj hab' hed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hC.proper e he
  have h4 := (aff_le hab).mpr h1
  have h5 := (aff_le hab).mpr h3
  have hlr := (aff_lt hab).mpr h2
  rw [aff_zero] at h4
  rw [aff_one] at h5
  simp only [affBin, ← zoom_aff]
  set l := aff a b e.1
  set r := aff a b e.2
  have hs := h.pos.ne'
  have h6 := (sub_pos.mpr hlr).ne'
  simp only [binCost, cnt_zoom h.pos]
  have e : ∫ x in l..r, (f x - cnt w l r/(n*(r-l)))^2 = ∫ x in l..r, s^2 *
      (fun y => (g y - cnt w l r/(n*((t+s*r)-(t+s*l))))^2) (t + s*x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlr.le] at hx
    simp only [h.eq x ⟨h4.trans hx.1, hx.2.trans h5⟩]
    rw [← mul_pow]
    congr 1
    rw [show (t+s*r)-(t+s*l) = s*(r-l) by ring, mul_sub]
    rcases eq_or_ne (n:ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul
    (fun y => (g y - cnt w l r/(n*((t+s*r)-(t+s*l))))^2) hs, smul_eq_mul]
  generalize (∫ x in t+s*l..t+s*r, (g x - cnt w l r/(n*((t+s*r)-(t+s*l))))^2) = A
  field_simp

/-- **The counts are the same.** -/
theorem Scaled.winCounts (h : Scaled f g t s a b) (hab : a < b) (w : Batch) :
    winCounts f n a b w = winCounts g n (t+s*a) (t+s*b) (zoom t s w) := by
  have hab' := zoom_mono (t := t) h.pos hab
  have hκ := h.pos
  have back {C : Bins} (hC : FreePartition C) := (partOn_aff hab).mpr (PartOn.free.mpr hC)
  have back' {C : Bins} (hC : FreePartition C) := (partOn_aff hab').mpr (PartOn.free.mpr hC)
  ext m
  constructor
  · intro hm e he
    obtain ⟨P, hP, h1, h2⟩ := hm (s*e) (by positivity)
    obtain ⟨C, hC, rfl⟩ := exists_aff hab hP
    refine ⟨_, back' hC, fun Q hQ => ?_, (occ_zoom h.pos hab C).trans h2⟩
    obtain ⟨D, hD, rfl⟩ := exists_aff hab' hQ
    have h3 := h1 _ (back hD)
    rw [h.cost hab hC, h.cost hab hD, ← mul_add] at h3
    exact le_of_mul_le_mul_left h3 hκ
  · intro hm e he
    obtain ⟨P, hP, h1, h2⟩ := hm (e/s) (by positivity)
    obtain ⟨C, hC, rfl⟩ := exists_aff hab' hP
    refine ⟨_, back hC, fun Q hQ => ?_, (occ_zoom h.pos hab C).symm.trans h2⟩
    obtain ⟨D, hD, rfl⟩ := exists_aff hab hQ
    rw [h.cost hab hC, h.cost hab hD]
    refine (mul_le_mul_of_nonneg_left (h1 _ (back' hD)) hκ.le).trans (le_of_eq ?_)
    rw [mul_add, mul_div_cancel₀ _ hκ.ne']

theorem Scaled.win {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} (h : Scaled f g t s a b)
    (hw : IsWin win) (hab : a < b) (n : ℕ) :
    win f n a b = win g n (t+s*a) (t+s*b) ∘ zoom t s := by
  funext w
  rcases hw with rfl | rfl <;> simp only [Function.comp, winLo, winHi, h.winCounts hab w]

/-! ### The law of the data -/

/-- The map takes the law μ on [a,b) to the law ν on the image. -/
structure Moved (μ ν : Measure ℝ) (t s a b : ℝ) : Prop where
  pos : 0 < s
  eq : (μ.map fun x => t + s*x).restrict (Ico (t+s*a) (t+s*b)) =
    ν.restrict (Ico (t+s*a) (t+s*b))

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **The law of the data in the window**, as in `Zoomed.law`. -/
theorem Moved.law (h : Moved μ ν t s a b) {α : Type*} [MeasurableSpace α] {Φ : Batch → α}
    (hΦ : Measurable[countField (Ico (t+s*a) (t+s*b))] Φ) :
    (poissonSample μ n).map (Φ ∘ zoom t s) = (poissonSample ν n).map Φ := by
  set A := Ico (t+s*a) (t+s*b)
  let κ := {S : Set ℝ // MeasurableSet S ∧ S ⊆ A}
  have hz : Measurable fun x : ℝ => t + s*x := by fun_prop
  have hX (S : κ) : Measurable fun w => countIn S.1 (zoom t s w) :=
    (measurable_countIn S.2.1).comp (zoom_meas t s)
  have hY (S : κ) : Measurable (countIn S.1) := measurable_countIn S.2.1
  have key : (poissonSample μ n).map (fun w (S : κ) => countIn S.1 (zoom t s w)) =
      (poissonSample ν n).map fun w (S : κ) => countIn S.1 w := by
    refine counts_law_of_char hX hY fun J u => ?_
    let F := countTest (fun S : ↥J => S.1.1) u
    have hF : Measurable F := measurable_countTest (fun S : ↥J => S.1.2.1) u
    have h1 (v : Batch) : (∑ S : ↥J, (countIn S.1.1 v:ℝ) * u S) = ∑ k, F (v.2 k) :=
      countTest_sum (fun S : ↥J => S.1.1) u v
    simp only [h1]
    have h2 := poissonSample_char μ n (hF.comp hz)
    have h3 := poissonSample_char ν n hF
    refine h2.trans (Eq.trans ?_ h3.symm)
    congr 2
    have h0 : ∀ x, x ∉ A → phase F x = 0 := fun x hx => by
      have : F x = 0 := Finset.sum_eq_zero fun S _ =>
        indicator_of_notMem (fun h' => hx (S.1.2.2 h')) _
      simp [phase, this]
    have mF : Measurable (phase F) := by unfold phase; fun_prop
    have h4 := congrArg (fun m : Measure ℝ => ∫ x, phase F x ∂m) h.eq
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      integral_map hz.aemeasurable mF.aestronglyMeasurable] at h4
    exact h4
  ext E hE
  have m2 : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  rw [Measure.map_apply (m2.comp (zoom_meas t s)) hE, Measure.map_apply m2 hE, preimage_comp]
  obtain ⟨D, hD, e⟩ := hΦ hE
  rw [← e]
  have h1 := congrArg (fun m => m D) key
  rwa [Measure.map_apply (Measurable.of_eval hX) hD, Measure.map_apply (Measurable.of_eval hY) hD]
    at h1

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Moved.mass (h : Moved μ ν t s a b) :
    μ.real (Ico a b) = ν.real (Ico (t+s*a) (t+s*b)) := by
  have h1 := congrArg (fun m : Measure ℝ => m (Ico (t+s*a) (t+s*b))) h.eq
  simp only [Measure.restrict_apply_self] at h1
  rw [Measure.map_apply (by fun_prop) measurableSet_Ico] at h1
  change μ {x | t + s*x ∈ Ico (t+s*a) (t+s*b)} = _ at h1
  rw [zoom_Ico h.pos] at h1
  rw [measureReal_def, measureReal_def, h1]

/-! ### A fixed size of the sample -/

theorem count_split {S : Set ℝ} (w : Batch) : w.1 = countIn S w + countIn Sᶜ w := by
  have h2 := countIn_union (disjoint_compl_right (a := S)) w
  rw [union_compl_self] at h2
  rw [← h2, countIn_eq]; simp

theorem count_set {S A : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ A) (k : ℕ) :
    MeasurableSet[countField A] {w | countIn S w = k} :=
  countIn_field hS h (measurableSet_singleton k)

theorem central (n : ℕ) : 0 < (poissonMeasure (n:ℝ≥0)).real {n} := by
  rw [poissonMeasure_real_singleton]
  rcases n with _ | n
  · simp
  · push_cast; positivity

/-- The mean for a fixed size of the sample, from the Poisson means of both factors. -/
theorem mean_split (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    {F Φ : Batch → ℂ} (hF : Measurable[countField S] F) (hΦ : Measurable[countField Sᶜ] Φ)
    {B : ℝ} (hF1 : ∀ w, ‖F w‖ ≤ B) (hΦ1 : ∀ w, ‖Φ w‖ ≤ 1) (n : ℕ) :
    ((poissonMeasure (n:ℝ≥0)).real {n} : ℂ) * ∫ X, F (draw n X) * Φ (draw n X) ∂iidLaw μ n =
      ∑ k ∈ Finset.range (n+1), (∫ w, {w | countIn S w = n-k}.indicator F w ∂poissonSample μ n) *
        ∫ w, {w | countIn Sᶜ w = k}.indicator Φ w ∂poissonSample μ n := by
  classical
  set P := poissonSample μ n
  have hFm : Measurable F := hF.mono (countField_le _) le_rfl
  have hΦm : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF1 ⟨0, fun i => i.elim0⟩)
  have mF (k) : Measurable[countField S] ({w | countIn S w = k}.indicator F) := by
    have := count_set hS subset_rfl k
    let _ : MeasurableSpace Batch := countField S
    exact hF.indicator this
  have mΦ (k) : Measurable[countField Sᶜ] ({w | countIn Sᶜ w = k}.indicator Φ) := by
    have := count_set hS.compl subset_rfl k
    let _ : MeasurableSpace Batch := countField Sᶜ
    exact hΦ.indicator this
  have iF (k) : Integrable ({w | countIn S w = k}.indicator F) P :=
    (Integrable.of_bound hFm.aestronglyMeasurable B (ae_of_all _ hF1)).indicator
      (countField_le _ _ (count_set hS subset_rfl k))
  have hN : MeasurableSet {w : Batch | w.1 = n} := measurable_size (measurableSet_singleton n)
  have h1 : ((poissonMeasure (n:ℝ≥0)).real {n} : ℂ) *
      ∫ X, F (draw n X) * Φ (draw n X) ∂iidLaw μ n = ∫ w in {w | w.1 = n}, F w * Φ w ∂P := by
    rw [poissonSample_restrict, integral_smul_measure, integral_map (measurable_draw n).aemeasurable
      (show Measurable fun w => F w * Φ w from hFm.mul hΦm).aestronglyMeasurable,
      Complex.real_smul]
    rfl
  rw [h1, ← integral_indicator hN]
  have e : {w : Batch | w.1 = n}.indicator (fun w => F w * Φ w) = fun w =>
      ∑ k ∈ Finset.range (n+1), {w | countIn S w = n-k}.indicator F w *
        {w | countIn Sᶜ w = k}.indicator Φ w := by
    funext w
    have hw := count_split (S := S) w
    by_cases h : w.1 = n
    · rw [indicator_of_mem (s := {w : Batch | w.1 = n}) h, Finset.sum_eq_single (countIn Sᶜ w)]
      · rw [indicator_of_mem (s := {w' | countIn S w' = n - countIn Sᶜ w})
          (show countIn S w = n - countIn Sᶜ w by omega),
          indicator_of_mem (s := {w' | countIn Sᶜ w' = countIn Sᶜ w}) rfl]
      · intro k _ hk
        rw [indicator_of_notMem (s := {w' | countIn Sᶜ w' = k}) (fun h' => hk h'.symm), mul_zero]
      · intro h'
        exact absurd (Finset.mem_range.mpr (by omega)) h'
    · rw [indicator_of_notMem (s := {w : Batch | w.1 = n}) h]
      refine (Finset.sum_eq_zero fun k hk => ?_).symm
      have hk := Finset.mem_range.mp hk
      by_cases h2 : countIn Sᶜ w = k
      · rw [indicator_of_notMem (s := {w | countIn S w = n-k})
          (fun h3 : countIn S w = n-k => h (by omega)), zero_mul]
      · rw [indicator_of_notMem (s := {w | countIn Sᶜ w = k}) h2, mul_zero]
  have hi (k) := fun_indep (μ := μ) (n := n) (disjoint_compl_right (a := S)) (mF (n-k)) (mΦ k)
  have iΦ (k) : Integrable ({w | countIn Sᶜ w = k}.indicator Φ) P :=
    (Integrable.of_bound hΦm.aestronglyMeasurable 1 (ae_of_all _ hΦ1)).indicator
      (countField_le _ _ (count_set hS.compl subset_rfl k))
  rw [e, integral_finsetSum _ fun k _ =>
    show Integrable (fun w => {w | countIn S w = n-k}.indicator F w *
      {w | countIn Sᶜ w = k}.indicator Φ w) P from (hi k).integrable_mul (iF _) (iΦ k)]
  exact Finset.sum_congr rfl fun k _ => (hi k).integral_fun_mul_eq_mul_integral
    (iF _).aestronglyMeasurable (iΦ k).aestronglyMeasurable

theorem zoom_field (hs : 0 < s) (t a b : ℝ) {α : Type*} [MeasurableSpace α] {F : Batch → α}
    (hF : Measurable[countField (Ico (t+s*a) (t+s*b))] F) :
    Measurable[countField (Ico a b)] (F ∘ zoom t s) := by
  refine hF.comp ?_
  let _ : MeasurableSpace Batch := countField (Ico a b)
  refine measurable_iff_comap_le.mpr ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  refine Measurable.of_eval fun S => ?_
  refine countIn_field (S := {x | t + s*x ∈ S.1}) (S.2.1.preimage (by fun_prop)) fun x hx => ?_
  have := S.2.2 hx
  rwa [← zoom_Ico hs t a b]

/-- Two means for a fixed size of the sample agree, if the means over the outside agree. -/
theorem Moved.core (h : Moved μ ν t s a b) {Φ Ψ : Batch → ℂ}
    (hΦ : Measurable[countField (Ico a b)ᶜ] Φ) (hΦ1 : ∀ w, ‖Φ w‖ ≤ 1)
    (hΨ : Measurable[countField (Ico (t+s*a) (t+s*b))ᶜ] Ψ) (hΨ1 : ∀ w, ‖Ψ w‖ ≤ 1)
    (he : ∀ k, ∫ w, {w | countIn (Ico a b)ᶜ w = k}.indicator Φ w ∂poissonSample μ n =
      ∫ w, {w | countIn (Ico (t+s*a) (t+s*b))ᶜ w = k}.indicator Ψ w ∂poissonSample ν n)
    {F : Batch → ℂ} {B : ℝ} (hF : Measurable[countField (Ico (t+s*a) (t+s*b))] F)
    (hF1 : ∀ w, ‖F w‖ ≤ B) :
    ∫ X, F (zoom t s (draw n X)) * Φ (draw n X) ∂iidLaw μ n =
      ∫ X, F (draw n X) * Ψ (draw n X) ∂iidLaw ν n := by
  have h1 := mean_split μ measurableSet_Ico (zoom_field h.pos t a b hF) hΦ
    (fun w => hF1 (zoom t s w)) hΦ1 n
  have h2 := mean_split ν measurableSet_Ico hF hΨ hF1 hΨ1 n
  have h3 : ((poissonMeasure (n:ℝ≥0)).real {n} : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (central n).ne'
  refine mul_left_cancel₀ h3 (h1.trans (Eq.trans ?_ h2.symm))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he k]
  congr 1
  set S := Ico (t+s*a) (t+s*b)
  have mF : Measurable[countField S] ({w | countIn S w = n-k}.indicator F) := by
    have := count_set (S := S) measurableSet_Ico subset_rfl (n-k)
    let _ : MeasurableSpace Batch := countField S
    exact hF.indicator this
  have mF' := mF.mono (countField_le _) le_rfl
  have h4 := congrArg (fun m : Measure ℂ => ∫ z, z ∂m) (h.law (n := n) mF)
  rw [integral_map (mF'.comp (zoom_meas t s)).aemeasurable (by fun_prop),
    integral_map mF'.aemeasurable (by fun_prop)] at h4
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) h4
  simp only [indicator, mem_ofPred_eq, Function.comp]
  have e : countIn S (zoom t s w) = countIn (Ico a b) w := cnt_zoom h.pos t w a b
  simp only [e]

theorem Moved.out_law (h : Moved μ ν t s a b) (k : ℕ) :
    (poissonSample μ n).real {w | countIn (Ico a b)ᶜ w = k} =
      (poissonSample ν n).real {w | countIn (Ico (t+s*a) (t+s*b))ᶜ w = k} := by
  have key (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {S : Set ℝ} (hS : MeasurableSet S) :
      (poissonSample ρ n).real {w | countIn S w = k} =
        (poissonMeasure ((n:ℝ≥0) * (ρ.real S).toNNReal)).real {k} := by
    have h1 := countIn_law ρ n hS
    have h2 : (ρ.real S).toNNReal = (ρ S).toNNReal := by
      rw [measureReal_def, ← ENNReal.toNNReal_toReal_eq]
    rw [h2, ← h1, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_countIn hS) (measurableSet_singleton k)]
    rfl
  rw [key μ measurableSet_Ico.compl, key ν measurableSet_Ico.compl,
    probReal_compl_eq_one_sub measurableSet_Ico, probReal_compl_eq_one_sub measurableSet_Ico, h.mass]

/-- **The data outside.** For every statistic Φ of the data outside of the window of the first
problem there is a function A of the number of data outside of the window of the second problem,
such that both have the same mean if they are multiplied with the same statistic of the data in the
window. -/
theorem Moved.exists_outside (h : Moved μ ν t s a b) {Φ : Batch → ℂ}
    (hΦ : Measurable[countField (Ico a b)ᶜ] Φ) (hΦ1 : ∀ w, ‖Φ w‖ ≤ 1) (n : ℕ) :
    ∃ A : ℕ → ℂ, (∀ k, ‖A k‖ ≤ 1) ∧
      ∀ (F : Batch → ℂ) (B : ℝ), Measurable[countField (Ico (t+s*a) (t+s*b))] F →
        (∀ w, ‖F w‖ ≤ B) →
        ∫ X, F (zoom t s (draw n X)) * Φ (draw n X) ∂iidLaw μ n =
          ∫ X, F (draw n X) * A (countIn (Ico (t+s*a) (t+s*b))ᶜ (draw n X)) ∂iidLaw ν n := by
  set S := (Ico (t+s*a) (t+s*b))ᶜ with hS
  let I (k : ℕ) : ℂ := ∫ w, {w | countIn (Ico a b)ᶜ w = k}.indicator Φ w ∂poissonSample μ n
  let p (k : ℕ) : ℝ := (poissonSample ν n).real {w | countIn S w = k}
  let A (k : ℕ) : ℂ := I k / p k
  have hSm : MeasurableSet S := measurableSet_Ico.compl
  have hI (k) : ‖I k‖ ≤ p k := by
    have m1 : MeasurableSet {w : Batch | countIn (Ico a b)ᶜ w = k} :=
      countField_le _ _ (count_set measurableSet_Ico.compl subset_rfl k)
    simp only [I, p]
    rw [← h.out_law, integral_indicator m1]
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) (measure_lt_top _ _)
      fun w _ => hΦ1 w).trans (by rw [one_mul])
  have hA (k) : ‖A k‖ ≤ 1 := by
    simp only [A]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    exact div_le_one_of_le₀ (hI k) measureReal_nonneg
  have hΨ : Measurable[countField S] fun w => A (countIn S w) :=
    (measurable_of_countable A).comp (countIn_field hSm subset_rfl)
  refine ⟨A, hA, fun F B hF hF1 =>
    h.core hΦ hΦ1 hΨ (fun w => hA _) (fun k => ?_) hF hF1⟩
  have m1 : MeasurableSet {w : Batch | countIn S w = k} :=
    countField_le _ _ (count_set hSm subset_rfl k)
  have e : {w | countIn S w = k}.indicator (fun w => A (countIn S w)) =
      {w | countIn S w = k}.indicator fun _ => A k := by
    funext w
    by_cases h1 : w ∈ {w | countIn S w = k}
    · rw [indicator_of_mem h1, indicator_of_mem h1, show countIn S w = k from h1]
    · rw [indicator_of_notMem h1, indicator_of_notMem h1]
  change I k = _
  rw [e, integral_indicator_const _ m1, Complex.real_smul]
  change I k = p k * (I k / p k)
  by_cases h0 : p k = 0
  · have := hI k
    rw [h0] at this ⊢
    rw [norm_le_zero_iff.mp this]; simp
  · rw [mul_div_cancel₀]; exact Complex.ofReal_ne_zero.mpr h0

/-- The law of a statistic of the data in the window, for a fixed size of the sample. -/
theorem Moved.iid (h : Moved μ ν t s a b) {T : Batch → ℝ}
    (hT : Measurable[countField (Ico (t+s*a) (t+s*b))] T) (n : ℕ) :
    (iidLaw μ n).map (fun X => T (zoom t s (draw n X))) =
      (iidLaw ν n).map fun X => T (draw n X) := by
  have hTm := hT.mono (countField_le _) le_rfl
  ext E hE
  let F (w : Batch) : ℂ := (T ⁻¹' E).indicator (fun _ => 1) w
  have hF : Measurable[countField (Ico (t+s*a) (t+s*b))] F := by
    have := hT hE
    let _ : MeasurableSpace Batch := countField (Ico (t+s*a) (t+s*b))
    exact measurable_const.indicator this
  have h1 := h.core (n := n) (Φ := fun _ => 1) (Ψ := fun _ => 1) (F := F) (B := 1)
    (@measurable_const _ _ _ (countField _) _) (by simp) (@measurable_const _ _ _ (countField _) _)
    (by simp) (fun k => by
      rw [integral_indicator_const _ (countField_le _ _ (count_set measurableSet_Ico.compl
        subset_rfl k)), integral_indicator_const _ (countField_le _ _
        (count_set measurableSet_Ico.compl subset_rfl k)), h.out_law]) hF
    (fun w => by simp only [F, indicator]; split_ifs <;> simp)
  simp only [mul_one, F] at h1
  have m1 : MeasurableSet ((fun X => T (zoom t s (draw n X))) ⁻¹' E) :=
    (hTm.comp ((zoom_meas t s).comp (measurable_draw n))) hE
  have m2 : MeasurableSet ((fun X => T (draw n X)) ⁻¹' E) := (hTm.comp (measurable_draw n)) hE
  have h2 : ((iidLaw μ n).real ((fun X => T (zoom t s (draw n X))) ⁻¹' E) : ℂ) =
      (iidLaw ν n).real ((fun X => T (draw n X)) ⁻¹' E) := by
    have k1 := integral_indicator_const (μ := iidLaw μ n) (1:ℂ) m1
    have k2 := integral_indicator_const (μ := iidLaw ν n) (1:ℂ) m2
    rw [Complex.real_smul, mul_one] at k1 k2
    rw [← k1, ← k2]; exact h1
  have m3 : Measurable fun X : Fin n → ℝ => T (zoom t s (draw n X)) :=
    hTm.comp ((zoom_meas t s).comp (measurable_draw n))
  have m4 : Measurable fun X : Fin n → ℝ => T (draw n X) := hTm.comp (measurable_draw n)
  rw [Measure.map_apply m3 hE, Measure.map_apply m4 hE]
  exact (measureReal_eq_measureReal_iff).mp (Complex.ofReal_injective h2)

end TameBins.Normal
