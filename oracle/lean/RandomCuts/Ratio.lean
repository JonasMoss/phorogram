import RandomCuts.Solve
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Splitting an interval at a random fraction

Let F l be a mean cost of an interval of length l, and let k be a density of the cut fraction. If
F l = 2 ∫ F(yl) k(y) dy up to an error of order l^(3/4), then F l / l converges. This is the
renewal theorem for the step -log y, which has the density 2 y² k(y) at y = exp(-t). -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts

/-- The density of a cut fraction. -/
structure Shape (k : ℝ → ℝ) : Prop where
  meas : Measurable k
  pos : ∀ y ∈ Ioo (0:ℝ) 1, 0 < k y
  bound : ∃ K, ∀ y ∈ Ioo (0:ℝ) 1, k y ≤ K
  one : ∫ y in Ioo 0 1, 2*y*k y = 1
  half : ∃ c > 0, ∀ y ∈ Ioo (0:ℝ) 1, ∀ s ∈ Icc (y/2) y, c * k y ≤ k s

theorem image_exp (a : ℝ) : (fun t => exp (-t)) '' Ioi a = Ioo 0 (exp (-a)) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨exp_pos _, exp_lt_exp.mpr (neg_lt_neg ht)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨-log y, ?_, by simp [exp_log h1]⟩
    have := (log_lt_iff_lt_exp h1).mpr h2
    exact mem_Ioi.mpr (by linarith)

theorem exp_deriv (a : ℝ) : ∀ t ∈ Ioi a, HasDerivWithinAt (fun t => exp (-t)) (-exp (-t)) (Ioi a) t :=
  fun t _ => by simpa using ((hasDerivAt_neg t).exp).hasDerivWithinAt

theorem exp_inj (a : ℝ) : InjOn (fun t => exp (-t)) (Ioi a) := fun _ _ _ _ h =>
  neg_injective (exp_injective h)

theorem subst (φ : ℝ → ℝ) (a : ℝ) :
    ∫ t in Ioi a, exp (-t) * φ (exp (-t)) = ∫ y in Ioo 0 (exp (-a)), φ y := by
  rw [← image_exp a, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (exp_deriv a) (exp_inj a)]
  simp [abs_of_pos (exp_pos _)]

theorem subst_int (φ : ℝ → ℝ) (a : ℝ) :
    IntegrableOn (fun t => exp (-t) * φ (exp (-t))) (Ioi a) ↔ IntegrableOn φ (Ioo 0 (exp (-a))) := by
  rw [← image_exp a, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi (exp_deriv a) (exp_inj a)]
  simp [abs_of_pos (exp_pos _)]

variable {k F : ℝ → ℝ}

/-- The density of the step -log y of the piece that contains a uniform point. -/
def stepOf (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Ioi 0).indicator (fun t => exp (-t) * (2 * exp (-t) * k (exp (-t)))) t

namespace Shape

theorem mass_int (hk : Shape k) : IntegrableOn (fun y => 2*y*k y) (Ioo 0 1) := by
  by_contra h
  have := hk.one
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem tail_eq {t : ℝ} (ht : 0 ≤ t) :
    tail (stepOf k) t = ∫ y in Ioo 0 (exp (-t)), 2*y*k y := by
  rw [← subst, tail]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs =>
    indicator_of_mem (show s ∈ Ioi 0 from ht.trans_lt hs) _

theorem exp_mem {t : ℝ} (ht : 0 < t) : exp (-t) ∈ Ioo (0:ℝ) 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩

theorem step (hk : Shape k) : Step (stepOf k) := by
  have hi : Integrable (stepOf k) := by
    unfold stepOf
    rw [integrable_indicator_iff measurableSet_Ioi, subst_int (fun y => 2*y*k y) 0]
    simpa using hk.mass_int
  have hn (t) : 0 ≤ stepOf k t := by
    unfold stepOf
    refine indicator_nonneg (fun t ht => ?_) t
    have := hk.pos _ (exp_mem ht)
    positivity
  refine ⟨?_, fun t ht => indicator_of_notMem (not_lt.mpr ht) _, fun t ht => ?_, hi, ?_, ?_⟩
  · have := hk.meas
    unfold stepOf
    exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  · unfold stepOf
    rw [indicator_of_mem (mem_Ioi.mpr ht)]
    have := hk.pos _ (exp_mem ht)
    positivity
  · unfold stepOf
    rw [integral_indicator measurableSet_Ioi, subst (fun y => 2*y*k y) 0]
    simpa using hk.one
  · obtain ⟨K, hK⟩ := hk.bound
    have hK0 : 0 ≤ K := (hk.pos (1/2) (by norm_num)).le.trans (hK _ (by norm_num))
    have anti : Antitone (tail (stepOf k)) := fun a b hab =>
      setIntegral_mono_set hi.integrableOn (ae_of_all _ hn) (ae_of_all _ fun _ hx => lt_of_le_of_lt hab hx)
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (one_pos)).const_mul (2*K))
      anti.measurable.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_of_nonneg (show 0 ≤ tail (stepOf k) t from integral_nonneg fun s => hn s),
      tail_eq (le_of_lt ht), neg_one_mul]
    have hs : Ioo 0 (exp (-t)) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (exp_mem ht).2.le
    calc _ ≤ ∫ y in Ioo 0 (exp (-t)), 2*K := by
          refine setIntegral_mono_on (hk.mass_int.mono_set hs) (integrableOn_const (by simp)) measurableSet_Ioo
            fun y hy => ?_
          have h1 := hK y (hs hy)
          have h2 := hk.pos y (hs hy)
          have h3 := (hs hy).2
          have h4 := hy.1
          nlinarith
      _ = 2*K*exp (-t) := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, mul_comm]

/-- The density of the step is at most a constant times its tail. -/
theorem hazard (hk : Shape k) : ∃ A, ∀ t > 0, stepOf k t ≤ A * tail (stepOf k) t := by
  obtain ⟨c, hc, h⟩ := hk.half
  refine ⟨4/c, fun t ht => ?_⟩
  have hy := exp_mem ht
  rw [tail_eq (le_of_lt ht), stepOf, indicator_of_mem (mem_Ioi.mpr ht)]
  set y := exp (-t)
  have hk0 := hk.pos y hy
  have i1 : IntegrableOn (fun s => 2*s*k s) (Ioo 0 y) := hk.mass_int.mono_set (Ioo_subset_Ioo_right hy.2.le)
  have hs : Ioo (y/2) y ⊆ Ioo 0 y := Ioo_subset_Ioo_left (by linarith [hy.1])
  have low : c*(y*(y/2)*k y) ≤ ∫ s in Ioo 0 y, 2*s*k s :=
    calc _ = ∫ _ in Ioo (y/2) y, y*(c*k y) := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hy.1]), smul_eq_mul]
          ring
      _ ≤ ∫ s in Ioo (y/2) y, 2*s*k s := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (i1.mono_set hs) measurableSet_Ioo fun s hs => ?_
          have h1 := h y hy s ⟨hs.1.le, hs.2.le⟩
          have h2 : 0 ≤ c * k y := by positivity
          have h3 := hs.1
          have h4 := hy.1
          exact mul_le_mul (by linarith) h1 h2 (by linarith)
      _ ≤ _ := setIntegral_mono_set i1 ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => by
          have := hk.pos s ⟨hs.1, hs.2.trans hy.2⟩
          have := hs.1
          positivity)) (ae_of_all _ hs)
  calc y*(2*y*k y) = 4/c*(c*(y*(y/2)*k y)) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

end Shape

/-- F(exp x)/exp x to the right of 0. -/
def scaled (F : ℝ → ℝ) : ℝ → ℝ := (Ici 0).indicator fun x => F (exp x) / exp x

/-- **The cost per unit of length converges.** -/
theorem ratio_limit (hk : Shape k) (hF : Measurable F) (h0 : ∀ l > 0, 0 ≤ F l)
    (hb : ∀ X, ∃ B, ∀ l, 0 < l → l ≤ X → F l ≤ B) {D : ℝ}
    (hs : ∀ l ≥ 1, |F l - 2 * ∫ y in Ioo 0 1, F (y*l) * k y| ≤ D * l^(3/4:ℝ)) :
    ∃ C, 0 ≤ C ∧ Tendsto (fun l => F l / l) atTop (𝓝 C) := by
  obtain ⟨A, hA⟩ := hk.hazard
  obtain ⟨K, hK⟩ := hk.bound
  obtain ⟨B, hB⟩ := hb 1
  have hK0 : 0 ≤ K := (hk.pos (1/2) (by norm_num)).le.trans (hK _ (by norm_num))
  have hB0 : 0 ≤ B := (h0 1 one_pos).trans (hB 1 one_pos le_rfl)
  have hm : Measurable (scaled F) := Measurable.indicator (by fun_prop) measurableSet_Ici
  have sn (x) : 0 ≤ scaled F x :=
    indicator_nonneg (fun x _ => div_nonneg (h0 _ (exp_pos x)) (exp_pos x).le) x
  have sl : ∀ x < 0, scaled F x = 0 := fun x hx => indicator_of_notMem (not_le.mpr hx) _
  have sb (X) : ∃ B, ∀ x ≤ X, scaled F x ≤ B := by
    obtain ⟨B, hB⟩ := hb (exp X)
    refine ⟨max B 0, fun x hx => ?_⟩
    rcases lt_or_ge x 0 with h | h
    · rw [sl x h]; exact le_max_right _ _
    · rw [scaled, indicator_of_mem (mem_Ici.mpr h)]
      have h1 := hB _ (exp_pos x) (exp_le_exp.mpr hx)
      refine (div_le_self (h0 _ (exp_pos x)) (one_le_exp h)).trans (h1.trans (le_max_left _ _))
  have sz : ∀ x ≥ 0, |scaled F x - ∫ t, stepOf k t * scaled F (x-t)| ≤ (D+2*(K*B)) * exp (-(1/4)*x) := by
    intro x hx
    set l := exp x with hl
    have l1 : 1 ≤ l := one_le_exp hx
    have l0 : 0 < l := exp_pos x
    obtain ⟨B', hB'⟩ := hb l
    have ik : IntegrableOn (fun y => F (y*l) * k y) (Ioo 0 1) := by
      refine Measure.integrableOn_of_bounded (M := B'*K) (by simp) ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy => ?_))
      · exact ((hF.comp (measurable_id.mul_const l)).mul hk.meas).aestronglyMeasurable
      · have p1 : 0 < y*l := mul_pos hy.1 l0
        have p2 := h0 _ p1
        have p3 := hB' _ p1 (mul_le_of_le_one_left l0.le hy.2.le)
        rw [Real.norm_of_nonneg (mul_nonneg p2 (hk.pos y hy).le)]
        exact mul_le_mul p3 (hK y hy) (hk.pos y hy).le (p2.trans p3)
    have e : ∫ t, stepOf k t * scaled F (x-t) = (2 * ∫ y in Ico (1/l) 1, F (y*l) * k y) / l := by
      have e1 : (fun t => stepOf k t * scaled F (x-t)) = (Ioi 0).indicator fun t =>
          exp (-t) * ((Ici (1/l)).indicator (fun y => 2/l * (F (y*l) * k y)) (exp (-t))) := by
        funext t
        by_cases h1 : t ∈ Ioi (0:ℝ)
        · rw [indicator_of_mem h1, stepOf, indicator_of_mem h1, scaled]
          have h3 : (t ≤ x) ↔ exp (-t) ∈ Ici (1/l) := by
            rw [mem_Ici, one_div, hl, ← exp_neg, exp_le_exp, neg_le_neg_iff]
          by_cases h2 : t ≤ x
          · rw [indicator_of_mem (h3.mp h2), indicator_of_mem (show x-t ∈ Ici 0 from sub_nonneg.mpr h2)]
            have h4 : exp (x-t) = exp (-t) * l := by rw [hl, ← exp_add]; ring_nf
            rw [h4]
            have := exp_pos (-t)
            field_simp
          · rw [indicator_of_notMem (fun h => h2 (h3.mpr h)), indicator_of_notMem (by simpa using h2)]
            simp
        · rw [indicator_of_notMem h1, stepOf, indicator_of_notMem h1, zero_mul]
      rw [e1, integral_indicator measurableSet_Ioi, subst, neg_zero, exp_zero,
        setIntegral_indicator measurableSet_Ici]
      have e2 : Ioo (0:ℝ) 1 ∩ Ici (1/l) = Ico (1/l) 1 := by
        ext y
        have : 0 < 1/l := by positivity
        simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨this.trans_le h.1, h.2⟩, h.1⟩⟩
      rw [e2, integral_const_mul]; ring
    have il : 1/l ≤ 1 := (div_le_one l0).mpr l1
    have ip : 0 < 1/l := by positivity
    have sp : ∫ y in Ioo 0 1, F (y*l) * k y =
        (∫ y in Ioo 0 (1/l), F (y*l) * k y) + ∫ y in Ico (1/l) 1, F (y*l) * k y := by
      rw [← Ioo_union_Ico_eq_Ioo ip il] at ik ⊢
      exact setIntegral_union (disjoint_left.mpr fun y h1 h2 => absurd h1.2 (not_lt.mpr h2.1)) measurableSet_Ico
        (ik.mono_set subset_union_left) (ik.mono_set subset_union_right)
    have sm : |∫ y in Ioo 0 (1/l), F (y*l) * k y| ≤ K*B := by
      have := norm_setIntegral_le_of_norm_le_const (C := K*B) (s := Ioo 0 (1/l)) (μ := volume) (f := fun y => F (y*l) * k y)
        (by simp) fun y hy => ?_
      · refine this.trans ?_
        rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ip.le]
        exact mul_le_of_le_one_right (by positivity) il
      · have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, hy.2.trans_le il⟩
        have p1 : 0 < y*l := mul_pos hy.1 l0
        have p3 := hB _ p1 ((lt_div_iff₀ l0).mp hy.2).le
        rw [Real.norm_of_nonneg (mul_nonneg (h0 _ p1) (hk.pos y hy').le), mul_comm]
        exact mul_le_mul (hK y hy') p3 (h0 _ p1) hK0
    have hsl := hs l l1
    rw [sp] at hsl
    rw [e, scaled, indicator_of_mem (mem_Ici.mpr hx), ← hl, ← sub_div, abs_div, abs_of_pos l0, div_le_iff₀ l0]
    have pw : exp (-(1/4)*x) * l = l^(3/4:ℝ) := by
      rw [hl, ← exp_add, ← exp_mul]; ring_nf
    rw [mul_assoc, pw]
    have one : 1 ≤ l^(3/4:ℝ) := one_le_rpow l1 (by norm_num)
    have kb : 0 ≤ K*B := by positivity
    have := abs_le.mp hsl
    have := abs_le.mp sm
    have : 2*(K*B) ≤ 2*(K*B)*l^(3/4:ℝ) := le_mul_of_one_le_right (by positivity) one
    rw [abs_le, add_mul]
    constructor <;> linarith
  obtain ⟨C, hC, h⟩ := hk.step.solve hA hm sn sl sb (by norm_num : (0:ℝ) < 1/4) sz
  refine ⟨C, hC, (h.comp tendsto_log_atTop).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with l hl
  rw [Function.comp, scaled, indicator_of_mem (mem_Ici.mpr (log_nonneg hl)), exp_log (by linarith)]

end OracleCount.RandomCuts
