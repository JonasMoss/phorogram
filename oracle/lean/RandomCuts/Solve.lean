import RandomCuts.Renewal
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # The renewal theorem without a bound given in advance

Let H ≥ 0 vanish to the left of 0, be bounded on bounded sets, and solve H = g * H + z on x ≥ 0
with |z x| ≤ D exp(-θx). If g ≤ A tail g, then H is bounded: the integral of tail(t) H(x-t) equals
the integral of z up to x. So H converges by `Step.converge`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
variable {g H : ℝ → ℝ}
namespace Step

theorem front (hg : Step g) {s X : ℝ} (hs : 0 ≤ s) (hX : 0 ≤ X) :
    ∫ x in Ioc 0 X, g (x-s) = 1 - tail g (X-s) := by
  have e1 : ∫ x in Ioc 0 X, g (x-s) = ∫ x in (0-s)..(X-s), g x := by
    rw [← intervalIntegral.integral_of_le hX, intervalIntegral.integral_comp_sub_right]
  have e2 : ∫ x in Iic (0-s), g x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => hg.left x (by linarith [mem_Iic.mp hx])
  have e3 := intervalIntegral.integral_Iic_sub_Iic (a := 0-s) (b := X-s) hg.int.integrableOn hg.int.integrableOn
  have e4 := intervalIntegral.integral_Iic_add_Ioi (b := X-s) hg.int.integrableOn hg.int.integrableOn
  rw [hg.one] at e4
  rw [e1, ← e3, e2, tail]; linarith

/-- The part of H on [0,X]. -/
def part (H : ℝ → ℝ) (X : ℝ) : ℝ → ℝ := (Icc 0 X).indicator H

theorem part_int (hm : Measurable H) (h0 : ∀ x, 0 ≤ H x) {X B : ℝ} (hb : ∀ x ≤ X, H x ≤ B) :
    Integrable (part H X) := by
  rw [part, integrable_indicator_iff measurableSet_Icc]
  exact Measure.integrableOn_of_bounded (M := B) (by simp) hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx => by
      rw [Real.norm_of_nonneg (h0 x)]; exact hb x hx.2))

theorem conv_eq (hg : Step g) (hl : ∀ x < 0, H x = 0) {x X : ℝ} (hx : x ≤ X) :
    ∫ t, g t * H (x-t) = ∫ s, part H X s * g (x-s) := by
  rw [← integral_sub_left_eq_self (fun t => g t * H (x-t)) volume x]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change g (x-s) * H (x-(x-s)) = part H X s * g (x-s)
  rw [sub_sub_cancel, part]
  by_cases h : s ∈ Icc 0 X
  · rw [indicator_of_mem h, mul_comm]
  · rw [indicator_of_notMem h, zero_mul]
    rcases lt_or_ge s 0 with h1 | h1
    · rw [hl s h1, mul_zero]
    · rw [hg.left _ (by linarith [not_le.mp fun h2 => h ⟨h1, h2⟩]), zero_mul]

theorem conv_int (hg : Step g) (hm : Measurable H) (h0 : ∀ x, 0 ≤ H x) {X B : ℝ}
    (hb : ∀ x ≤ X, H x ≤ B) :
    Integrable (fun p : ℝ × ℝ => part H X p.2 * g (p.1-p.2)) (volume.prod volume) :=
  (part_int hm h0 hb).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg.int

/-- The conserved integral. -/
theorem conserved (hg : Step g) (hm : Measurable H) (h0 : ∀ x, 0 ≤ H x) (hl : ∀ x < 0, H x = 0)
    {X B : ℝ} (hX : 0 ≤ X) (hb : ∀ x ≤ X, H x ≤ B) :
    IntegrableOn (fun x => H x - ∫ t, g t * H (x-t)) (Ioc 0 X) ∧
    ∫ x in Ioc 0 X, (H x - ∫ t, g t * H (x-t)) = ∫ t in Ioi 0, tail g t * H (X-t) := by
  have hP := part_int hm h0 hb
  have hc := conv_int hg hm h0 hb
  have hr : Integrable (fun p : ℝ × ℝ => part H X p.2 * g (p.1-p.2))
      ((volume.restrict (Ioc 0 X)).prod volume) := by
    have := hc.integrableOn (s := Ioc 0 X ×ˢ univ)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at this
  have i1 : IntegrableOn H (Ioc 0 X) := by
    have := (integrable_indicator_iff measurableSet_Icc).mp hP
    exact this.mono_set Ioc_subset_Icc_self
  have e1 : EqOn (fun x => ∫ t, g t * H (x-t)) (fun x => ∫ s, part H X s * g (x-s)) (Ioc 0 X) :=
    fun x hx => conv_eq hg hl hx.2
  have i2 : IntegrableOn (fun x => ∫ t, g t * H (x-t)) (Ioc 0 X) :=
    IntegrableOn.congr_fun hr.integral_prod_left e1.symm measurableSet_Ioc
  refine ⟨i1.sub i2, ?_⟩
  have i3 : Integrable fun s => part H X s * tail g (X-s) :=
    hP.mul_bdd (c := 1) (hg.tail_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun s => by
        rw [Real.norm_of_nonneg (hg.tail_nonneg _), ← hg.one]
        exact setIntegral_le_integral hg.int (ae_of_all _ hg.nonneg))
  have e2 : ∫ x in Ioc 0 X, ∫ t, g t * H (x-t) =
      (∫ s, part H X s) - ∫ s, part H X s * tail g (X-s) := by
    rw [setIntegral_congr_fun measurableSet_Ioc e1, integral_integral_swap hr, ← integral_sub hP i3]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change ∫ x in Ioc 0 X, part H X s * g (x-s) = _
    rw [integral_const_mul]
    by_cases h : s ∈ Icc 0 X
    · rw [front hg h.1 hX]; ring
    · have : part H X s = 0 := indicator_of_notMem h _
      simp [this]
  have e3 : ∫ x in Ioc 0 X, H x = ∫ s, part H X s := by
    rw [part, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  rw [integral_sub i1 i2, e2, e3, sub_sub_cancel,
    ← integral_sub_left_eq_self (fun s => part H X s * tail g (X-s)) volume X,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0:ℝ))] with t ht
  rw [sub_sub_cancel]
  rcases lt_trichotomy t 0 with h | h | h
  · rw [indicator_of_notMem (by simpa using h.le), part, indicator_of_notMem (fun h' => by linarith [h'.2]), zero_mul]
  · exact absurd h ht
  · rw [indicator_of_mem (mem_Ioi.mpr h), part]
    by_cases h2 : t ≤ X
    · rw [indicator_of_mem (show X-t ∈ Icc 0 X from ⟨by linarith, by linarith⟩), mul_comm]
    · rw [indicator_of_notMem (fun h' => h2 (by linarith [h'.1])), hl _ (by linarith)]; ring

/-- **The renewal theorem used here.** -/
theorem solve (hg : Step g) {A D θ : ℝ} (hA : ∀ t > 0, g t ≤ A * tail g t) (hm : Measurable H)
    (h0 : ∀ x, 0 ≤ H x) (hl : ∀ x < 0, H x = 0) (hb : ∀ X, ∃ B, ∀ x ≤ X, H x ≤ B) (hθ : 0 < θ)
    (hz : ∀ x ≥ 0, |H x - ∫ t, g t * H (x-t)| ≤ D * Real.exp (-θ*x)) :
    ∃ C, 0 ≤ C ∧ Tendsto H atTop (𝓝 C) := by
  have hD : 0 ≤ D := by
    have := (abs_nonneg _).trans (hz 0 le_rfl)
    simpa using this
  have hA0 : 0 ≤ A := by
    by_contra! h
    have h1 := hA 1 one_pos
    have h2 := hg.pos 1 one_pos
    have h3 := hg.tail_pos (t := 1) zero_le_one
    nlinarith
  set z := fun x => H x - ∫ t, g t * H (x-t) with hzdef
  have ei : IntegrableOn (fun x => D * Real.exp (-θ*x)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hθ).const_mul D
  have zi : IntegrableOn z (Ioi 0) := by
    refine Integrable.mono' ei ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun x hx => hz x (le_of_lt hx)))
    refine (hm.stronglyMeasurable.sub ?_).aestronglyMeasurable
    exact ((hg.meas.comp measurable_snd).mul (hm.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right
  have key (X : ℝ) (hX : 0 ≤ X) : ∫ x in Ioc 0 X, z x = ∫ t in Ioi 0, tail g t * H (X-t) := by
    obtain ⟨B, hB⟩ := hb X
    exact (conserved hg hm h0 hl hX hB).2
  set K := ∫ x in Ioi 0, D * Real.exp (-θ*x)
  have kle (X : ℝ) (hX : 0 ≤ X) : ∫ t in Ioi 0, tail g t * H (X-t) ≤ K := by
    rw [← key X hX]
    calc _ ≤ ∫ x in Ioc 0 X, D * Real.exp (-θ*x) :=
          setIntegral_mono_on (zi.mono_set Ioc_subset_Ioi_self) (ei.mono_set Ioc_subset_Ioi_self)
            measurableSet_Ioc fun x hx => (le_abs_self _).trans (hz x hx.1.le)
      _ ≤ K := setIntegral_mono_set ei (ae_of_all _ fun x => by positivity)
          (ae_of_all _ fun x hx => hx.1)
  have bd (x : ℝ) : |H x| ≤ D + A*K := by
    rw [abs_of_nonneg (h0 x)]
    have hK : 0 ≤ K := integral_nonneg fun x => by positivity
    rcases lt_or_ge x 0 with hx | hx
    · rw [hl x hx]; positivity
    have h1 := (le_abs_self _).trans (hz x hx)
    have h2 : D * Real.exp (-θ*x) ≤ D :=
      mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (by nlinarith))
    obtain ⟨B, hB⟩ := hb x
    have loc : ∀ t > 0, |H (x-t)| ≤ B := fun t ht => by
      rw [abs_of_nonneg (h0 _)]; exact hB _ (by linarith)
    have m1 : AEStronglyMeasurable (fun t => H (x-t)) (volume.restrict (Ioi 0)) :=
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    have ab : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖H (x-t)‖ ≤ B :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => loc t ht)
    have h3 : ∫ t, g t * H (x-t) ≤ A*K := by
      calc _ = ∫ t in Ioi 0, g t * H (x-t) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
              rw [hg.left t (not_lt.mp ht), zero_mul]).symm
        _ ≤ ∫ t in Ioi 0, A * (tail g t * H (x-t)) :=
            setIntegral_mono_on (hg.int.integrableOn.mul_bdd (c := B) m1 ab)
              ((hg.mean.mul_bdd (c := B) m1 ab).const_mul A) measurableSet_Ioi fun t ht => by
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hA t ht) (h0 _)
        _ ≤ A*K := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (kle x hx) hA0
    linarith
  have lim : Tendsto (fun X => ∫ t in Ioi 0, tail g t * H (X-t)) atTop (𝓝 (∫ x in Ioi 0, z x)) := by
    refine (intervalIntegral_tendsto_integral_Ioi 0 zi tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with X hX
    rw [id, intervalIntegral.integral_of_le hX, key X hX]
  have z0 : Tendsto z atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => D * Real.exp (-θ*x)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with x hx using hz x hx
    · have : Tendsto (fun x => -θ*x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hθ)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul D
  have fin := hg.converge hm bd z0 lim
  exact ⟨_, ge_of_tendsto' fin h0, fin⟩

end Step
end OracleCount.RandomCuts
