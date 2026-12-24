module

public import TautString.Parts

/-! # The string is the total variation penalized least squares fit: the lower bound -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {v : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {a b x y c ε : ℝ}

/-- The integral of g against the step function. -/
theorem integral_mul_stepFn (h : FreePartition B) (v : ℝ × ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ x in (0:ℝ)..1, g x * stepFn B v x = ∑ e ∈ B, v e * ∫ x in e.1..e.2, g x := by
  have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg
  have h1 (x : ℝ) : g x * stepFn B v x = ∑ e ∈ B, (Ico e.1 e.2).indicator (fun x => v e * g x) x := by
    rw [stepFn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hx : x ∈ Ico e.1 e.2 <;> simp [hx, mul_comm]
  simp_rw [h1]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_finsetSum _ fun e _ =>
    (hg'.const_mul (v e)).indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h2, h3, h4⟩ := h.proper e he
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    integral_const_mul, intervalIntegral.integral_of_le h3.le]
  congr 1
  refine setIntegral_congr_set ((Ico_ae_eq_Ioc.inter (EventuallyEqSet.refl _ _)).trans ?_)
  rw [inter_eq_left.mpr (Ioc_subset_Ioc h2 h4)]

theorem integral_stepFn_sq (h : FreePartition B) (v : ℝ × ℝ → ℝ) :
    ∫ x in (0:ℝ)..1, stepFn B v x * stepFn B v x = ∑ e ∈ B, v e * (path B v e.2 - path B v e.1) := by
  rw [integral_mul_stepFn h v (stepFn_integrable B v).intervalIntegrable]
  simp_rw [path_sub]

theorem path_eq_sum (h : FreePartition B) (v : ℝ × ℝ → ℝ) (hx : 0 ≤ x) :
    path B v x = ∑ e ∈ B, v e * ramp e.1 e.2 x := by
  unfold path stepFn
  rw [intervalIntegral.integral_of_le hx, integral_finsetSum _ fun e _ =>
    (integrableOn_const (by simp)).indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h2, h3, h4⟩ := h.proper e he
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    setIntegral_congr_set (Ico_ae_eq_Ioc.inter (EventuallyEqSet.refl _ _)), Ioc_inter_Ioc,
    setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_comm]
  congr 1
  unfold ramp; grind

/-- The larger of the two one-sided limits. -/
def peak (g : ℝ → ℝ) (x : ℝ) : ℝ := max (g.leftLim x) (g.rightLim x)

theorem stieltjes_integrable (hg : BoundedVariationOn g univ) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) : (hg.vectorMeasure.restrict (Ioo 0 1)).Integrable φ := by
  have : IsFiniteMeasure (hg.vectorMeasure.restrict (Ioo (0:ℝ) 1)).variation := by
    rw [VectorMeasure.variation_restrict measurableSet_Ioo]; infer_instance
  exact MeasureTheory.Integrable.of_bound hφ.aestronglyMeasurable C (.of_forall hC)

theorem bv_intervalIntegrable (hg : BoundedVariationOn g univ) :
    IntervalIntegrable g volume a b := by
  obtain ⟨p, q, hp, hq, h⟩ := hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  rw [h]
  exact (hp.mono (subset_univ _)).intervalIntegrable.sub (hq.mono (subset_univ _)).intervalIntegrable

/-- **Integration by parts.** For S between the walls, ∫ g s - ∫ g dF_n ≥ -ε TV(g). -/
theorem penalty_lower (hg : BoundedVariationOn g univ) (h : FreePartition B)
    (hlast : path B v 1 = 1) (hlow : ∀ x ∈ Ioo (0:ℝ) 1, upCdf X x - ε ≤ path B v x)
    (hhigh : ∀ x ∈ Ioo (0:ℝ) 1, path B v x ≤ loCdf X x + ε) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hn : 0 < n) (hε : 0 ≤ ε) :
    -(ε * (eVariationOn g (Ioo 0 1)).toReal) ≤
      (∫ x in (0:ℝ)..1, g x * stepFn B v x) - (∑ i, peak g (X i)) / n := by
  classical
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let μ := hg.vectorMeasure.restrict (Ioo (0:ℝ) 1)
  let A : Fin n → Set ℝ := fun i => if g.leftLim (X i) ≤ g.rightLim (X i) then Ioo (X i) 1 else Ico (X i) 1
  let φ : Fin n → ℝ → ℝ := fun i => (A i).indicator fun _ => 1
  have hAm (i) : MeasurableSet (A i) := by simp only [A]; split_ifs <;> measurability
  have hφ (i) : μ.Integrable (φ i) := stieltjes_integrable hg (measurable_const.indicator (hAm i))
    (C := 1) fun x => by simp only [φ, indicator]; split_ifs <;> simp
  have hr (e : ℝ × ℝ) (he : e ∈ B) : μ.Integrable (ramp e.1 e.2) :=
    stieltjes_integrable hg (ramp_cont _ _).measurable (C := e.2-e.1) fun x => by
      have := ramp_mem (h.proper e he).2.1.le x
      exact abs_le.mpr ⟨by linarith [this.1, this.2], this.2⟩
  have h1 : ∫ x in (0:ℝ)..1, g x * stepFn B v x =
      g.leftLim 1 - ∫ᵛ x, ∑ e ∈ B, v e * ramp e.1 e.2 x ∂•μ := by
    have hgi : IntervalIntegrable g volume 0 1 :=
      bv_intervalIntegrable hg
    rw [integral_mul_stepFn h v hgi, VectorMeasure.integral_finsetSum _ fun e he => (hr e he).const_mul (v e)]
    have h2 : ∑ e ∈ B, v e * (e.2 - e.1) = 1 := by
      rw [← hlast, path_eq_sum h v zero_le_one]
      refine Finset.sum_congr rfl fun e he => ?_
      have := (h.proper e he); congr 1; unfold ramp; grind
    calc _ = ∑ e ∈ B, (v e * (e.2 - e.1) * g.leftLim 1 - ∫ᵛ x, v e * ramp e.1 e.2 x ∂•μ) := by
          refine Finset.sum_congr rfl fun e he => ?_
          obtain ⟨h2, h3, h4⟩ := h.proper e he
          rw [integral_bin hg h2 h3.le h4]
          have := VectorMeasure.integral_fun_smul μ (ContinuousLinearMap.lsmul ℝ ℝ) (v e) (ramp e.1 e.2)
          simp only [smul_eq_mul] at this
          rw [this]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h2, one_mul]
  have h3 : (∑ i, peak g (X i)) / n = g.leftLim 1 - ∫ᵛ x, (n:ℝ)⁻¹ * ∑ i, φ i x ∂•μ := by
    have h4 := VectorMeasure.integral_fun_smul μ (ContinuousLinearMap.lsmul ℝ ℝ) (n:ℝ)⁻¹
      (fun x => ∑ i, φ i x)
    simp only [smul_eq_mul] at h4
    rw [h4, VectorMeasure.integral_finsetSum _ fun i _ => hφ i]
    have h5 (i) : peak g (X i) = g.leftLim 1 - ∫ᵛ x, φ i x ∂•μ := by
      by_cases h6 : g.leftLim (X i) ≤ g.rightLim (X i)
      · simp only [φ, A, h6, ite_true, peak, max_eq_right]
        exact rightLim_parts hg (hX i)
      · simp only [φ, A, h6, ite_false, peak, max_eq_left (not_le.mp h6).le]
        exact leftLim_parts hg (hX i)
    simp_rw [h5]
    rw [Finset.sum_sub_distrib]; simp; field_simp
  have h6 : ∀ x ∈ Ioo (0:ℝ) 1, |(n:ℝ)⁻¹ * ∑ i, φ i x - ∑ e ∈ B, v e * ramp e.1 e.2 x| ≤ ε := by
    intro x hx
    rw [← path_eq_sum h v hx.1.le]
    have h7 : loCdf X x ≤ (n:ℝ)⁻¹ * ∑ i, φ i x := by
      rw [loCdf, div_eq_inv_mul]; gcongr with i
      simp only [φ, A, indicator]; have := hx.2
      split_ifs <;> simp_all; grind
    have h8 : (n:ℝ)⁻¹ * ∑ i, φ i x ≤ upCdf X x := by
      rw [upCdf, div_eq_inv_mul]; gcongr with i
      simp only [φ, A, indicator]; have := hx.2
      split_ifs <;> simp_all; grind
    rw [abs_le]; constructor <;> linarith [hlow x hx, hhigh x hx]
  have h9 := norm_stieltjes_le hg h6 hε
  have h10 : μ.Integrable fun x => (n:ℝ)⁻¹ * ∑ i, φ i x :=
    (integrable_finsetSum _ fun i _ => hφ i).const_mul _
  have h11 : μ.Integrable fun x => ∑ e ∈ B, v e * ramp e.1 e.2 x :=
    integrable_finsetSum _ fun e he => (hr e he).const_mul (v e)
  rw [VectorMeasure.integral_fun_sub h10 h11] at h9
  rw [h1, h3]
  linarith [(abs_le.mp h9).1]

end OracleCount.TautString
