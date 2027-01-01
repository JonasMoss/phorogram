module

public import CountClt.PointsLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # A small change of the law in a short window

Let Q have the density ρ with respect to P, and let a = ∫ (ρ-1)² dP. Two samples of size k from P
and Q differ by at most √((1+a)^k - 1) in total variation (`iid_close`). In the Poisson model with
mean size r they differ by at most √(exp(r a) - 1) (`poisson_close`). A law can be changed by a
factor close to one in a window, and by a constant factor outside of it (`exists_change`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open OracleCount.CLT

variable {P : Measure ℝ} [IsProbabilityMeasure P] {ρ : ℝ → ℝ} {M : ℝ}

/-- The law of k observations has a product as density. -/
theorem iid_density (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hM : ∀ x, ρ x ≤ M)
    [IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (ρ x))] (k : ℕ) :
    iidLaw (P.withDensity fun x => ENNReal.ofReal (ρ x)) k =
      (iidLaw P k).withDensity fun x => ENNReal.ofReal (∏ i, ρ (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hi (i : Fin k) : Integrable ((s i).indicator ρ) P :=
    (Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hM x)).indicator (hs i)
  have hbox : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  have e1 : (univ.pi s).indicator (fun x : Fin k → ℝ => ∏ i, ρ (x i)) =
      fun x => ∏ i, (s i).indicator ρ (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i trivial) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  have hp : Integrable (fun x : Fin k → ℝ => ∏ i, (s i).indicator ρ (x i)) (iidLaw P k) :=
    Integrable.fintype_prod fun i => hi i
  have h1 (x : Fin k → ℝ) : 0 ≤ ∏ i, (s i).indicator ρ (x i) :=
    Finset.prod_nonneg fun i _ => indicator_nonneg (fun x _ => h0 x) _
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have e2 : (univ.pi s).indicator (fun x : Fin k → ℝ => ENNReal.ofReal (∏ i, ρ (x i))) =
      fun x => ENNReal.ofReal (∏ i, (s i).indicator ρ (x i)) := by
    funext x
    rw [← congrFun e1 x]
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [e2, ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ h1), iidLaw,
    integral_fintype_prod_eq_prod (fun i => (s i).indicator ρ),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x =>
      indicator_nonneg (fun x _ => h0 x) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hi i)
      (ae_of_all _ fun x => indicator_nonneg (fun x _ => h0 x) _)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s i
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]

theorem integral_sub_one {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (h1 : Integrable g μ) (h2 : Integrable (fun x => g x^2) μ)
    (h : ∫ x, g x ∂μ = 1) : ∫ x, (g x - 1)^2 ∂μ = (∫ x, g x^2 ∂μ) - 1 := by
  have e : (fun x => (g x - 1)^2) = fun x => (g x^2 - 2*g x) + 1 := by funext x; ring
  have h3 : Integrable (fun x => g x^2 - 2*g x) μ := h2.sub (h1.const_mul 2)
  rw [e, integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul 2),
    integral_const_mul, h]
  simp; ring

/-- **Samples of size k.** -/
theorem iid_close (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hM : ∀ x, ρ x ≤ M)
    [IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (ρ x))]
    {k : ℕ} {E : Set (Fin k → ℝ)} (hE : MeasurableSet E) :
    |(iidLaw (P.withDensity fun x => ENNReal.ofReal (ρ x)) k).real E - (iidLaw P k).real E| ≤
      √((1 + ∫ x, (ρ x - 1)^2 ∂P)^k - 1) := by
  have hi : Integrable ρ P := Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hM x)
  have hi2 : Integrable (fun x => ρ x^2) P :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (M^2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (h0 x) (hM x) 2)
  have h1 : ∫ x, ρ x ∂P = 1 := by
    have h2 : (P.withDensity fun x => ENNReal.ofReal (ρ x)) univ = 1 := measure_univ
    rw [withDensity_apply _ .univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at h2
    have := congrArg ENNReal.toReal h2
    rwa [ENNReal.toReal_ofReal (integral_nonneg h0), ENNReal.toReal_one] at this
  have h2 : ∫ x, ρ x^2 ∂P = 1 + ∫ x, (ρ x - 1)^2 ∂P := by
    rw [integral_sub_one hi hi2 h1]; ring
  set Z : (Fin k → ℝ) → ℝ := fun x => ∏ i, ρ (x i)
  have hZ0 x : 0 ≤ Z x := Finset.prod_nonneg fun i _ => h0 _
  have iZ : Integrable Z (iidLaw P k) := Integrable.fintype_prod fun _ => hi
  have iZ2 : Integrable (fun x => Z x^2) (iidLaw P k) := by
    simp only [Z, ← Finset.prod_pow]
    exact Integrable.fintype_prod fun _ => hi2
  have mZ : ∫ x, Z x ∂iidLaw P k = 1 := by
    simp only [Z, iidLaw]
    rw [integral_fintype_prod_eq_prod (fun _ => ρ)]; simp [h1]
  have mZ2 : ∫ x, Z x^2 ∂iidLaw P k = (1 + ∫ x, (ρ x - 1)^2 ∂P)^k := by
    simp only [Z, ← Finset.prod_pow, iidLaw]
    rw [integral_fintype_prod_eq_prod (fun _ x => ρ x^2)]; simp [h2]
  have hZm : Measurable Z := by fun_prop
  have hd : MemLp (fun x => Z x - 1) 2 (iidLaw P k) :=
    ((memLp_two_iff_integrable_sq hZm.aestronglyMeasurable).mpr iZ2).sub (memLp_const 1)
  have e1 : (iidLaw (P.withDensity fun x => ENNReal.ofReal (ρ x)) k).real E - (iidLaw P k).real E =
      ∫ x in E, (Z x - 1) ∂iidLaw P k := by
    rw [iid_density hm h0 hM, measureReal_def, withDensity_apply _ hE,
      ← ofReal_integral_eq_lintegral_ofReal iZ.integrableOn (ae_of_all _ hZ0),
      ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ => hZ0 x),
      integral_sub iZ.integrableOn (integrable_const _)]
    simp
  have e2 : ∫ x, (Z x - 1)^2 ∂iidLaw P k = (1 + ∫ x, (ρ x - 1)^2 ∂P)^k - 1 := by
    rw [integral_sub_one iZ iZ2 mZ, mZ2]
  rw [e1, ← e2]
  have h3 : |∫ x in E, (Z x - 1) ∂iidLaw P k| ≤ ∫ x, |Z x - 1| ∂iidLaw P k :=
    (abs_integral_le_integral_abs).trans (setIntegral_le_integral
      (iZ.sub (integrable_const _)).abs (ae_of_all _ fun _ => abs_nonneg _))
  refine h3.trans (Real.le_sqrt_of_sq_le ?_)
  have h4 := variance_nonneg (fun x => |Z x - 1|) (iidLaw P k)
  have hd' : MemLp (fun x => |Z x - 1|) 2 (iidLaw P k) := hd.abs
  rw [variance_eq_sub hd'] at h4
  have h5 : ∫ x, (|Z x - 1|)^2 ∂iidLaw P k = ∫ x, (Z x - 1)^2 ∂iidLaw P k := by simp only [sq_abs]
  have h6 : (∫ x, ((fun x => |Z x - 1|)^2) x ∂iidLaw P k) = ∫ x, (|Z x - 1|)^2 ∂iidLaw P k := rfl
  rw [h6, h5] at h4
  linarith

/-- Probabilities in the Poisson model. -/
theorem hasSum_poisson (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) {E : Set Batch}
    (hE : MeasurableSet E) : HasSum (fun k => (poissonMeasure r).real {k} *
      (iidLaw μ k).real (draw k ⁻¹' E)) ((poissonSample μ r).real E) := by
  have h : poissonSample μ r E = ∑' k, poissonMeasure r {k} * (iidLaw μ k) (draw k ⁻¹' E) := by
    rw [poissonSample, Measure.sum_apply _ hE]
    refine tsum_congr fun k => ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_draw k) hE]
  have h1 := ENNReal.summable_toReal (h ▸ measure_ne_top (poissonSample μ r) E)
  have h2 := h1.hasSum
  rw [← ENNReal.tsum_toReal_eq fun k => by finiteness, ← h] at h2
  simp only [ENNReal.toReal_mul] at h2
  exact h2

theorem hasSum_poisson_pow (r : ℝ≥0) (a : ℝ) :
    HasSum (fun k => (poissonMeasure r).real {k} * (1+a)^k) (Real.exp (r*a)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*(1+a))).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -(r:ℝ) + r*(1+a) = r*a by ring] at h
  refine h.congr_fun fun k => ?_
  rw [poissonMeasure_real_singleton, mul_pow]; ring

/-- **Samples in the Poisson model.** -/
theorem poisson_close (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hM : ∀ x, ρ x ≤ M)
    [IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (ρ x))] {r : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (ha : Real.exp (r*∫ x, (ρ x - 1)^2 ∂P) ≤ 1 + ε^2)
    {E : Set Batch} (hE : MeasurableSet E) :
    |(poissonSample (P.withDensity fun x => ENNReal.ofReal (ρ x)) r).real E -
      (poissonSample P r).real E| ≤ ε := by
  set a := ∫ x, (ρ x - 1)^2 ∂P
  have ha0 : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have s1 := (hasSum_poisson (P.withDensity fun x => ENNReal.ofReal (ρ x)) r hE).sub
    (hasSum_poisson P r hE)
  have s2 := hasSum_poisson_pow r a
  have s3 : HasSum (fun k => (poissonMeasure r).real {k}) 1 := by
    simpa using hasSum_poisson_pow r 0
  have s4 := (((s2.sub s3).div_const ε).add (s3.mul_right ε)).div_const 2
  have hb (k : ℕ) : |(poissonMeasure r).real {k} *
      (iidLaw (P.withDensity fun x => ENNReal.ofReal (ρ x)) k).real (draw k ⁻¹' E) -
      (poissonMeasure r).real {k} * (iidLaw P k).real (draw k ⁻¹' E)| ≤
      (((poissonMeasure r).real {k} * (1+a)^k - (poissonMeasure r).real {k})/ε +
        (poissonMeasure r).real {k}*ε)/2 := by
    have h1 := iid_close (P := P) hm h0 hM (k := k) (measurable_draw k hE)
    have h2 : √((1+a)^k - 1) ≤ (((1+a)^k - 1)/ε + ε)/2 := by
      have h3 : 0 ≤ (1+a)^k - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
      have h4 := Real.sq_sqrt h3
      have h5 : ((1+a)^k - 1)/ε = √((1+a)^k - 1)^2/ε := by rw [h4]
      rw [h5, le_div_iff₀ two_pos, ← sub_nonneg]
      have : √((1+a)^k - 1)^2/ε + ε - √((1+a)^k - 1)*2 = (√((1+a)^k - 1) - ε)^2/ε := by
        field_simp; ring
      rw [this]; positivity
    have hp : 0 ≤ (poissonMeasure r).real {k} := measureReal_nonneg
    rw [← mul_sub, abs_mul, abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) hp).trans (le_of_eq ?_)
    ring
  have h1 := abs_le.mpr ⟨by
    have := hasSum_le (fun k => neg_le.mp (abs_le.mp (hb k)).1) s1.neg s4
    linarith, hasSum_le (fun k => (abs_le.mp (hb k)).2) s1 s4⟩
  refine h1.trans ?_
  have h2 : (Real.exp (r*a) - 1)/ε ≤ ε := by rw [div_le_iff₀ hε]; nlinarith
  linarith

/-- **The change.** In W the density is multiplied by σ, which is within θ of one. -/
theorem exists_change {W : Set ℝ} (hW : MeasurableSet W) (hP : P.real W ≤ 1/2) {σ : ℝ → ℝ}
    (hσ : Measurable σ) {θ : ℝ} (hθ1 : θ ≤ 1) (h : ∀ x ∈ W, |σ x - 1| ≤ θ) {r : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (ha : Real.exp (r*(5*θ^2*P.real W)) ≤ 1 + ε^2) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
      (∀ S, MeasurableSet S → S ⊆ W → Q.real S = ∫ x in S, σ x ∂P) ∧
      ∀ E, MeasurableSet E → |(poissonSample Q r).real E - (poissonSample P r).real E| ≤ ε := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨P, inferInstance, fun S _ hS => ?_, fun E _ => by simpa using hε.le⟩
    rw [subset_empty_iff.mp hS]; simp
  have hθ : 0 ≤ θ := (abs_nonneg _).trans (h x₀ hx₀)
  set F := P.real W
  have hF0 : 0 ≤ F := measureReal_nonneg
  have hc : P.real Wᶜ = 1 - F := probReal_compl_eq_one_sub hW
  set F₀ := ∫ x in W, σ x ∂P
  have hb x (hx : x ∈ W) : 0 ≤ σ x ∧ σ x ≤ 2 := by
    have := abs_le.mp (h x hx); constructor <;> linarith
  have iσ : IntegrableOn σ W P := by
    refine Integrable.of_bound hσ.aestronglyMeasurable 2 ((ae_restrict_iff' hW).mpr
      (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x hx).1]; exact (hb x hx).2
  have hd : |F₀ - F| ≤ θ*F := by
    have e : F₀ - F = ∫ x in W, (σ x - 1) ∂P := by
      rw [integral_sub iσ (integrable_const _)]; simp [F₀, F]
    rw [e]
    have := norm_setIntegral_le_of_norm_le_const (μ := P) (s := W) (f := fun x => σ x - 1) (C := θ)
      (measure_lt_top _ _) fun x hx => h x hx
    simpa using this
  have hF1 : F₀ ≤ 1 := by
    have := (abs_le.mp hd).2
    have : θ*F ≤ 1*F := by gcongr
    linarith
  set κ := (1-F₀)/(1-F) with hκ
  have h1F : 1/2 ≤ 1-F := by linarith
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  have hκ1 : |κ - 1| ≤ 2*(θ*F) := by
    have e : κ - 1 = (F - F₀)/(1-F) := by rw [hκ]; field_simp; ring
    rw [e, abs_div, abs_of_pos (show 0 < 1-F by linarith), div_le_iff₀ (by linarith), abs_sub_comm]
    nlinarith [mul_nonneg hθ hF0]
  let ρ (x : ℝ) : ℝ := if x ∈ W then σ x else κ
  have hρ : Measurable ρ := Measurable.ite hW hσ measurable_const
  have ρ0 x : 0 ≤ ρ x := by unfold ρ; split_ifs with hx; exacts [(hb x hx).1, hκ0]
  have ρM x : ρ x ≤ 2 + κ := by
    unfold ρ; split_ifs with hx; exacts [by linarith [(hb x hx).2], by linarith]
  have iρ : Integrable ρ P := Integrable.of_bound hρ.aestronglyMeasurable (2+κ)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (ρ0 x)]; exact ρM x)
  have hsub {S : Set ℝ} (hS : MeasurableSet S) (hSW : S ⊆ W) :
      ∫ x in S, ρ x ∂P = ∫ x in S, σ x ∂P :=
    setIntegral_congr_fun hS fun x hx => ite_eq_left (hSW hx)
  have hout : ∫ x in Wᶜ, ρ x ∂P = 1 - F₀ := by
    rw [setIntegral_congr_fun hW.compl (g := fun _ => κ) fun x hx => ite_eq_right hx]
    rw [setIntegral_const, hc, smul_eq_mul, hκ]; field_simp
  have htot : ∫ x, ρ x ∂P = 1 := by
    rw [← integral_add_compl hW iρ, hsub hW subset_rfl, hout]; ring
  have hQ {S : Set ℝ} (hS : MeasurableSet S) :
      (P.withDensity fun x => ENNReal.ofReal (ρ x)) S = ENNReal.ofReal (∫ x in S, ρ x ∂P) := by
    rw [withDensity_apply _ hS, ofReal_integral_eq_lintegral_ofReal iρ.integrableOn (ae_of_all _ ρ0)]
  have hprob : IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (ρ x)) := ⟨by
    rw [hQ .univ, setIntegral_univ, htot, ENNReal.ofReal_one]⟩
  refine ⟨_, hprob, fun S hS hSW => ?_, fun E hE => ?_⟩
  · rw [measureReal_def, hQ hS, ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ => ρ0 x),
      hsub hS hSW]
  · refine poisson_close hρ ρ0 ρM hε (le_trans (Real.exp_le_exp.mpr ?_) ha) hE
    refine mul_le_mul_of_nonneg_left ?_ r.coe_nonneg
    have i2 : Integrable (fun x => (ρ x - 1)^2) P :=
      Integrable.of_bound (((hρ.sub_const 1).pow_const 2).aestronglyMeasurable) ((3+κ)^2)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [ρ0 x]) (by linarith [ρM x]))
    rw [← integral_add_compl hW i2]
    have j1 : ∫ x in W, (ρ x - 1)^2 ∂P ≤ θ^2*F := by
      refine (setIntegral_mono_on i2.integrableOn (integrable_const (θ^2)) hW fun x hx => ?_).trans
        (by simp [F, mul_comm])
      have e : ρ x = σ x := ite_eq_left hx
      rw [e, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
    have j2 : ∫ x in Wᶜ, (ρ x - 1)^2 ∂P ≤ (2*(θ*F))^2 := by
      refine (setIntegral_mono_on i2.integrableOn (integrable_const ((2*(θ*F))^2)) hW.compl
        fun x hx => ?_).trans ?_
      · have e : ρ x = κ := ite_eq_right hx
        rw [e, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hκ1 2
      · rw [setIntegral_const, hc, smul_eq_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    have j3 : (2*(θ*F))^2 ≤ 4*(θ^2*F) := by
      have : F^2 ≤ F := by nlinarith
      calc _ = 4*(θ^2*F^2) := by ring
        _ ≤ _ := by gcongr
    linarith

end OracleCount.VarRough
