module
public import HaarRisk.KmtEndpoints
public import HaarRisk.KmtBridge
public import HaarRisk.KmtCoupling
public import Mathlib.Probability.HasLaw

/-! The classical Komlós–Major–Tusnády theorem implies UniformKMT. Its statement
here uses only Mathlib's independence and Brownian motion, right-continuous counts
and rational times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

/-- Rational times of the unit interval. -/
abbrev RatUnit := {q : ℚ // (0:ℝ) ≤ q ∧ (q:ℝ) ≤ 1}

/-- Largest distance at rational times between the uniform empirical process of the
first n observations and the bridge of W. -/
def ratDev {Ω : Type*} (U : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ q : RatUnit, |√(n:ℝ) * (((n:ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    (Iic (q.val:ℝ)).indicator (fun _ => (1:ℝ)) (U k ω)) - (q.val:ℝ)) - rawBridge W q.val ω|

/-- Komlós, Major and Tusnády (1975), Theorem 3, one sample size at a time. -/
def ClassicalKMT (A K c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (U : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
    iIndepFun U P ∧ (∀ k, HasLaw (U k) (volume.restrict (Icc (0:ℝ) 1)) P) ∧
    IsBrownianReal W P ∧
    ∀ x : ℝ, 0 ≤ x →
      P.real {ω | (A * Real.log n + x)/√(n:ℝ) < ratDev U W n ω} ≤ K * Real.exp (-c*x)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → ℝ} {A K c : ℝ}

theorem uniformTime_eq : uniformTime = volume.restrict (Icc (0:ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc

omit [IsProbabilityMeasure P] in
/-- Measurable versions of finitely many coordinates have the iid sample law. -/
theorem exists_sample (hi : iIndepFun U P)
    (hU : ∀ k, HasLaw (U k) (volume.restrict (Icc (0:ℝ) 1)) P) (n : ℕ) :
    ∃ V : Ω → Fin n → ℝ, MeasurePreserving V P (iidLaw uniformTime n) ∧
      ∀ᵐ ω ∂P, ∀ i : Fin n, V ω i = U i ω := by
  let V : Ω → Fin n → ℝ := fun ω i => (hU i).aemeasurable.mk _ ω
  have hV : ∀ᵐ ω ∂P, ∀ i : Fin n, V ω i = U i ω :=
    ae_all_iff.mpr fun i => (hU i).aemeasurable.ae_eq_mk.symm
  refine ⟨V,⟨measurable_pi_iff.mpr fun i => (hU i).aemeasurable.measurable_mk,?_⟩,hV⟩
  have he : V =ᵐ[P] fun ω (i : Fin n) => U i ω := hV.mono fun ω hω => funext hω
  have hj : iIndepFun (fun i : Fin n => U i) P := hi.precomp Fin.val_injective
  have hm := iIndepFun.map_fun_eq_pi_map (f := fun i : Fin n => U i)
    (fun i => (hU i).aemeasurable) hj
  rw [Measure.map_congr he,hm,iidLaw,uniformTime_eq]
  simp only [(hU _).map_eq]

omit [MeasurableSpace Ω] in
private theorem count_eq {n : ℕ} {ω : Ω} {V : Fin n → ℝ} (h : ∀ i, V i = U i ω) (t : ℝ) :
    (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Iic t).indicator (fun _ => (1:ℝ)) (U k ω) =
      rightCDF V t := by
  rw [Finset.sum_range,rightCDF,inv_mul_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h i]; rfl

private theorem right_mem {n : ℕ} (V : Fin n → ℝ) (t : ℝ) : rightCDF V t ∈ Icc (0:ℝ) 1 := by
  have h : ∀ i, (if V i ≤ t then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1 := fun i => by
    split_ifs <;> simp
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) n.cast_nonneg,?_⟩
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  exact (Finset.sum_le_sum fun i _ => (h i).2).trans (by simp)

private theorem right_measurable {n : ℕ} (t : ℝ) :
    Measurable fun V : Fin n → ℝ => rightCDF V t :=
  (Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const).div_const _

/-- The strong approximation with rational times and right counts yields the coupling
with a measurable envelope, all times, and strict-left counts. -/
theorem ClassicalKMT.uniform (h : ClassicalKMT A K c) : UniformKMT (max A K) c := by
  intro n hn
  obtain ⟨Ω,_,P,_,U,W,hi,hU,hW,ht⟩ := h n hn
  obtain ⟨V,hV,hVe⟩ := exists_sample hi hU n
  obtain ⟨B,hB,hBe⟩ := exists_bridge hW
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  let F : Ω → RatUnit → ℝ := fun ω q => |√(n:ℝ)*(rightCDF (V ω) q.val - q.val) - B q.val ω|
  let D : Ω → ℝ := fun ω => √(n:ℝ) * ⨆ q, F ω q
  have hF : ∀ᵐ ω ∂P, ⨆ q, F ω q = ratDev U W n ω := by
    filter_upwards [hVe,hBe] with ω hv hb
    exact iSup_congr fun q => by
      simp only [F]
      rw [count_eq hv,hb.1 _ q.2]
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω =>
    mul_nonneg hr.le (Real.iSup_nonneg fun q => abs_nonneg _)
  refine ⟨Ω,inferInstance,P,inferInstance,V,B,D,hV,hB,?_,hD0,?_,fun x hx => ?_⟩
  · refine measurable_const.mul (Measurable.iSup fun q => ?_)
    exact continuous_abs.measurable.comp ((((right_measurable _).comp
      hV.measurable).sub_const _).const_mul _ |>.sub (hB.measurable _))
  · filter_upwards [hBe,hV.quasiMeasurePreserving.ae (uniformTime_mem n)] with ω hb hu t ht'
    have hbd : BddAbove (range (F ω)) := by
      obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hb.2.1
      refine ⟨√(n:ℝ)*1+M,?_⟩
      rintro _ ⟨q,rfl⟩
      refine (abs_sub _ _).trans (add_le_add ?_ (hM _ q.2))
      rw [abs_mul,abs_of_pos hr]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      have := right_mem (V ω) q.val
      rw [abs_le]
      exact ⟨by linarith [this.1,q.2.2],by linarith [this.2,q.2.1]⟩
    have hq : ∀ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 →
        |(n:ℝ)*(rightCDF (V ω) q - q) - √(n:ℝ)*B q ω| ≤ D ω := by
      intro q hq
      have he : (n:ℝ)*(rightCDF (V ω) q - q) - √(n:ℝ)*B q ω =
          √(n:ℝ)*(√(n:ℝ)*(rightCDF (V ω) q - q) - B q ω) := by
        rw [mul_sub (√(n:ℝ)),← mul_assoc,Real.mul_self_sqrt hn'.le]
      rw [he,abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (le_ciSup hbd (⟨q,hq⟩ : RatUnit)) hr.le
    rcases ht'.1.eq_or_lt with h0 | h0
    · have hz : leftCDF (V ω) 0 = 0 := by
        unfold leftCDF
        rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hu i).1.not_gt,zero_div]
      rw [← h0,hz,hb.2.2]
      simpa using hD0 ω
    · refine left_of_rat (b := fun s => B s ω) ⟨h0,ht'.2⟩ ?_ hq
      exact (hb.2.1 t ht').mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT h0) fun s hs => ⟨hs.1.le,hs.2.le.trans ht'.2⟩)
  · have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hs : ({ω | max A K * Real.log n + x < D ω} : Set Ω) ≤ᵐ[P]
        {ω | (A * Real.log n + x)/√(n:ℝ) < ratDev U W n ω} := by
      filter_upwards [hF] with ω hω hm
      rw [← hω,div_lt_iff₀ hr,mul_comm _ (√(n:ℝ))]
      exact (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left A K) hl) x).trans_lt hm
    calc P.real {ω | max A K * Real.log n + x < D ω}
        ≤ P.real {ω | (A * Real.log n + x)/√(n:ℝ) < ratDev U W n ω} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
      _ ≤ K * Real.exp (-c*x) := ht x hx
      _ ≤ max A K * Real.exp (-c*x) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end OracleCount.HaarRisk
