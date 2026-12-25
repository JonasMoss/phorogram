module

public import TameBins.Goals
public import TameBins.Measurable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic

/-!
# Convergence of random vectors with second moments

If the characteristic functions and the second moments of the coordinates converge, then the means of
all continuous functions of at most quadratic growth converge (`converges_vec`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece

variable {K : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Y : ∀ n, Ω n → Fin K → ℝ} {ν : Measure (Fin K → ℝ)}
  [IsProbabilityMeasure ν]

/-- Weak convergence from characteristic functions, on `ℝ^K` with its usual topology. -/
theorem vec_bounded (hm : ∀ n, AEMeasurable (Y n) (P n))
    (hc : ∀ t : Fin K → ℝ, Tendsto (fun n => ∫ x, Complex.exp ((∑ k, Y n x k * t k : ℝ) * Complex.I)
      ∂P n) atTop (𝓝 (∫ z, Complex.exp ((∑ k, z k * t k : ℝ) * Complex.I) ∂ν)))
    {φ : (Fin K → ℝ) → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C) :
    Tendsto (fun n => ∫ x, φ (Y n x) ∂P n) atTop (𝓝 (∫ z, φ z ∂ν)) := by
  let T : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) := WithLp.toLp 2
  have hT : Continuous T := PiLp.continuous_toLp 2 _
  have hTm (n) : AEMeasurable (fun x => T (Y n x)) (P n) := hT.measurable.comp_aemeasurable (hm n)
  have hp (n) : IsProbabilityMeasure ((P n).map fun x => T (Y n x)) :=
    (Measure.isProbabilityMeasure_map_iff (hTm n)).mpr inferInstance
  have hq : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).mpr inferInstance
  let μ (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)) := ⟨_, hp n⟩
  have hin (z t : Fin K → ℝ) : inner ℝ (T z) (T t) = ∑ k, z k * t k := by
    simp [T, PiLp.inner_apply, mul_comm]
  have hcont (t : EuclideanSpace ℝ (Fin K)) :
      Continuous fun x : EuclideanSpace ℝ (Fin K) => Complex.exp (inner ℝ x t * Complex.I) := by
    fun_prop
  have h1 : Tendsto μ atTop (𝓝 (⟨_, hq⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    change Tendsto (fun n => charFun ((P n).map fun x => T (Y n x)) t) atTop
      (𝓝 (charFun (ν.map T) t))
    have h2 := hc t.ofLp
    simp only [charFun]
    rw [integral_map hT.measurable.aemeasurable (hcont t).aestronglyMeasurable]
    simp only [← hin] at h2
    refine h2.congr fun n => ?_
    exact (integral_map (hTm n) (hcont t).aestronglyMeasurable).symm
  have hφ' : Continuous fun x : EuclideanSpace ℝ (Fin K) => φ x.ofLp :=
    hφ.comp (PiLp.continuous_ofLp 2 _)
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h1)
    (BoundedContinuousFunction.ofNormedAddCommGroup _ hφ' C fun x => hC _)
  have h3 : ∫ x, φ x.ofLp ∂(ν.map T) = ∫ z, φ z ∂ν :=
    integral_map hT.measurable.aemeasurable hφ'.aestronglyMeasurable
  rw [← h3]
  refine h2.congr fun n => ?_
  exact integral_map (hTm n) hφ'.aestronglyMeasurable

omit [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure ν] in
/-- A nonnegative continuous function has at least its mean in the limit. -/
theorem vec_lower (hb : ∀ φ : (Fin K → ℝ) → ℝ, Continuous φ → (∃ C, ∀ z, |φ z| ≤ C) →
      Tendsto (fun n => ∫ x, φ (Y n x) ∂P n) atTop (𝓝 (∫ z, φ z ∂ν)))
    {φ : (Fin K → ℝ) → ℝ} (hφ : Continuous φ) (h0 : ∀ z, 0 ≤ φ z) (hi : Integrable φ ν)
    (hY : ∀ n, Integrable (fun x => φ (Y n x)) (P n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫ z, φ z ∂ν - ε < ∫ x, φ (Y n x) ∂P n := by
  have h1 : Tendsto (fun M : ℕ => ∫ z, min (φ z) M ∂ν) atTop (𝓝 (∫ z, φ z ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence φ
      (fun M => (hφ.min continuous_const).aestronglyMeasurable) hi (fun M => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · rw [Real.norm_of_nonneg (le_min (h0 z) M.cast_nonneg)]; exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (φ z)] with M hM
      exact (min_eq_left hM).symm
  obtain ⟨M, hM⟩ := (h1.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  have h2 := hb (fun z => min (φ z) M) (hφ.min continuous_const) ⟨M, fun z => by
    rw [abs_of_nonneg (le_min (h0 z) M.cast_nonneg)]; exact min_le_right _ _⟩
  filter_upwards [h2.eventually (lt_mem_nhds hM)] with n hn
  refine hn.trans_le (integral_mono_of_nonneg
    (ae_of_all _ fun x => le_min (h0 _) M.cast_nonneg) (hY n) (ae_of_all _ fun x => min_le_left _ _))

theorem norm_sq_le_sum (z : Fin K → ℝ) : ‖z‖^2 ≤ ∑ k, z k ^ 2 := by
  have h0 : 0 ≤ ∑ k, z k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h : ‖z‖ ≤ √(∑ k, z k ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k =>
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => z k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k))
  calc ‖z‖^2 ≤ √(∑ k, z k ^ 2)^2 := by gcongr
    _ = _ := Real.sq_sqrt h0

/-- **Convergence of the means of functions of at most quadratic growth.** -/
theorem vec_quad (hm : ∀ n, AEMeasurable (Y n) (P n))
    (hc : ∀ t : Fin K → ℝ, Tendsto (fun n => ∫ x, Complex.exp ((∑ k, Y n x k * t k : ℝ) * Complex.I)
      ∂P n) atTop (𝓝 (∫ z, Complex.exp ((∑ k, z k * t k : ℝ) * Complex.I) ∂ν)))
    (hY : ∀ n k, Integrable (fun x => Y n x k ^ 2) (P n)) (hν : ∀ k, Integrable (fun z => z k ^ 2) ν)
    (hs : ∀ k, Tendsto (fun n => ∫ x, Y n x k ^ 2 ∂P n) atTop (𝓝 (∫ z, z k ^ 2 ∂ν)))
    {φ : (Fin K → ℝ) → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C * (1 + ‖z‖^2)) :
    Tendsto (fun n => ∫ x, φ (Y n x) ∂P n) atTop (𝓝 (∫ z, φ z ∂ν)) := by
  have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
  let q (z : Fin K → ℝ) : ℝ := C * (1 + ∑ k, z k ^ 2)
  have hq : Continuous q := by fun_prop
  have hφq (z) : |φ z| ≤ q z := (hC z).trans (by
    have := norm_sq_le_sum z
    simp only [q]; gcongr)
  have iq (n) : Integrable (fun x => q (Y n x)) (P n) :=
    ((integrable_const 1).add (integrable_finsetSum _ fun k _ => hY n k)).const_mul C
  have iq' : Integrable q ν :=
    ((integrable_const 1).add (integrable_finsetSum _ fun k _ => hν k)).const_mul C
  have iφ (n) : Integrable (fun x => φ (Y n x)) (P n) :=
    (iq n).mono' (hφ.measurable.comp_aemeasurable (hm n)).aestronglyMeasurable
      (ae_of_all _ fun x => hφq _)
  have iφ' : Integrable φ ν := iq'.mono' hφ.aestronglyMeasurable (ae_of_all _ hφq)
  have lq : Tendsto (fun n => ∫ x, q (Y n x) ∂P n) atTop (𝓝 (∫ z, q z ∂ν)) := by
    have e (n) : ∫ x, q (Y n x) ∂P n = C * (1 + ∑ k, ∫ x, Y n x k ^ 2 ∂P n) := by
      simp only [q]
      rw [integral_const_mul, integral_add (integrable_const 1)
        (integrable_finsetSum _ fun k _ => hY n k), integral_finsetSum _ fun k _ => hY n k]
      simp
    have e' : ∫ z, q z ∂ν = C * (1 + ∑ k, ∫ z, z k ^ 2 ∂ν) := by
      simp only [q]
      rw [integral_const_mul, integral_add (integrable_const 1)
        (integrable_finsetSum _ fun k _ => hν k), integral_finsetSum _ fun k _ => hν k]
      simp
    simp only [e, e']
    exact ((tendsto_finsetSum _ fun k _ => hs k).const_add 1).const_mul C
  have hb := fun φ hφ (h : ∃ C, ∀ z, |φ z| ≤ C) => vec_bounded (φ := φ) hm hc hφ h.choose_spec
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := vec_lower hb (φ := fun z => q z + φ z) (hq.add hφ)
    (fun z => by linarith [neg_abs_le (φ z), hφq z]) (iq'.add iφ') (fun n => (iq n).add (iφ n))
    (half_pos hε)
  have h2 := vec_lower hb (φ := fun z => q z - φ z) (hq.sub hφ)
    (fun z => by linarith [le_abs_self (φ z), hφq z]) (iq'.sub iφ') (fun n => (iq n).sub (iφ n))
    (half_pos hε)
  filter_upwards [h1, h2, (Metric.tendsto_nhds.mp lq) _ (half_pos hε)] with n a1 a2 a3
  rw [integral_add iq' iφ', integral_add (iq n) (iφ n)] at a1
  rw [integral_sub iq' iφ', integral_sub (iq n) (iφ n)] at a2
  rw [Real.dist_eq, abs_lt] at a3 ⊢
  constructor <;> linarith [a3.1, a3.2]

end TameBins.FlatPiece
