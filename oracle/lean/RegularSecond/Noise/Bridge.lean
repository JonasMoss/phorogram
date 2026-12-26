module

public import RegularSecond.Select.Unit
public import RegularSecond.Maxima.Interface
public import HaarRisk.PaperKmt

/-! # The Gaussian vector in the coupling

Values of a Brownian bridge at the distribution function of the points k/M have the law of the
centred partial sums of $\sqrt{\pi_i}w_i$. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

/-- Linear functions of a normal vector. -/
theorem linear_process {κ I : Type*} [Fintype κ] (c : I → κ → ℝ) :
    IsGaussianProcess (fun s (w : κ → ℝ) => ∑ i, c s i * w i) (normalLaw κ) ∧
    (∀ s, Measurable fun w : κ → ℝ => ∑ i, c s i * w i) ∧
    (∀ s, ∫ w, ∑ i, c s i * w i ∂normalLaw κ = 0) ∧
    ∀ s t, cov[fun w => ∑ i, c s i * w i, fun w => ∑ i, c t i * w i; normalLaw κ] =
      ∑ i, c s i * c t i := by
  classical
  have hmp (i : κ) : MeasurePreserving (fun w : κ → ℝ => w i) (normalLaw κ) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : κ => gaussianReal 0 1) i
  have hind : iIndepFun (fun i (w : κ → ℝ) => w i) (normalLaw κ) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hg (i : κ) : HasGaussianLaw (fun w : κ → ℝ => w i) (normalLaw κ) :=
    ⟨(measurable_pi_apply i).aemeasurable, by rw [(hmp i).map_eq]; infer_instance⟩
  have hv : HasGaussianLaw (fun (w : κ → ℝ) i => w i) (normalLaw κ) := hind.hasGaussianLaw hg
  have h2 (i : κ) : MemLp (fun w : κ → ℝ => w i) 2 (normalLaw κ) := (hg i).memLp_two
  have h0 (i : κ) : ∫ w : κ → ℝ, w i ∂normalLaw κ = 0 := by
    have := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [← (hmp i).map_eq, integral_map (hmp i).aemeasurable (by fun_prop)] at this
    exact this
  refine ⟨⟨fun J => ?_⟩, fun s => by fun_prop, fun s => ?_, fun s t => ?_⟩
  · let L : (κ → ℝ) →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun s : J =>
      ∑ i, c s i • ContinuousLinearMap.proj i
    refine (hv.map L).congr (.of_forall fun w => ?_)
    ext s
    simp [L, Finset.restrict]
  · rw [integral_finsetSum _ fun i _ => ((h2 i).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, h0, mul_zero, Finset.sum_const_zero]
  · have hc (i j : κ) : cov[fun w : κ → ℝ => w i, fun w : κ → ℝ => w j; normalLaw κ] =
        if i = j then 1 else 0 := by
      split_ifs with h
      · subst h
        rw [covariance_self (measurable_pi_apply i).aemeasurable]
        have := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [← (hmp i).map_eq, variance_map aemeasurable_id (hmp i).aemeasurable] at this
        simpa using this
      · exact (hind.indepFun h).covariance_eq_zero (h2 i) (h2 j)
    rw [covariance_fun_sum_fun_sum (fun i => (h2 i).const_mul _) fun i => (h2 i).const_mul _]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hc, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {f f' : ℝ → ℝ} {n M : ℕ}

/-- The distribution function at k/M. -/
def cdfAt (f : ℝ → ℝ) (M k : ℕ) : ℝ := ∑ i ∈ Finset.range k, pr f M i

/-- Centred partial sums of a normal vector: the Gaussian version of the centred number of
observations up to k/M. -/
def gcum (f : ℝ → ℝ) (n M : ℕ) (w : Fin M → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin M, √n * √(pr f M i) * ((if (i:ℕ) < k then 1 else 0) - cdfAt f M (min k M)) * w i

theorem gcum_cov (hf : UnitDensity f f') (hM : 0 < M) (s t : ℕ) :
    ∑ i : Fin M, (√n * √(pr f M i) * ((if (i:ℕ) < s then 1 else 0) - cdfAt f M (min s M))) *
      (√n * √(pr f M i) * ((if (i:ℕ) < t then 1 else 0) - cdfAt f M (min t M))) =
    n * (min (cdfAt f M (min s M)) (cdfAt f M (min t M)) -
      cdfAt f M (min s M) * cdfAt f M (min t M)) := by
  have hmono : Monotone (cdfAt f M) := fun a b h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ => hf.pr_nonneg M i
  have h1 (k : ℕ) : ∑ i ∈ Finset.range M, pr f M i * (if i < k then 1 else 0) =
      cdfAt f M (min k M) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, cdfAt]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; tauto
  have hn : √(n:ℝ) * √n = n := mul_self_sqrt n.cast_nonneg
  rw [Fin.sum_univ_eq_sum_range fun i => (√n * √(pr f M i) *
    ((if i < s then 1 else 0) - cdfAt f M (min s M))) *
      (√n * √(pr f M i) * ((if i < t then 1 else 0) - cdfAt f M (min t M)))]
  set a := cdfAt f M (min s M)
  set b := cdfAt f M (min t M)
  have e : ∀ i ∈ Finset.range M, (√n * √(pr f M i) * ((if i < s then 1 else 0) - a)) *
      (√n * √(pr f M i) * ((if i < t then 1 else 0) - b)) =
      n * (pr f M i * (if i < min s t then 1 else 0) - a * (pr f M i * (if i < t then 1 else 0)) -
        b * (pr f M i * (if i < s then 1 else 0)) + a * b * pr f M i) := by
    intro i _
    have h2 : √(pr f M i) * √(pr f M i) = pr f M i := mul_self_sqrt (hf.pr_nonneg M i)
    have h3 : (if i < min s t then (1:ℝ) else 0) =
        (if i < s then 1 else 0) * (if i < t then 1 else 0) := by
      by_cases h4 : i < s <;> by_cases h5 : i < t <;> simp [h4, h5]
    rw [h3]
    linear_combination (((if i < s then (1:ℝ) else 0) - a) * ((if i < t then 1 else 0) - b)) *
      (√(pr f M i) * √(pr f M i) * hn + n * h2)
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1, h1,
    hf.sum_pr hM]
  have h6 : cdfAt f M (min (min s t) M) = min a b := by
    rw [show min (min s t) M = min (min s M) (min t M) by omega]; exact hmono.map_min
  rw [h6]; ring

theorem gcum_law (hf : UnitDensity f f') (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ → Ω → ℝ} (hB : HaarRisk.StandardBridge μ B) :
    μ.map (fun ω (k : ℕ) => √n * B (cdfAt f M (min k M)) ω) = (normalLaw (Fin M)).map (gcum f n M) := by
  obtain ⟨g1, g2, g3, g4⟩ := linear_process (κ := Fin M) fun (k : ℕ) (i : Fin M) =>
    √n * √(pr f M i) * ((if (i:ℕ) < k then 1 else 0) - cdfAt f M (min k M))
  have hmono : Monotone (cdfAt f M) := fun a b h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ => hf.pr_nonneg M i
  have hmem (k : ℕ) : cdfAt f M (min k M) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.sum_nonneg fun i _ => hf.pr_nonneg M i,
      (hmono (min_le_right k M)).trans_eq (hf.sum_pr hM)⟩
  let k : ℕ → ℕ → ℝ := fun s t => n * (min (cdfAt f M (min s M)) (cdfAt f M (min t M)) -
      cdfAt f M (min s M) * cdfAt f M (min t M))
  have hk (J : Finset ℕ) : (Matrix.of fun s t : J => k s.val t.val).PosSemidef := by
    have he : (Matrix.of fun s t : J => k s.val t.val) = Matrix.gram ℝ fun s : J =>
        WithLp.toLp 2 fun i : Fin M => √n * √(pr f M i) *
          ((if (i:ℕ) < s.val then 1 else 0) - cdfAt f M (min s.val M)) := by
      ext s t
      rw [Matrix.gram_apply, PiLp.inner_apply]
      simp only [Matrix.of_apply, k]
      rw [← gcum_cov hf hM]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    rw [he]; exact Matrix.posSemidef_gram ℝ _
  have hB1 : IsGaussianProcess (fun (s : ℕ) ω => √n * B (cdfAt f M (min s M)) ω) μ :=
    (hB.gaussian.comp_right fun s : ℕ => cdfAt f M (min s M)).smul fun _ => √n
  refine (HaarRisk.gaussianLaw_unique (k := k) hk hB1 (fun s => (hB.measurable _).const_mul _)
    (fun s => ?_) fun s t => ?_).trans
    (HaarRisk.gaussianLaw_unique hk g1 g2 g3 fun s t => ?_).symm
  · rw [integral_const_mul, hB.centered _ (hmem s), mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, hB.cov _ (hmem s) _ (hmem t),
      ← mul_assoc, mul_self_sqrt n.cast_nonneg]
  · rw [g4, gcum_cov hf hM]

end OracleCount.RegularSecond.Noise
