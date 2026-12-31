import MiddleCut.Local
import Penalised.FastScanTransport

/-! # A piece of a Brownian bridge, completed by one normal variable, is a Brownian path -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MiddleCut
open OracleCount OracleCount.HaarRisk
open OracleCount.Penalised.Local (Path wiener wiener_brownian)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ → Ω → ℝ} {a d : ℝ}

/-- The bridge on [a,a+d], scaled to unit time, with the missing end added. -/
def piece (B : ℝ → Ω → ℝ) (a d t : ℝ) (p : Ω × ℝ) : ℝ := (√d)⁻¹*(B (a+d*t) p.1 - B a p.1) + √d*t*p.2

theorem piece_meas (h : StandardBridge μ B) (t : ℝ) : Measurable (piece B a d t) :=
  ((((h.measurable _).comp measurable_fst).sub ((h.measurable _).comp measurable_fst)).const_mul _).add
    (measurable_snd.const_mul _)

theorem piece_gauss (h : StandardBridge μ B) (a d : ℝ) :
    IsGaussianProcess (fun t : Icc (0:ℝ) 1 => piece B a d t) (μ.prod (gaussianReal 0 1)) := by
  classical
  have := h.gaussian.isProbabilityMeasure
  constructor
  intro J
  let I : Finset ℝ := insert a (J.image fun t : Icc (0:ℝ) 1 => a+d*(t:ℝ))
  have hI (j : J) : a+d*(j.1:ℝ) ∈ I := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun t : Icc (0:ℝ) 1 => a+d*(t:ℝ)) j.2)
  have h0 : a ∈ I := Finset.mem_insert_self _ _
  let Y := fun ω => I.restrict (fun t => B t ω)
  have hy : HasGaussianLaw Y μ := h.gaussian.hasGaussianLaw I
  have hm : Measurable Y := Measurable.of_eval fun i => h.measurable _
  have hz : HasGaussianLaw (Prod.map Y (id : ℝ → ℝ)) (μ.prod (gaussianReal 0 1)) := by
    refine ⟨(hm.prodMap measurable_id).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map μ _ hm measurable_id, Measure.map_id]
    have := hy.isGaussian_map
    infer_instance
  let L : (I → ℝ) × ℝ →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun j =>
    (√d)⁻¹ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨a+d*(j.1:ℝ), hI j⟩ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨a, h0⟩).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (√d*(j.1:ℝ)) • ContinuousLinearMap.snd ℝ _ _
  refine (hz.map L).congr (ae_of_all _ fun p => ?_)
  ext i
  rfl

theorem piece_law (h : StandardBridge μ B) (ha : 0 ≤ a) (hd : 0 < d) (h1 : a+d ≤ 1) :
    (μ.prod (gaussianReal 0 1)).map (fun p (t : Icc (0:ℝ) 1) => piece B a d t p) =
      wiener.map (fun W (t : Icc (0:ℝ) 1) => W t) := by
  have := h.gaussian.isProbabilityMeasure
  let ν := gaussianReal 0 1
  have hs := Real.sq_sqrt hd.le
  have s0 : 0 < √d := Real.sqrt_pos.mpr hd
  have mem (t : Icc (0:ℝ) 1) : a+d*(t:ℝ) ∈ Icc (0:ℝ) 1 := by
    have := t.2.1; have := t.2.2; constructor <;> nlinarith
  have m0 : a ∈ Icc (0:ℝ) 1 := ⟨ha, by linarith⟩
  have hi (t : ℝ) : MemLp (B t) 2 μ := (h.gaussian.hasGaussianLaw_eval t).memLp_two
  have hj : MemLp (id : ℝ → ℝ) 2 ν := IsGaussian.memLp_two_id
  let Y := fun (t : Icc (0:ℝ) 1) => B (a+d*t) - B a
  have yy (t) : MemLp (Y t) 2 μ := (hi _).sub (hi _)
  have ym (t) : Measurable (Y t) := (h.measurable _).sub (h.measurable _)
  let Z := fun p : Ω × ℝ => p.2
  have hz : MemLp Z 2 (μ.prod ν) := hj.comp_snd μ
  have hy (t) : MemLp (Y t ∘ Prod.fst) 2 (μ.prod ν) := (yy t).comp_fst ν
  have e (t : Icc (0:ℝ) 1) : piece B a d t = fun p => (√d)⁻¹*(Y t ∘ Prod.fst) p + √d*t*Z p := rfl
  have y0 (t) : ∫ ω, Y t ω ∂μ = 0 := by
    change ∫ ω, (B (a+d*t) ω - B a ω) ∂μ = 0
    rw [integral_sub ((hi _).integrable (by norm_num)) ((hi _).integrable (by norm_num)),
      h.centered _ (mem t), h.centered _ m0, sub_zero]
  have w0 : MeasurePreserving (fun W : Path => W) wiener wiener := MeasurePreserving.id _
  have hw := wiener_brownian.toIsPreBrownianReal
  let nn (t : Icc (0:ℝ) 1) : NNReal := ⟨t, t.2.1⟩
  refine Penalised.Extreme.Fast.ScanTransport.centered_law (B := fun t : Icc (0:ℝ) 1 => piece B a d t)
    (Z := fun (t : Icc (0:ℝ) 1) (W : Path) => W t) (hw.isGaussianProcess.comp_right nn) (piece_gauss h a d)
    (fun t => ContinuousMap.measurable_eval _) (fun t => piece_meas h t) (fun t => hw.integral_eval (nn t)) (fun t => ?_) (fun s t => ?_)
  · rw [e, integral_add (((hy t).integrable (by norm_num)).const_mul _) ((hz.integrable (by norm_num)).const_mul _),
      integral_const_mul, integral_const_mul]
    have : ∫ p, (Y t ∘ Prod.fst) p ∂μ.prod ν = 0 := by
      change ∫ p : Ω × ℝ, Y t p.1 ∂μ.prod ν = 0
      rw [integral_fun_fst, y0]; simp
    rw [this, integral_fun_snd (fun x : ℝ => x), integral_id_gaussianReal]; simp
  · have c1 : cov[Y s, Y t; μ] = d*min (s:ℝ) t - d^2*(s*t) := by
      change cov[B (a+d*s) - B a, B (a+d*t) - B a; μ] = _
      rw [covariance_sub_left (hi _) (hi _) ((hi _).sub (hi _)), covariance_sub_right (hi _) (hi _) (hi _),
        covariance_sub_right (hi _) (hi _) (hi _), h.cov _ (mem s) _ (mem t), h.cov _ (mem s) _ m0,
        h.cov _ m0 _ (mem t), h.cov _ m0 _ m0]
      have p1 := mul_nonneg hd.le s.2.1
      have p2 := mul_nonneg hd.le t.2.1
      rw [min_self, min_eq_right (show a ≤ a+d*(s:ℝ) by linarith), min_eq_left (show a ≤ a+d*(t:ℝ) by linarith), min_add_add_left, ← mul_min_of_nonneg _ _ hd.le]
      ring
    have h1 : cov[Y s ∘ Prod.fst, Y t ∘ Prod.fst; μ.prod ν] = d*min (s:ℝ) t - d^2*(s*t) := by
      rw [← covariance_map (ym _).aestronglyMeasurable (ym _).aestronglyMeasurable measurable_fst.aemeasurable,
        Measure.map_fst_prod, measure_univ, one_smul, c1]
    have h2 : cov[Z,Z; μ.prod ν] = 1 := by
      change cov[id ∘ Prod.snd,id ∘ Prod.snd; μ.prod ν] = _
      rw [← covariance_map measurable_id.aestronglyMeasurable
        measurable_id.aestronglyMeasurable measurable_snd.aemeasurable,
        Measure.map_snd_prod, measure_univ, one_smul, covariance_self measurable_id.aemeasurable,
        variance_id_gaussianReal, NNReal.coe_one]
    have h3 (u) : cov[Y u ∘ Prod.fst, Z; μ.prod ν] = 0 := by
      have := covariance_fst_snd_prod (yy u) hj
      exact this
    have h4 (u) : cov[Z, Y u ∘ Prod.fst; μ.prod ν] = 0 := by rw [covariance_comm]; exact h3 u
    have hr : cov[fun W : Path => W s, fun W : Path => W t; wiener] = min (s:ℝ) t := by
      have := hw.covariance_fun_eval (nn s) (nn t)
      exact this.trans (NNReal.coe_min _ _)
    have e' (t : Icc (0:ℝ) 1) : piece B a d t = (fun p => (√d)⁻¹*(Y t ∘ Prod.fst) p) + (fun p => √d*t*Z p) := rfl
    have q1 (t : Icc (0:ℝ) 1) : MemLp (fun p => (√d)⁻¹*(Y t ∘ Prod.fst) p) 2 (μ.prod ν) := (hy t).const_mul _
    have q2 (t : Icc (0:ℝ) 1) : MemLp (fun p => √d*t*Z p) 2 (μ.prod ν) := hz.const_mul _
    rw [hr, e' s, e' t, covariance_add_left (q1 s) (q2 s) ((q1 t).add (q2 t)),
      covariance_add_right (q1 s) (q1 t) (q2 t), covariance_add_right (q2 s) (q1 t) (q2 t)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, h1, h2, h3, h4]
    have : (√d)⁻¹*((√d)⁻¹*(d*min (s:ℝ) t - d^2*(s*t))) = min (s:ℝ) t - d*(s*t) := by
      rw [← mul_assoc, ← mul_inv, ← sq, hs]; field_simp
    rw [this]
    linear_combination (s*t:ℝ)*hs

end MiddleCut
