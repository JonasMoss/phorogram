module
public import HistogramAIC.LikelihoodDeterminant
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
/-! Weighted second moment comparison for both scheduled velocities.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Trace

open MeasureTheory Metric

open scoped Matrix.Norms.Elementwise
variable {m n : ℕ}

def jacobian (v : Sample m → Sample m) (X : Sample m) :=
  LinearMap.toMatrix' (fderiv ℝ v X).toLinearMap

def drift (v : Sample m → Sample m) (X : Sample m) (j : Fin m) :=
  v X j / density (X j)

def block (v : Sample m → Sample m) (X : Sample m) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (jacobian v X) 0 0 (Matrix.diagonal (drift v X))

def energy (v : Sample m → Sample m) (X : Sample m) :=
  (jacobian v X * jacobian v X).trace + ∑ j, drift v X j ^ 2

theorem energy_eq (v : Sample m → Sample m) (X : Sample m) :
    (block v X * block v X).trace = energy v X := by
  simp only [block,Matrix.fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add,
    Matrix.trace_fromBlocks,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,energy,sq]

theorem det_eq (v : Sample m → Sample m) (X : Sample m) (t : ℝ)
    (hx : ∀ j, 0 < density (X j)) :
    Determinant.value (block v X) t = Euler.ratio v t X := by
  have h : (1 : Matrix (Fin m) (Fin m) ℝ) + t • Matrix.diagonal (drift v X) =
      Matrix.diagonal (fun j => density ((X+t • v X) j) / density (X j)) := by
    ext j k
    by_cases hj : j = k
    · subst k
      simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul,
        Matrix.diagonal_apply_eq,drift,Pi.add_apply,Pi.smul_apply]
      field_simp [(hx j).ne']
      unfold density
      ring
    simp [hj]
  have hd : (1 + t • jacobian v X).det = Euler.jac v t X := by
    change _ = LinearMap.det (LinearMap.id + t • (fderiv ℝ v X).toLinearMap)
    rw [← LinearMap.det_toMatrix',map_add,map_smul,LinearMap.toMatrix'_id]
    rfl
  unfold Determinant.value block Euler.ratio
  rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_smul,Matrix.fromBlocks_add,
    smul_zero,zero_add,Matrix.det_fromBlocks_zero₂₁,hd,h,Matrix.det_diagonal,
    Finset.prod_div_distrib,mul_div_assoc']
  rfl

theorem density_deriv (X z : Sample m) (hx : ∀ j, 0 < density (X j)) :
    fderiv ℝ jointDensity X z = jointDensity X * ∑ j, z j / density (X j) := by
  have h (j : Fin m) (_ : j ∈ Finset.univ) :
      HasDerivAt (fun t : ℝ => density ((X+t • z) j)) (z j) 0 := by
    simpa [density] using (((hasDerivAt_id' (0:ℝ)).mul_const (z j)).const_add (X j)).const_add (1/2:ℝ)
  have hf : DifferentiableAt ℝ jointDensity X := by unfold jointDensity density; fun_prop
  have hc : HasDerivAt (fun t : ℝ => jointDensity (X+t • z)) (fderiv ℝ jointDensity X z) 0 := by
    have he := ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add X
    simpa [Function.comp_def] using! (show DifferentiableAt ℝ jointDensity (X+(0:ℝ) • z) by
      simpa using hf).hasFDerivAt.comp_hasDerivAt 0 he
  rw [hc.unique (HasDerivAt.fun_finsetProd (f:=fun j t => density ((X+t • z) j)) h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [zero_smul,add_zero,smul_eq_mul,jointDensity]
  rw [← Finset.prod_erase_mul _ _ hj]
  field_simp [(hx j).ne']

variable {v : Sample m → Sample m} {X : Sample m}

theorem trace_eq (hx : ∀ j, 0 < density (X j)) (hd : DifferentiableAt ℝ v X) :
    (block v X).trace =
      DistanceCutoff.div (fun y => jointDensity y • v y) X / jointDensity X := by
  have he : (jacobian v X).trace = DistanceCutoff.div v X := by
    apply Finset.sum_congr rfl
    intro j _
    have h := ((hasFDerivAt_pi'.mp hd.hasFDerivAt) j).fderiv
    rw [h]
    have e : DistanceCutoff.axis j = Pi.single j (1:ℝ) := by
      funext i
      simp [DistanceCutoff.axis,Pi.single_apply,eq_comm]
    rw [e]
    exact LinearMap.toMatrix'_apply _ _ _
  have hf : DifferentiableAt ℝ jointDensity X := by unfold jointDensity density; fun_prop
  have hp : 0 < jointDensity X := Finset.prod_pos fun j _ => hx j
  change _ = DistanceCutoff.div (fun y j => jointDensity y * v y j) X / _
  rw [DistanceCutoff.div_mul hf (differentiableAt_pi.mp hd),density_deriv _ _ hx,
    block,Matrix.trace_fromBlocks,Matrix.trace_diagonal,he]
  unfold drift
  field_simp

theorem meas (hv : LocallyLipschitz v) : Measurable (block v) := by
  apply Measurable.of_eval_matrix
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h := (ContinuousLinearMap.apply ℝ (Sample m) (Pi.single j (1:ℝ))).continuous.measurable.comp
        (measurable_fderiv ℝ v)
      exact (measurable_pi_apply i).comp h
    | inr j => exact measurable_const
  | inr i =>
    cases j with
    | inl j => exact measurable_const
    | inr j =>
      by_cases e : i = j
      · subst j
        simp only [block,Matrix.fromBlocks_apply₂₂,Matrix.diagonal_apply_eq,drift,density]
        exact ((measurable_pi_apply i).comp hv.continuous.measurable).div
          (measurable_const.add (measurable_pi_apply i))
      simp [block,e]

theorem bound (hv : LocallyLipschitz v) :
    ∃ R : ℝ, ∀ X : Sample m, (∀ j, X j ∈ Ioo (0:ℝ) 1) → ‖block v X‖ ≤ R := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Sample m) 2) hv.locallyLipschitzOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Sample m) 2).exists_bound_of_continuousOn
    hv.continuous.continuousOn
  refine ⟨max (K:ℝ) (2*|B|),fun X hx => ?_⟩
  have h : ‖X‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
    rw [Real.norm_eq_abs,abs_of_pos (hx j).1]
    exact (hx j).2.le
  have hm : closedBall (0 : Sample m) 2 ∈ 𝓝 X :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball,dist_zero_right]; linarith)
  have hz : 0 ≤ max (K:ℝ) (2*|B|) := K.coe_nonneg.trans (le_max_left _ _)
  rw [Matrix.norm_def]
  apply (pi_norm_le_iff_of_nonneg hz).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hz).mpr
  intro j
  rcases i with i|i <;> rcases j with j|j
  · apply le_trans _ (le_max_left _ _)
    change ‖fderiv ℝ v X (Pi.single j 1) i‖ ≤ _
    refine (norm_le_pi_norm _ i).trans (((fderiv ℝ v X).le_opNorm _).trans ?_)
    rw [Pi.norm_single,norm_one,mul_one]
    exact norm_fderiv_le_of_lipschitzOn ℝ hm hK
  · exact (norm_zero (E:=ℝ)).le.trans hz
  · exact (norm_zero (E:=ℝ)).le.trans hz
  · change ‖Matrix.diagonal (drift v X) i j‖ ≤ _
    by_cases e : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,drift,norm_div,Real.norm_eq_abs (density _),
        abs_of_pos (show 0 < density (X i) by unfold density; linarith [(hx i).1])]
      apply le_trans _ (le_max_right _ _)
      have he := (norm_le_pi_norm (v X) i).trans (hB X (mem_of_mem_nhds hm))
      unfold density
      rw [div_le_iff₀ (by linarith [(hx i).1])]
      nlinarith [(hx i).1,le_abs_self B,abs_nonneg B]
    simp [e]

variable [NeZero n] (A : Config n) (d : Fin 2) (i : Activation.Block n)

theorem local_velocity (p : Index A d i m) (hx : X ∈ domain A d i p) :
    velocity A d i =ᶠ[𝓝 X] p.val.1.speed p.val.2 := by
  filter_upwards [(show IsOpen (domain A d i p) from isOpen_interior).mem_nhds hx] with Y hy
  obtain ⟨_,_,ha,hd⟩ := data A d i p hy
  unfold velocity Transport.speed
  rw [ha,hd]

theorem region_bound (p : Index A d i m) :
    IntegrableOn (energy (velocity A d i)) (domain A d i p) (iid m) ∧
    (∫ X in domain A d i p, weighted A d i X ^ 2 ∂iid m) ≤
      ∫ X in domain A d i p, energy (velocity A d i) X ∂iid m := by
  let v := p.val.1.speed p.val.2
  let U := domain A d i p
  have hv : LocallyLipschitz v := DistanceCutoff.speed_lip _ _
  have hu : MeasurableSet U := isOpen_interior.measurableSet
  have hx (X) (h : X ∈ U) (j) : 0 < density (X j) := by
    unfold density
    linarith [((data A d i p h).1 j).1]
  obtain ⟨R,hR⟩ := bound hv
  have hs : ∀ᵐ X ∂(iid m).restrict U, block v X ∈ closedBall 0 R := by
    filter_upwards [ae_restrict_mem hu] with X h
    rw [mem_closedBall,dist_zero_right]
    exact hR _ (data A d i p h).1
  have cost : ∀ᶠ t : ℝ in 𝓝 0, (∫ X in U, |Determinant.value (block v X) t| ∂iid m)
      ≤ ((iid m).restrict U).real univ := by
    filter_upwards [Euler.mass_bound A d i p] with t ht
    rw [Measure.real,Measure.restrict_apply_univ]
    apply le_trans (le_of_eq _) ht
    apply setIntegral_congr_fun hu
    intro X h
    exact congrArg abs (det_eq v X t (hx X h))
  obtain ⟨hi,hb⟩ := Determinant.square_compare (meas hv) (isCompact_closedBall _ _) hs cost
  have h1 : (fun X => (block v X * block v X).trace) =ᵐ[(iid m).restrict U]
      energy (velocity A d i) := by
    filter_upwards [ae_restrict_mem hu] with X h
    have he := local_velocity A d i p h
    rw [energy_eq]
    unfold energy jacobian drift
    rw [he.fderiv_eq,he.self_of_nhds]
  have h2 : (fun X => (block v X).trace^2) =ᵐ[(iid m).restrict U]
      (fun X => weighted A d i X ^ 2) := by
    filter_upwards [ae_restrict_mem hu,ae_restrict_of_ae ((iid_ac m).ae_le
      (Euler.vector_ae hv))] with X h hd
    rw [trace_eq (hx X h) hd,weighted_eq A d i p h]
    rfl
  rw [integral_congr_ae h1,integral_congr_ae h2] at hb
  exact ⟨hi.congr h1,hb⟩

theorem moment_le (m : ℕ) :
    Integrable (energy (velocity A d i)) (iid m) ∧
    moment A d i m ≤ ∫ X, energy (velocity A d i) X ∂iid m := by
  have : Finite (Index A d i m) := finite_index A d i
  have hi : IntegrableOn (energy (velocity A d i)) (⋃ p, domain A d i p) (iid m) :=
    integrableOn_finite_iUnion.mpr fun p => (region_bound A d i p).1
  unfold IntegrableOn at hi
  rw [Measure.restrict_eq_self_of_ae_mem (union_ae A d i)] at hi
  exact ⟨hi,hasSum_le (fun p => (region_bound A d i p).2)
    (sum_integral A d i (square A d i)) (sum_integral A d i hi)⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Trace

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.Tuning

open Rate PoissonGrid Broad MeasureTheory MotionTest MotionTest.Choices
variable {c M : ℝ} (T : Tuning c M)

def TraceBudget : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (h : Scale n T.E)
    (ne : (MergePrice.mesh n T.V T.W M T.γ).Nonempty) d i (s : Finset ℕ),
    ∑ m ∈ s, MotionTest.weight n m *
      (∫ X, Trace.energy (MotionTest.velocity (config h T.D T.C T.P ne) d i) X ∂iid m) ≤
        (n:ℝ)^(9/100:ℝ) / 4

theorem moment_of_trace (ht : T.TraceBudget) : T.MomentBudget := by
  filter_upwards [ht] with n hn
  intro inst h ne d i
  let A := config h T.D T.C T.P ne
  let f := fun m => MotionTest.weight n m * moment A d i m
  have hf : 0 ≤ f := fun m =>
    mul_nonneg measureReal_nonneg (integral_nonneg fun _ => sq_nonneg _)
  have hs (s : Finset ℕ) : ∑ m ∈ s, f m ≤ (n:ℝ)^(9/100:ℝ) / 4 :=
    (Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (Trace.moment_le A d i m).2
        (show 0 ≤ MotionTest.weight n m from measureReal_nonneg)).trans (hn h ne d i s)
  have hsum := summable_of_sum_le hf hs
  exact ⟨∑' m, f m,hsum.hasSum,by linarith [hsum.tsum_le_of_sum_le hs]⟩

theorem of_trace (hc : 0 < c) (hcM : c ≤ M) (ht : T.TraceBudget) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  T.of_moment hc hcM (T.moment_of_trace ht)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.Tuning
