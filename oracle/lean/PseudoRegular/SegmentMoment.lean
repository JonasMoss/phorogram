module
public import PseudoRegular.SegmentLaw
public import PseudoRegular.WindowVec
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Real Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem rot_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (μ : Measure E) [SFinite μ] (θ : ℝ)
    {f : E → F} (hf : Measurable f)
    (he : Prod.map f f ∘ (ContinuousLinearMap.rotation θ) =
      ContinuousLinearMap.rotation θ ∘ Prod.map f f) :
    ((μ.prod μ).map (ContinuousLinearMap.rotation θ)).map (Prod.map f f) =
      ((μ.map f).prod (μ.map f)).map (ContinuousLinearMap.rotation θ) := by
  rw [Measure.map_prod_map μ μ hf hf,
    Measure.map_map (hf.prodMap hf) (by fun_prop), Measure.map_map (by fun_prop)
      (hf.prodMap hf), he]

private theorem eval_rot (h : IsBrownianReal W P) {ι : Type*} [Fintype ι]
    (t : ι → I) (θ : ℝ) :
    let μ := P.map (brownianWindow W 0 1)
    let f : Path → ι → ℝ := fun x i => x (t i)
    ((μ.prod μ).map (ContinuousLinearMap.rotation θ)).map (Prod.map f f) =
      (μ.prod μ).map (Prod.map f f) := by
  intro μ f
  have := h.isGaussianProcess.isProbabilityMeasure
  have hf : Measurable f := by apply Continuous.measurable; unfold f; fun_prop
  have hcom : Prod.map f f ∘ (ContinuousLinearMap.rotation θ) =
      ContinuousLinearMap.rotation θ ∘ Prod.map f f := by
    ext p i <;> simp [f,ContinuousLinearMap.rotation_apply]
  rw [rot_map μ θ hf hcom, ← Measure.map_prod_map μ μ hf hf]
  let J := Finset.univ.image (fun i => (t i).val.toNNReal)
  let g : (J → ℝ) → ι → ℝ := fun f i => f ⟨(t i).val.toNNReal,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have hgc : Prod.map g g ∘ (ContinuousLinearMap.rotation θ) =
      ContinuousLinearMap.rotation θ ∘ Prod.map g g := by
    ext p i <;> simp [g,ContinuousLinearMap.rotation_apply]
  have hm : μ.map f = (BrownianReal.projectiveFamily J).map g := by
    unfold μ
    rw [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (brownianWindow_meas h 0 1)]
    exact (window_eval_law h.toIsPreBrownianReal (brownianWindow_unit h) t).map_eq
  rw [hm, ← rot_map _ θ hg hgc, IsGaussian.map_rotation_eq_self
    (BrownianReal.integral_id_projectiveFamily' _) θ, Measure.map_prod_map _ _ hg hg]

/-- Orthogonal mixing of two independent unit paths preserves their joint law. -/
theorem window_rotation (h : IsBrownianReal W P) (θ : ℝ) :
    let μ := P.map (brownianWindow W 0 1)
    (μ.prod μ).map (ContinuousLinearMap.rotation θ) = μ.prod μ := by
  intro μ
  let ν := (μ.prod μ).map (ContinuousLinearMap.rotation θ)
  have := h.isGaussianProcess.isProbabilityMeasure
  let e := fun p : Path × Path => fun n : ℕ => (p.1 (denseSeq I n), p.2 (denseSeq I n))
  have hi : Function.Injective e := by
    intro p q he
    exact Prod.ext (dense_window_embedding.injective (funext fun i => congrArg Prod.fst (congrFun he i)))
      (dense_window_embedding.injective (funext fun i => congrArg Prod.snd (congrFun he i)))
  have hc : Continuous e := by unfold e; fun_prop
  apply (hc.measurableEmbedding hi).map_injective
  apply IsProjectiveLimit.unique (P := fun J : Finset ℕ => ν.map (fun p (j : J) => e p j))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict _) hc.measurable]
    rfl
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict _) hc.measurable]
    let f := fun x : Path => fun j : J => x (denseSeq I j.val)
    let g := fun p : (J → ℝ) × (J → ℝ) => fun j : J => (p.1 j,p.2 j)
    have hf : Measurable f := by apply Continuous.measurable; unfold f; fun_prop
    have hg : Measurable g := by apply Continuous.measurable; unfold g; fun_prop
    have hh : ν.map (Prod.map f f) = (μ.prod μ).map (Prod.map f f) :=
      eval_rot h (fun j : J => denseSeq I j.val) θ
    have hh' := congrArg (Measure.map g) hh
    rw [Measure.map_map hg (hf.prodMap hf), Measure.map_map hg (hf.prodMap hf)] at hh'
    exact hh'.symm

/-- Fernique's theorem for the unit Brownian sup norm. -/
theorem window_exp (h : IsBrownianReal W P) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x : Path => Real.exp (c * ‖x‖^2))
      (P.map (brownianWindow W 0 1)) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  exact exists_integrable_exp_sq_of_map_rotation_eq_self (window_rotation h _)

/-- All finite powers of the unit Brownian sup norm are integrable. -/
theorem window_memLp (h : IsBrownianReal W P) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp id p (P.map (brownianWindow W 0 1)) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let μ := P.map (brownianWindow W 0 1)
  suffices MemLp (fun x => ‖x‖ ^ 2) (p / 2) μ by
    rw [← memLp_norm_rpow_iff (q := 2) (by fun_prop) (by simp) (by simp)]
    simpa [μ] using this
  lift p to ℝ≥0 using hp
  convert memLp_of_mem_interior_integrableExpSet ?_ (p / 2)
  · simp
  obtain ⟨c,hc,hc'⟩ := window_exp h
  have hn : Integrable (fun x : Path => Real.exp (-c * ‖x‖^2)) μ := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hs : Set.Ioo (-c) c ⊆ interior (integrableExpSet (fun x : Path => ‖x‖^2) μ) := by
    rw [IsOpen.subset_interior_iff isOpen_Ioo]
    exact fun x hx => integrable_exp_mul_of_le_of_le hn hc' hx.1.le hx.2.le
  exact hs ⟨by linarith,hc⟩

theorem windowMk_memLp (h : IsBrownianReal W P) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (windowMk h a d) p P := by
  change MemLp (id ∘ windowMk h a d) p P
  rw [← memLp_map_measure_iff (by fun_prop) (windowMk_meas h _ _).aemeasurable,
    windowMk_law h ha hd, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact (window_memLp h p hp).const_smul (√d)

theorem windowVec_memLp {n : ℕ} (h : IsBrownianReal W P) (a d : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 < d i) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (windowVec h a d) p P :=
  memLp_pi_iff.mpr fun i => windowMk_memLp h (ha i) (hd i) p hp

theorem windowVec_moment {n : ℕ} (h : IsBrownianReal W P) (a d : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) :
    Integrable (fun ω => ‖windowVec h a d ω‖^n) P := by
  have := h.isGaussianProcess.isProbabilityMeasure
  exact (windowVec_memLp h a d (fun i => (ha i).le) hd n (by simp)).integrable_norm_pow'

end OracleCount.PseudoRegular
