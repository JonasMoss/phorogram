module

public import PseudoRegular.BrownianWindow
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Real Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

/-- A countable family of evaluations suffices to identify a finite measure. -/
private theorem eval_ext {A E : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [PolishSpace A] [BorelSpace A] [TopologicalSpace E] [MeasurableSpace E]
    [T2Space E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure A} [IsFiniteMeasure μ] (e : A → ℕ → E)
    (hc : Continuous e) (hi : Function.Injective e)
    (h : ∀ J : Finset ℕ, μ.map (fun x (j : J) => e x j) =
      ν.map (fun x (j : J) => e x j)) : μ = ν := by
  apply (hc.measurableEmbedding hi).map_injective
  apply IsProjectiveLimit.unique (P := fun J : Finset ℕ => μ.map (fun x (j : J) => e x j))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict _) hc.measurable]
    rfl
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict _) hc.measurable]
    exact (h J).symm

private theorem path_inj {f g : Path} (h : ∀ n, f (denseSeq I n) = g (denseSeq I n)) :
    f = g := by
  apply DFunLike.coe_injective
  refine Continuous.ext_on (denseRange_denseSeq I) f.continuous g.continuous ?_
  rintro _ ⟨n,rfl⟩
  exact h n

/-- Finite-dimensional distributions determine the law on continuous paths. -/
theorem window_measure_ext {μ ν : Measure Path} [IsFiniteMeasure μ]
    (h : ∀ J : Finset ℕ, ∀ t : J → I, μ.map (fun x j => x (t j)) =
      ν.map (fun x j => x (t j))) : μ = ν := by
  apply eval_ext (fun f n => f (denseSeq I n)) (by fun_prop)
  · exact fun _ _ he => path_inj (congrFun he)
  · exact fun J => h J (fun j => denseSeq I j)

/-- A common Brownian finite-dimensional law, including repeated times. -/
theorem window_eval_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hw : IsPreBrownianReal W P) {X : Ω → Path}
    (hx : ∀ᵐ ω ∂P, ∀ t : I, X ω t = W t.val.toNNReal ω)
    {ι : Type*} [Fintype ι] (t : ι → I) :
    let J := Finset.univ.image (fun i => (t i).val.toNNReal)
    let proj : (J → ℝ) → ι → ℝ := fun f i => f ⟨(t i).val.toNNReal, Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,rfl⟩⟩
    HasLaw (fun ω i => X ω (t i)) ((BrownianReal.projectiveFamily J).map proj) P := by
  intro J proj
  have hp : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
  have hp' : HasLaw proj ((BrownianReal.projectiveFamily J).map proj)
      (BrownianReal.projectiveFamily J) := ⟨hp.aemeasurable, rfl⟩
  apply (hp'.comp (hw.hasLaw J)).congr
  filter_upwards [hx] with ω h
  exact funext fun i => h (t i)

variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {W : ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ψ → ℝ}

/-- Every continuous unit Brownian version has the same path law. -/
theorem window_unit_law (hw : IsPreBrownianReal W P) (hb : IsPreBrownianReal B Q)
    {X : Ω → Path} {Y : Ψ → Path} (hm : AEMeasurable X P) (hn : AEMeasurable Y Q)
    (hx : ∀ᵐ ω ∂P, ∀ t : I, X ω t = W t.val.toNNReal ω)
    (hy : ∀ᵐ ω ∂Q, ∀ t : I, Y ω t = B t.val.toNNReal ω) : P.map X = Q.map Y := by
  have := hw.isGaussianProcess.isProbabilityMeasure
  refine window_measure_ext fun J t => ?_
  have he : Measurable (fun f : Path => fun j => f (t j)) := by
    apply Continuous.measurable
    fun_prop
  rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hm,
      AEMeasurable.map_map_of_aemeasurable he.aemeasurable hn]
  exact (window_eval_law hw hx t).map_eq.trans (window_eval_law hb hy t).map_eq.symm

/-- Increments on a window with origin a and duration d have the scaled
unit path law. The two spaces and Brownian motions may be unrelated. -/
theorem segment_law (hw : IsPreBrownianReal W P) (hb : IsPreBrownianReal B Q)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    {X : Ω → Path} {Y : Ψ → Path} (hm : AEMeasurable X P) (hn : AEMeasurable Y Q)
    (hx : ∀ᵐ ω ∂P, ∀ t : I, X ω t = W (a+d*t.val).toNNReal ω - W a.toNNReal ω)
    (hy : ∀ᵐ ω ∂Q, ∀ t : I, Y ω t = B t.val.toNNReal ω) :
    P.map X = (Q.map Y).map (fun x => √d • x) := by
  let Z := fun ω => (√d)⁻¹ • X ω
  have hz : AEMeasurable Z P := hm.const_smul (√d)⁻¹
  have hW := (hw.shift a.toNNReal).smul (show d.toNNReal ≠ 0 by positivity)
  have hZ : ∀ᵐ ω ∂P, ∀ t : I, Z ω t =
      (√(d.toNNReal:ℝ))⁻¹ * (W (a.toNNReal + d.toNNReal * t.val.toNNReal) ω - W a.toNNReal ω) := by
    filter_upwards [hx] with ω h t
    simp only [Z,smul_apply,smul_eq_mul,h,Real.coe_toNNReal d hd.le,
      Real.toNNReal_add ha (mul_nonneg hd.le t.property.1), Real.toNNReal_mul hd.le]
  rw [← window_unit_law hW hb hz hn hZ hy,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hz]
  congr 1
  ext ω t
  simp [Z, smul_smul, Real.sqrt_ne_zero'.mpr hd]

theorem brownianWindow_unit (h : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t : I, brownianWindow W 0 1 ω t = W t.val.toNNReal ω := by
  filter_upwards [brownianWindow_ae h 0 1,h.eval_zero_ae_eq_zero] with ω hx h0 t
  simp [hx, h0]

theorem brownianWindow_law (h : IsBrownianReal W P)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    P.map (brownianWindow W a d) = (P.map (brownianWindow W 0 1)).map (fun x => √d • x) :=
  segment_law h.toIsPreBrownianReal h.toIsPreBrownianReal ha hd
    (brownianWindow_meas h a d) (brownianWindow_meas h 0 1)
    (brownianWindow_ae h a d) (brownianWindow_unit h)

theorem windowMk_law (h : IsBrownianReal W P)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    P.map (windowMk h a d) = (P.map (brownianWindow W 0 1)).map (fun x => √d • x) :=
  segment_law h.toIsPreBrownianReal h.toIsPreBrownianReal ha hd
    (windowMk_meas h a d).aemeasurable (brownianWindow_meas h 0 1)
    (windowMk_ae h a d) (brownianWindow_unit h)

end OracleCount.PseudoRegular
