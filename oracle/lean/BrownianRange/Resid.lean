module

public import BrownianRange.Normal
public import BrownianRange.Slepian
public import BrownianRange.Arc
import Mathlib.Tactic

/-! # The residual of the smoother and its zeros

R = W - g is the difference of the path and its smoothed version. On an interval of length z it keeps
one sign with probability at most arcsin(e^{-2bz})/π. -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped Topology NNReal ENNReal RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {b s t T : ℝ}

/-! ### Finite families -/

theorem Lin.L2 {Y : Path → ℝ} (hY : Lin Y) : MemLp Y 2 wiener := by
  have h := hY.law
  have h1 : MemLp id 2 (wiener.map Y) := by rw [h]; exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff (by fun_prop) hY.meas.aemeasurable).1 h1

section family
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Path → ℝ} {S : Matrix ι ι ℝ}

omit [DecidableEq ι] in
private theorem form_eq (hY : ∀ i, Lin (Y i)) (hS : ∀ i j, ∫ W, Y i W * Y j W ∂wiener = S i j)
    (a : ι → ℝ) : ∫ W, (∑ i, a i * Y i W) * (∑ i, a i * Y i W) ∂wiener = a ⬝ᵥ (S *ᵥ a) := by
  have hi (i j : ι) : Integrable (fun W => a i * Y i W * (a j * Y j W)) wiener := by
    have := (((hY i).L2.integrable_mul (hY j).L2).const_mul (a i * a j))
    refine this.congr (Eventually.of_forall fun W => ?_)
    simp only [Pi.mul_apply]; ring
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hS, ← mul_assoc, mul_right_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  simp only []; ring

omit [DecidableEq ι] in
theorem family_pos (hY : ∀ i, Lin (Y i)) (hS : ∀ i j, ∫ W, Y i W * Y j W ∂wiener = S i j) :
    S.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · ext i j
    rw [conjTranspose_apply, star_trivial, ← hS, ← hS]
    simp only [mul_comm]
  · rw [star_trivial, ← form_eq hY hS]
    exact integral_nonneg fun W => mul_self_nonneg _

theorem family_law (hY : ∀ i, Lin (Y i)) (hS : ∀ i j, ∫ W, Y i W * Y j W ∂wiener = S i j) :
    wiener.map (fun W => (toLp 2 fun i => Y i W : EuclideanSpace ℝ ι)) = gam S := by
  have hm : Measurable fun W => (toLp 2 fun i => Y i W : EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => (hY i).meas)
  have hp : IsProbabilityMeasure (wiener.map fun W => (toLp 2 fun i => Y i W : EuclideanSpace ℝ ι)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun ?_
  ext x
  have hl := Lin.sum Finset.univ fun i => (hY i).mul (x i)
  rw [charFun_multivariateGaussian (family_pos hY hS), charFun_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  have e (W : Path) : Complex.exp (⟪(toLp 2 fun i => Y i W : EuclideanSpace ℝ ι), x⟫ * Complex.I) =
      Complex.exp (((1:ℝ):ℂ) * ((∑ i, x i * Y i W : ℝ) : ℂ) * Complex.I) := by
    simp [PiLp.inner_apply]
  simp_rw [e]
  rw [← integral_map (φ := fun W => ∑ i, x i * Y i W)
    (f := fun y : ℝ => Complex.exp (((1:ℝ):ℂ) * y * Complex.I)) hl.meas.aemeasurable (by fun_prop),
    ← charFun_apply_real, hl.law, charFun_gaussianReal, form_eq hY hS]
  congr 1
  have h0 : 0 ≤ x.ofLp ⬝ᵥ S *ᵥ x.ofLp := by
    have := (family_pos hY hS).dotProduct_mulVec_nonneg x.ofLp
    rwa [star_trivial] at this
  rw [Real.coe_toNNReal _ h0]
  simp

/-- Slepian's inequality for linear functionals of the path. -/
theorem family_slepian {Z : ι → Path → ℝ} (hY : ∀ i, Lin (Y i)) (hZ : ∀ i, Lin (Z i))
    (hd : ∀ i, ∫ W, Y i W * Y i W ∂wiener = ∫ W, Z i W * Z i W ∂wiener)
    (hle : ∀ i j, ∫ W, Y i W * Y j W ∂wiener ≤ ∫ W, Z i W * Z j W ∂wiener) :
    wiener {W | ∀ i, 0 < Y i W} ≤ wiener {W | ∀ i, 0 ≤ Z i W} := by
  let S : Matrix ι ι ℝ := fun i j => ∫ W, Y i W * Y j W ∂wiener
  let T : Matrix ι ι ℝ := fun i j => ∫ W, Z i W * Z j W ∂wiener
  have h := slepian (S := S) (T := T) (family_pos hY fun _ _ => rfl) (family_pos hZ fun _ _ => rfl)
    hd hle
  have hc : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ k, 0 ≤ x k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have hm {Y : ι → Path → ℝ} (hY : ∀ i, Lin (Y i)) :
      Measurable fun W => (toLp 2 fun i => Y i W : EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => (hY i).meas)
  rw [← family_law hY fun _ _ => rfl, ← family_law hZ fun _ _ => rfl,
    Measure.map_apply (hm hY) pos_meas, Measure.map_apply (hm hZ) hc] at h
  exact h

end family

end OracleCount.BrownianRange
