module

public import Penalised.BrownianPeak
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Joint measurability of the local cost and risk profiles.
The minimum is a pointwise infimum over all admissible lists. Its strict
sublevels are open, without having to select a minimising list measurably. -/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem continuous_total (l : List Bin) :
    Continuous (fun z : (ℝ × ℝ × ℝ) × Path =>
      total (cost z.2 z.1.1 z.1.2.1 z.1.2.2) l) := by
  induction l with
  | nil => simp [total]; exact continuous_const
  | cons e l ih =>
    have hi : Continuous (fun z : (ℝ × ℝ × ℝ) × Path => ∫ x in e.1..e.2, z.2 x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : (ℝ × ℝ × ℝ) × Path) x => z.2 x)
        (by unfold Function.uncurry; fun_prop) _ _
    refine Continuous.add ?_ ih
    unfold cost cross noise bias
    fun_prop

theorem value_joint_measurable (n : ℕ) :
    Measurable (fun z : (ℝ × ℝ × ℝ) × Path => value z.1.1 z.1.2.1 z.1.2.2 n z.2) := by
  apply measurable_of_Iio
  intro a
  have he : (fun z : (ℝ × ℝ × ℝ) × Path => value z.1.1 z.1.2.1 z.1.2.2 n z.2) ⁻¹' Iio a =
      ⋃ l : {k // Tiles 0 n k}, {z : (ℝ × ℝ × ℝ) × Path |
        total (cost z.2 z.1.1 z.1.2.1 z.1.2.2) l.val < a} := by
    ext z
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨l,hl,he⟩ := attained z.1.1 z.1.2.1 z.1.2.2 n z.2
      exact ⟨⟨l,hl⟩,he.symm.trans_lt h⟩
    · rintro ⟨l,h⟩
      exact (value_le _ _ _ z.2 l.property).trans_lt h
  rw [he]
  exact (isOpen_iUnion fun (l : {k // Tiles 0 n k}) => isOpen_lt (continuous_total l.val) continuous_const).measurableSet

theorem mean_joint_measurable (n : ℕ) :
    Measurable (fun z : ℝ × ℝ × ℝ => mean z.1 z.2.1 z.2.2 n) :=
  ((value_joint_measurable n).stronglyMeasurable.integral_prod_right' (ν := wiener)).measurable

theorem H_joint_measurable : Measurable (fun z : ℝ × ℝ × ℝ => H z.1 z.2.1 z.2.2) := by
  simp only [H, sInf_image']
  apply Measurable.iInf
  intro n
  exact (mean_joint_measurable n.val).div_const _

theorem H_measurable (p q : ℝ) : Measurable (fun θ : ℝ => H θ p q) :=
  by simpa only [Function.comp_def] using H_joint_measurable.comp (show Measurable (fun θ : ℝ => (θ,p,q)) by fun_prop)

theorem lossConstant_joint_measurable :
    Measurable (fun z : ℝ × Set.Ici (0:ℝ) => lossConstant z.1 z.2) := by
  let q := fun n : ℕ => (1:ℝ)/(n+1)
  have hq : Tendsto q atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (show q n ≠ 0 by unfold q; positivity)⟩
  have hm (t : ℝ) : Measurable (fun z : ℝ × Set.Ici (0:ℝ) => H z.1 z.2 t) :=
    by simpa only [Function.comp_def] using H_joint_measurable.comp (show Measurable (fun z : ℝ × Set.Ici (0:ℝ) =>
      (z.1,(z.2:ℝ),t)) by fun_prop)
  apply measurable_of_tendsto_metrizable
    (f := fun n (z : ℝ × Set.Ici (0:ℝ)) => (H z.1 z.2 (q n) - H z.1 z.2 0) / q n)
    (fun n => ((hm (q n)).sub (hm 0)).div_const _)
  exact tendsto_pi_nhds.mpr fun z =>
    (zero_slope.mp (brownian_deriv z.1 (p := z.2) z.2.property).2).comp hq

theorem lossConstant_measurable (p : ℝ) (hp : 0 ≤ p) :
    Measurable (fun θ => lossConstant θ p) :=
  by simpa only [Function.comp_def] using lossConstant_joint_measurable.comp (show Measurable (fun θ : ℝ => (θ, (⟨p,hp⟩ : Set.Ici (0:ℝ)))) by fun_prop)

end OracleCount.Penalised.Local
