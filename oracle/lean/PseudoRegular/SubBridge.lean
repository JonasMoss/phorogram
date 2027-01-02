module

public import PseudoRegular.BridgeWindowExterior
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

open scoped Real
local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {ι : Type*}

/-- Normalize the residual after subtracting the chord on a child interval.
Projection makes the definition total, and is inert on valid intervals. -/
def subBridge (l : I) (d : ℝ) (x : Path) : Path :=
  ⟨fun u => (√d)⁻¹ * (x (projIcc 0 1 zero_le_one (l.val+d*u.val)) - x l -
      u.val * (x (projIcc 0 1 zero_le_one (l.val+d))-x l)), by fun_prop⟩

theorem subBridge_meas (l : I) (d : ℝ) : Measurable (subBridge l d) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  unfold subBridge
  simp only [ContinuousMap.coe_mk]
  exact (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).sub
    (((ContinuousMap.measurable_eval _).sub
      (ContinuousMap.measurable_eval _)).const_mul _)).const_mul _

theorem subBridge_apply (x : Path) {l r t u : I} {d : ℝ}
    (hr : r.val = l.val + d) (ht : t.val = l.val + d*u.val) :
    subBridge l d x u = (√d)⁻¹ * (x t - x l - u.val * (x r - x l)) := by
  simp only [subBridge,ContinuousMap.coe_mk,← ht,← hr,projIcc_val]

theorem subBridge_interpolation (x : Path) {l r t u : I} {d : ℝ} (hd : 0 < d)
    (hr : r.val = l.val + d) (ht : t.val = l.val + d*u.val) :
    x t = (1-u.val) * x l + u.val * x r + √d * subBridge l d x u := by
  rw [subBridge_apply x hr ht,mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr hd)]
  ring

def endpointData (l r : ι → I) (x : Path) : (ℝ × ℝ) × (ι → ℝ × ℝ) :=
  ((x 0,x 1),fun i => (x (l i),x (r i)))

theorem endpointData_meas (l r : ι → I) : Measurable (endpointData l r) :=
  ((ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_eval _)).prodMk
    (Measurable.of_eval fun _ =>
      (ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_eval _))

theorem subBridge_ae (h : IsBrownianReal W P) {l r : I} {d : ℝ}
    (hd : 0 < d) (hr : r.val = l.val + d) :
    ∀ᵐ ω ∂P, subBridge l d (windowMk h 0 1 ω) = bridgeWindow h l.val d ω := by
  filter_upwards [bridgeWindow_ae h l.val d,windowMk_ae h 0 1] with ω hw hh
  ext u
  have h1 : l.val + d*u.val ≤ 1 := by
    linarith [mul_le_of_le_one_right hd.le u.property.2, r.property.2]
  let t : I := ⟨l.val + d*u.val,add_nonneg l.property.1 (mul_nonneg hd.le u.property.1),h1⟩
  rw [subBridge_apply _ hr (show t.val = l.val + d*u.val from rfl),hw]
  simp only [hh,one_mul,zero_add,t,hr,sub_sub_sub_cancel_right]

variable [Fintype ι]

private theorem endpoint_indep (h : IsBrownianReal W P) (l r : ι → I) {d : ℝ}
    (hd : 0 < d) (hr : ∀ i, (r i).val = (l i).val + d)
    (hs : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    IndepFun (endpointData l r ∘ windowMk h 0 1) (fun ω i => bridgeWindow h (l i).val d ω) P := by
  let t : Bool ⊕ (ι × Bool) → ℝ :=
    Sum.elim (fun b => if b then 1 else 0)
      (fun p => if p.2 then (r p.1).val else (l p.1).val)
  let F := fun x : Bool ⊕ (ι × Bool) → ℝ =>
    ((x (.inl false),x (.inl true)),fun i => (x (.inr (i,false)),x (.inr (i,true))))
  have hm : Measurable F := by unfold F; fun_prop
  have he : ∀ i j, t j ≤ (l i).val ∨ (l i).val + d ≤ t j := by
    rintro i (b|⟨j,b⟩)
    · cases b
      · exact Or.inl (l i).property.1
      · exact Or.inr ((hr i).symm.le.trans (r i).property.2)
    rw [← hr i]
    have hi : ∀ k, (l k).val ≤ (r k).val := fun k => by linarith [hr k]
    by_cases h : i = j
    · subst j
      cases b <;> simp [t]
    rcases hs i j h with h1 | h2
    · right
      cases b
      · exact h1
      exact le_trans (show (r i).val ≤ (l j).val from h1) (hi j)
    left
    cases b
    · exact le_trans (hi j) (show (r j).val ≤ (l i).val from h2)
    exact h2
  have hi := bridgeWindow_exterior h (fun i => (l i).property.1) (fun _ => hd.le) he
  refine (hi.symm.comp hm measurable_id).congr ?_ EventuallyEq.rfl
  filter_upwards [windowMk_ae h 0 1,h.eval_zero_ae_eq_zero] with ω hw h0
  simp [F,t,endpointData,hw,h0]

/-- Revealing both endpoints of every child and the two outer endpoints
leaves independent, rescaled unit bridges. -/
theorem subBridge_joint (h : IsBrownianReal W P) (l r : ι → I) {d : ℝ}
    (hd : 0 < d) (hr : ∀ i, (r i).val = (l i).val + d)
    (hs : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (P.map (windowMk h 0 1)).map (fun x => (endpointData l r x, fun i => subBridge (l i) d x)) =
      ((P.map (windowMk h 0 1)).map (endpointData l r)).prod
        (Measure.pi fun _ : ι => (P.map (windowMk h 0 1)).map unitBridge) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hp : ∀ i j, i ≠ j → (l i).val + d ≤ (l j).val ∨ (l j).val + d ≤ (l i).val := by
    intro i j hij
    rw [← hr,← hr]
    exact hs i j hij
  have hg := bridgeWindow_product h (fun i => (l i).property.1) (fun _ => hd) hp
  have hb : P.map (brownianWindow W 0 1) = P.map (windowMk h 0 1) :=
    Measure.map_congr (brownianWindow_meas h 0 1).ae_eq_mk
  rw [hb] at hg
  have hm : Measurable (fun x i => subBridge (l i) d x) :=
    Measurable.of_eval fun _ => subBridge_meas _ _
  rw [Measure.map_map ((endpointData_meas _ _).prodMk hm) (windowMk_meas _ _ _),
    Measure.map_map (endpointData_meas _ _) (windowMk_meas _ _ _),← hg,
    ← (endpoint_indep h l r hd hr hs).map_prod_eq_prod_map_map
      ((endpointData_meas _ _).comp (windowMk_meas _ _ _)).aemeasurable
      (AEMeasurable.of_eval fun _ => (bridgeWindow_meas h _ _).aemeasurable)]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.mpr fun i => subBridge_ae h hd (hr i)] with ω hw
  exact Prod.ext rfl (funext hw)

/-- Product law for any finite number of independent rows. Use the first
factor as the exterior variable in the amplification argument. -/
theorem subBridge_rows (κ : Type*) [Fintype κ] (h : IsBrownianReal W P)
    (l r : ι → I) {d : ℝ} (hd : 0 < d) (hr : ∀ i, (r i).val = (l i).val + d)
    (hs : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (Measure.pi fun _ : κ => P.map (windowMk h 0 1)).map
      (fun x => ((fun j => endpointData l r (x j)),fun j i => subBridge (l i) d (x j))) =
      (Measure.pi fun _ : κ => (P.map (windowMk h 0 1)).map (endpointData l r)).prod
        (Measure.pi fun _ : κ =>
          Measure.pi fun _ : ι => (P.map (windowMk h 0 1)).map unitBridge) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let μ := P.map (windowMk h 0 1)
  let ν := μ.map (endpointData l r)
  let Q := Measure.pi fun _ : ι => μ.map unitBridge
  let T := fun x => (endpointData l r x,fun i => subBridge (l i) d x)
  have ht : MeasurePreserving T μ (ν.prod Q) :=
    ⟨(endpointData_meas l r).prodMk (Measurable.of_eval fun i => subBridge_meas _ _),
      subBridge_joint h l r hd hr hs⟩
  have hp := measurePreserving_pi (fun _ : κ => μ) (fun _ => ν.prod Q) (fun _ => ht)
  have he := measurePreserving_arrowProdEquivProdArrow _ _ κ (fun _ => ν) (fun _ => Q)
  exact (he.comp hp).map_eq

end OracleCount.PseudoRegular
