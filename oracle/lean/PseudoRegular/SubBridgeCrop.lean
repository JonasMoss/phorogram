module

public import PseudoRegular.SubBridgeInterior
public import PseudoRegular.SubBridge
public import PseudoRegular.RobustBound
public import PseudoRegular.TrialAmplify
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

open Real
local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {ι : Type*}

def cropRows (l : ι → I) (d : ℝ) (x : ι → Path) : ι → Path :=
  fun i => ⟨fun u => (√d)⁻¹ * x i (projIcc 0 1 zero_le_one ((l i).val+d*u.val)), by fun_prop⟩

theorem cropRows_meas (l : ι → I) (d : ℝ) : Measurable (cropRows l d) := by
  refine Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  exact (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))).const_mul _

def cropEnds (l r : I) (a b d : ℝ) (x : Path) : ℝ × ℝ :=
  ((√d)⁻¹ * bridgeLevel a b x l, (√d)⁻¹ * bridgeLevel a b x r)

theorem cropEnds_meas (l r : I) (a b d : ℝ) : Measurable (cropEnds l r a b d) :=
  ((bridgeLevel_meas a b l).const_mul _).prodMk ((bridgeLevel_meas a b r).const_mul _)

/-- The normalized values of a pinned path at the new endpoints
are independent of its centered, normalized bridge in between. -/
theorem crop_joint (h : IsBrownianReal W P) (l r : I) (a b : ℝ)
    {d : ℝ} (hd : 0 < d) (hr : r.val = l.val + d) :
    (P.map (windowMk h 0 1)).map (fun x => (cropEnds l r a b d x, subBridge l d x)) =
      ((P.map (windowMk h 0 1)).map (cropEnds l r a b d)).prod
        ((P.map (windowMk h 0 1)).map unitBridge) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let μ := P.map (windowMk h 0 1)
  let Q := μ.map unitBridge
  let f := endpointData (fun _ : Unit => l) (fun _ => r)
  let g := fun p : (ℝ × ℝ) × (Unit → ℝ × ℝ) =>
    ((√d)⁻¹ * ((p.2 ()).1 - l.val*p.1.2 + (1-l.val)*a + l.val*b),
     (√d)⁻¹ * ((p.2 ()).2 - r.val*p.1.2 + (1-r.val)*a + r.val*b))
  let T := fun x => (f x,fun _ : Unit => subBridge l d x)
  have ht : MeasurePreserving T μ ((μ.map f).prod (Measure.pi fun _ : Unit => Q)) :=
    ⟨(endpointData_meas _ _).prodMk (Measurable.of_eval fun _ => subBridge_meas _ _),
      subBridge_joint h _ _ hd (fun _ => hr) (by intros; simp_all)⟩
  have hg : Measurable g := by unfold g; fun_prop
  have he : MeasurePreserving g (μ.map f) (μ.map (cropEnds l r a b d)) :=
    ⟨hg,Measure.map_map hg (endpointData_meas _ _)⟩
  exact ((he.prod (measurePreserving_eval _ ())).comp ht).map_eq

variable {k : ℕ}

theorem crop_rows_joint [Fintype ι] (h : IsBrownianReal W P)
    (l r : ι → I) (a b : ι → ℝ) {d : ℝ} (hd : 0 < d)
    (hr : ∀ i, (r i).val = (l i).val + d) :
    (Measure.pi fun _ : ι => P.map (windowMk h 0 1)).map
      (fun x => ((fun i => cropEnds (l i) (r i) (a i) (b i) d (x i)),
        fun i => subBridge (l i) d (x i))) =
      ((Measure.pi fun _ : ι => P.map (windowMk h 0 1)).map
        (fun x i => cropEnds (l i) (r i) (a i) (b i) d (x i))).prod
        (Measure.pi fun _ : ι => (P.map (windowMk h 0 1)).map unitBridge) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let μ := P.map (windowMk h 0 1)
  let ν := fun i => μ.map (cropEnds (l i) (r i) (a i) (b i) d)
  let Q := μ.map unitBridge
  let T := fun i x => (cropEnds (l i) (r i) (a i) (b i) d x,subBridge (l i) d x)
  have ht (i) : MeasurePreserving (T i) μ ((ν i).prod Q) :=
    ⟨(cropEnds_meas _ _ _ _ _).prodMk (subBridge_meas _ _),
      crop_joint h _ _ _ _ hd (hr i)⟩
  have hp := measurePreserving_pi (fun _ : ι => μ) (fun i => (ν i).prod Q) ht
  have he := measurePreserving_arrowProdEquivProdArrow _ _ ι ν (fun _ => Q)
  have ha := measurePreserving_pi (fun _ : ι => μ) ν
    (f := fun i => cropEnds (l i) (r i) (a i) (b i) d)
    (fun _ => ⟨cropEnds_meas _ _ _ _ _,rfl⟩)
  rw [ha.map_eq]
  exact (he.comp hp).map_eq

theorem crop_rows_eq (l r : ChainRow k → I) (a b : ChainRow k → ℝ)
    {d : ℝ} (hd : 0 < d) (hr : ∀ i, (r i).val = (l i).val + d) (x : ChainPaths k) :
    cropRows l d (bridgePaths a b x) =
      pinnedPaths (fun i => (cropEnds (l i) (r i) (a i) (b i) d (x i)).1)
        (fun i => (cropEnds (l i) (r i) (a i) (b i) d (x i)).2)
        (fun i => subBridge (l i) d (x i)) := by
  ext i u
  have hm : (l i).val + d*u.val ≤ 1 := by
    linarith [mul_le_of_le_one_right hd.le u.property.2,(r i).property.2,hr i]
  let t : I := ⟨(l i).val+d*u.val,add_nonneg (l i).property.1 (mul_nonneg hd.le u.property.1),hm⟩
  have ht : t.val = (l i).val + d*u.val := rfl
  simp only [cropRows,ContinuousMap.coe_mk,← ht,projIcc_val]
  simp only [ContinuousMap.coe_mk,bridgePaths_apply,cropEnds,pinnedPaths,
    subBridge_apply _ (hr i) ht,bridgeLevel,unitBridge,ht,hr]
  ring

/-- Uniform success in any family of interior subwindows of the prescribed
width. The outer endpoints may have any fixed finite bound D. -/
theorem pinnedBound.crop (h : IsBrownianReal W P) {D η d δ L p : ℝ}
    (hf : pinnedBound ((P.map (windowMk h 0 1)).map unitBridge) k δ L p 0)
    (hp : 0 < p) (hD : 0 < D) (hη : 0 < η) (hd : 0 < d) :
    ∃ q : ℝ, 0 < q ∧ ∀ a b : ChainRow k → ℝ, (∀ i, |a i| ≤ D) → (∀ i, |b i| ≤ D) →
      ∀ l r : ChainRow k → I, (∀ i, η ≤ (l i).val) → (∀ i, (r i).val ≤ 1-η) →
      (∀ i, (r i).val = (l i).val + d) →
      q ≤ (Measure.pi fun _ : ChainRow k => (P.map (windowMk h 0 1)).map unitBridge).real
        {x | cropRows l d (pinnedPaths a b x) ∈ chainRobust k δ L 0} := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hsq := Real.sqrt_pos.mpr hd
  obtain ⟨q,hq,hw⟩ := interior_rows (ChainRow k) h hD hη hd hsq
  refine ⟨q*p,mul_pos hq hp,fun a b ha hb l r hl hr he => ?_⟩
  let μ := P.map (windowMk h 0 1)
  let Q := Measure.pi fun _ : ChainRow k => μ.map unitBridge
  let T := Measure.pi fun _ : ChainRow k => μ
  let F := fun x : ChainPaths k => fun i => cropEnds (l i) (r i) (a i) (b i) d (x i)
  let G := fun x : ChainPaths k => fun i => subBridge (l i) d (x i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (cropEnds_meas _ _ _ _ _).comp (measurable_pi_apply i)
  have hG : Measurable G := Measurable.of_eval fun i =>
    (subBridge_meas _ _).comp (measurable_pi_apply i)
  let E := {y : ChainRow k → ℝ × ℝ | ∀ i, |(y i).1| ≤ 1 ∧ |(y i).2| ≤ 1}
  have hE : MeasurableSet E := by
    simp only [E,ofPred_forall,ofPred_and]
    exact MeasurableSet.iInter fun _ =>
      (measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)
  have hprob : q ≤ (T.map F).real E := by
    rw [measureReal_def,Measure.map_apply hF hE]
    refine le_trans (hw a b ha hb l r hl hr he) (measureReal_mono ?_)
    intro x hx i
    have hi := hx i (mem_univ _)
    simp only [F,cropEnds,abs_mul,abs_inv,abs_of_pos hsq]
    exact ⟨(inv_mul_le_iff₀ hsq).mpr (by rw [mul_one];exact hi.1),
      (inv_mul_le_iff₀ hsq).mpr (by rw [mul_one]; exact hi.2)⟩
  let B := {w : (ChainRow k → ℝ × ℝ) × ChainPaths k |
    pinnedPaths (fun i => (w.1 i).1) (fun i => (w.1 i).2) w.2 ∈ chainRobust k δ L 0}
  have hB : MeasurableSet B := by
    let U := fun w : (ChainRow k → ℝ × ℝ) × ChainPaths k =>
      (((fun i => (w.1 i).1),(fun i => (w.1 i).2)),w.2)
    have hU : Continuous U := by unfold U; fun_prop
    exact (pinnedPaths_continuous.comp hU).measurable chainRobust_closed.measurableSet
  have h1 : q*p ≤ ((T.map F).prod Q).real B := by
    refine (mul_le_mul_of_nonneg_right hprob hp.le).trans (exterior_lower hE hB hp.le ?_)
    intro y hy
    exact hf (fun i => (y i).1) (fun i => (y i).2) (fun i => (hy i).1) (fun i => (hy i).2)
  have h2 : T.map (fun x => (F x,G x)) = (T.map F).prod Q := crop_rows_joint h l r a b hd he
  rw [← h2,measureReal_def,Measure.map_apply (hF.prodMk hG) hB] at h1
  have hm : Measurable (pinnedPaths a b) :=
    (pinnedPaths_continuous.comp ((continuous_const (y := (a,b))).prodMk continuous_id)).measurable
  have hu : Measurable (fun x : ChainPaths k => fun i => unitBridge (x i)) :=
    Measurable.of_eval fun i => unitBridge_meas.comp (measurable_pi_apply i)
  have h3 := Measure.pi_map_pi (μ := fun _ : ChainRow k => μ)
    (f := fun _ => unitBridge) (fun _ => unitBridge_meas.aemeasurable)
  change q*p ≤ Q.real _
  unfold Q
  have hm' : MeasurableSet {x | cropRows l d (pinnedPaths a b x) ∈ chainRobust k δ L 0} :=
    (cropRows_meas l d).comp hm chainRobust_closed.measurableSet
  rw [← h3,measureReal_def,Measure.map_apply hu hm']
  refine h1.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro x hx
  change cropRows l d (bridgePaths a b x) ∈ chainRobust k δ L 0
  rw [crop_rows_eq l r a b hd he]
  exact hx

/-- The left end and the width suffice to apply the interior estimate. -/
theorem pinnedBound.crop_left (h : IsBrownianReal W P) {D η d δ L p : ℝ}
    (hf : pinnedBound ((P.map (windowMk h 0 1)).map unitBridge) k δ L p 0)
    (hp : 0 < p) (hD : 0 < D) (hη : 0 < η) (hd : 0 < d) :
    ∃ q : ℝ, 0 < q ∧ ∀ a b : ChainRow k → ℝ, (∀ i, |a i| ≤ D) → (∀ i, |b i| ≤ D) →
      ∀ l : ChainRow k → I, (∀ i, η ≤ (l i).val ∧ (l i).val+d ≤ 1-η) →
      q ≤ (Measure.pi fun _ : ChainRow k => (P.map (windowMk h 0 1)).map unitBridge).real
        {x | cropRows l d (pinnedPaths a b x) ∈ chainRobust k δ L 0} := by
  obtain ⟨q,hq,hw⟩ := pinnedBound.crop h hf hp hD hη hd
  refine ⟨q,hq,fun a b ha hb l hl => ?_⟩
  let r : ChainRow k → I := fun i =>
    ⟨(l i).val + d, add_nonneg (l i).property.1 hd.le, (hl i).2.trans (sub_le_self _ hη.le)⟩
  exact hw a b ha hb l r (fun i => (hl i).1) (fun i => (hl i).2) (fun i => rfl)

end OracleCount.PseudoRegular
