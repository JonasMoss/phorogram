module
public import Penalised.FastScanMinimum
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Independence of a Wiener segment from the stopped past and future
increments. Recovering the uncentred exterior also uses the terminal
increment of the segment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanOutside
open MeasureTheory ProbabilityTheory Filter Set Real
open ScanGaussian ScanUnique ScanExtend OracleCount.Penalised.Local

variable {o T t : ℝ}

def outside (o T : ℝ) (W : Path) := (pastPath o W, advance (o+T) W)

def core (o T : ℝ) (W : Path) := ScanExtend.restrict T (advance o W)

theorem outside_meas (o T : ℝ) : Measurable (outside o T) :=
  (pastPath_meas o).prodMk (advance_meas (o+T))

theorem core_meas (o T : ℝ) : Measurable (core o T) :=
  (restrict_meas T).comp (advance_meas o)

theorem advance_add (o : ℝ) (ht : 0 ≤ T) (W : Path) :
    advance T (advance o W) = advance (o+T) W := by
  ext t
  simp only [advance,ContinuousMap.coe_mk,max_eq_left ht,
    max_eq_left (add_nonneg ht (le_max_right t 0)),add_assoc]
  ring

theorem start_split (ho : 0 ≤ o) :
    MeasurePreserving (fun W => (pastPath o W,advance o W)) wiener
      ((wiener.map (pastPath o)).prod wiener) :=
  ⟨(pastPath_meas o).prodMk (advance_meas o),(pastPath_future ho).map_eq⟩

theorem end_split (ht : 0 ≤ T) :
    MeasurePreserving (fun W => (advance T W,ScanExtend.restrict T W)) wiener
      (wiener.prod (wiener.map (ScanExtend.restrict T))) := by
  have h : MeasurePreserving (ScanExtend.restrict T) (wiener.map (pastPath T))
      (wiener.map (ScanExtend.restrict T)) := by
    refine ⟨restrict_meas T,?_⟩
    rw [Measure.map_map (restrict_meas T) (pastPath_meas T)]
    apply congrArg (Measure.map · wiener)
    ext W t
    exact pastPath_eq W t.property
  have he : (fun W => (advance T W,ScanExtend.restrict T W)) =
      Prod.map id (ScanExtend.restrict T) ∘ Prod.swap ∘
        (fun W => (pastPath T W,advance T W)) := by
    funext W
    refine Prod.ext rfl ?_
    ext t
    exact (pastPath_eq W t.property).symm
  rw [he]
  exact ((MeasurePreserving.id wiener).prod h).comp
    (Measure.measurePreserving_swap.comp (start_split ht))

theorem split (ho : 0 ≤ o) (ht : 0 < T) :
    MeasurePreserving (fun W => (outside o T W,core o T W)) wiener
      (((wiener.map (pastPath o)).prod wiener).prod (wiener.map (ScanExtend.restrict T))) := by
  have h₁ := start_split ho
  have h₂ := (MeasurePreserving.id (wiener.map (pastPath o))).prod (end_split ht.le)
  have h₃ := MeasurePreserving.symm _ (measurePreserving_prodAssoc
    (wiener.map (pastPath o)) wiener (wiener.map (ScanExtend.restrict T)))
  have he : (fun W => (outside o T W,core o T W)) =
      fun W => ((pastPath o W,advance T (advance o W)),ScanExtend.restrict T (advance o W)) := by
    funext W
    simp only [outside,core,advance_add _ ht.le]
  rw [he]
  exact h₃.comp (h₂.comp h₁)

/-- The scalar coordinate of the input is W(o+T)-W(o). -/
def recover (o T t : ℝ) (p : (Path × Path) × ℝ) :=
  if t ≤ o then p.1.1 t else p.1.1 o + p.2 + p.1.2 (t-(o+T))

theorem recover_meas (o T t : ℝ) : Measurable (recover o T t) := by
  unfold recover
  by_cases h : t ≤ o
  · simp only [ite_eq_left h]
    fun_prop
  simp only [ite_eq_right h]
  fun_prop

theorem recover_eq (ho : 0 ≤ o) (ht : 0 ≤ t) (he : t ≤ o ∨ o+T ≤ t) (W : Path) :
    recover o T t (outside o T W,W (o+T) - W o) = W t := by
  unfold recover outside
  by_cases h : t ≤ o
  · exact (ite_eq_left h).trans (pastPath_eq W ⟨ht,h⟩)
  rw [ite_eq_right h,pastPath_eq W ⟨ho,le_rfl⟩]
  simp only [advance,ContinuousMap.coe_mk,max_eq_left (sub_nonneg.mpr (he.resolve_left h)),
    add_sub_cancel]

theorem recover_mark (ho : 0 ≤ o) (hT : 0 < T) (ht : 0 ≤ t) (he : t ≤ o ∨ o+T ≤ t)
    (W : Path) :
    recover o T t (outside o T W,(ScanArgmin.mark hT (core o T W)).1) = W t := by
  have hx : (ScanArgmin.mark hT (core o T W)).1 = W (o+T) - W o := by
    change advance o W T = _
    simp only [advance,ContinuousMap.coe_mk,max_eq_left hT.le]
  rw [hx,recover_eq ho ht he]

end OracleCount.Penalised.Extreme.Fast.ScanOutside
