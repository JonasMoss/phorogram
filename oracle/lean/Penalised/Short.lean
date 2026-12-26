module
public import Penalised.Mean
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

abbrev Short := C(Set.Icc (0:ℝ) 1, ℝ)

def short (W : Path) : Short := ⟨fun x => W x, by fun_prop⟩

def backwards (t : ℝ) (W : Path) : Short := ⟨fun x => W (t-x)-W t, by fun_prop⟩

def forwards (t : ℝ) (W : Path) : Short := ⟨fun x => W (t+x)-W t, by fun_prop⟩

theorem short_measurable : Measurable short :=
  ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval x.val

theorem backwards_measurable (t : ℝ) : Measurable (backwards t) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval (t-x.val)).sub (ContinuousMap.measurable_eval t)

theorem forwards_measurable (t : ℝ) : Measurable (forwards t) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval (t+x.val)).sub (ContinuousMap.measurable_eval t)

end OracleCount.Penalised.Local
