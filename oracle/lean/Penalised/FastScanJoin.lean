module
public import Penalised.FastScanFDD
public import Penalised.FastScanTrim
public import Penalised.FastScanMesh
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Reconstruct a path with minimum m at time z from two independent
radial bridges. All physical times in this module are relative to the
beginning of the interval. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanJoin
open MeasureTheory ProbabilityTheory Set Real Filter ScanBessel ScanRadial
open ScanPin (bridges Pair)
open ScanRefresh ScanFDD ScanPassage ScanTrim ScanEntrance OracleCount.Penalised.Local

def axis (a : ℝ) : Triple := (a,0,0)

theorem norm_axis {a : ℝ} (ha : 0 ≤ a) : radius (axis a) = a := by
  simp [axis,radius,ScanRadial.sq,sqrt_sq ha]

def path (T a b m z : ℝ) (X : Pair) : Local.Path :=
  ⟨fun t => m + bridges z 1 z (T-z) (axis (a-m),axis (b-m)) X t,by fun_prop⟩

variable {T a b m z t : ℝ}

theorem left (T a b m : ℝ) (X : Pair) (ht : t ≤ z) :
    path T a b m z X t = m + pinned z (axis (a-m)) X.1 (z-t) := by
  simp only [path,ContinuousMap.coe_mk,left_value X ht,one_mul]
  rfl

theorem right (T a b m : ℝ) (X : Pair) (ht : z ≤ t) :
    path T a b m z X t = m + pinned (T-z) (axis (b-m)) X.2 (t-z) := by
  simp only [path,ContinuousMap.coe_mk,right_value X ht,one_mul]
  rfl

theorem measurable_path {Ω : Type*} [MeasurableSpace Ω]
    {T a b m z : Ω → ℝ} {X : Ω → Pair}
    (ht : Measurable T) (ha : Measurable a) (hb : Measurable b)
    (hm : Measurable m) (hz : Measurable z) (hx : Measurable X) :
    Measurable (fun ω => path (T ω) (a ω) (b ω) (m ω) (z ω) (X ω)) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have e : (fun ω => path (T ω) (a ω) (b ω) (m ω) (z ω) (X ω) t) =
      fun ω => if t ≤ z ω then m ω + pinned (z ω) (axis (a ω-m ω)) (X ω).1 (z ω-t)
        else m ω + pinned (T ω-z ω) (axis (b ω-m ω)) (X ω).2 (t-z ω) := by
    ext ω
    split
    · exact left _ _ _ _ _ ‹_›
    · exact right _ _ _ _ _ (le_of_not_ge ‹_›)
  rw [e]
  refine Measurable.ite (measurableSet_le measurable_const hz) ?_ ?_
  all_goals
    unfold pinned radius ScanRadial.sq state ScanUnit.coord ScanBessel.incr axis
    fun_prop

theorem endpoints (hz : z ∈ Ioo 0 T) (ha : m < a) (hb : m < b) (X : Pair) :
    path T a b m z X 0 = a ∧ path T a b m z X T = b := by
  have he {u : ℝ} (hu : 0 < u) (x : ℝ) (hx : m < x) (Y : Paths) :
      pinned u (axis (x-m)) Y u = x-m := by
    exact (ScanPin.pinned hu (axis (x-m)) Y).trans (norm_axis (sub_nonneg.mpr hx.le))
  rw [left _ _ _ _ _ hz.1.le,right _ _ _ _ _ hz.2.le,sub_zero,
    he hz.1 a ha,he (sub_pos.mpr hz.2) b hb,add_sub_cancel,add_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem minimum (T a b m z : ℝ) (X : Pair) :
    path T a b m z X z = m ∧ ∀ t, m ≤ path T a b m z X t := by
  constructor
  · rw [left _ _ _ _ _ le_rfl,sub_self]
    simp [pinned,radius,ScanRadial.sq,state,ScanUnit.coord,ScanBessel.incr]
  intro t
  exact le_add_of_nonneg_right (ScanPin.nonneg z zero_le_one _ _ _)

/-- Move a physical-time test to outward time and height above m. -/
def move (forward : Bool) (m z : ℝ) (g : Test) : Test where
  time := if forward then g.time-z else z-g.time
  value := fun x => g.value (m+x)
  meas := g.meas.comp (measurable_const.add measurable_id)
  range := fun _ => g.range _

theorem observe_append (l r : List Test) (p : ℝ → ℝ) :
    observe (l++r) p = observe l p * observe r p := by
  induction l with
  | nil => simp [observe]
  | cons g l ih => simp [observe,ih,mul_assoc]

theorem observe_reverse (l : List Test) (p : ℝ → ℝ) :
    observe l.reverse p = observe l p := by
  induction l with
  | nil => simp
  | cons g l ih => simp [observe_append,observe,ih,mul_comm]

theorem before {l : List Test} (h : valid (l.map (move false m z)) z)
    (T a b : ℝ) (X : Pair) :
    observe l (path T a b m z X) =
      observe (l.map (move false m z)) (pinned z (axis (a-m)) X.1) := by
  have aux (l : List Test) (u : ℝ) (hl : valid (l.map (move false m z)) u) :
      observe l (path T a b m z X) =
      observe (l.map (move false m z)) (pinned z (axis (a-m)) X.1) := by
    induction l generalizing u with
    | nil => rfl
    | cons g l ih =>
      rw [List.map_cons,valid] at hl
      have ht : g.time < z := sub_pos.mp (show 0 < z-g.time from hl.1)
      rw [List.map_cons,observe,observe,ih _ hl.2.2,left _ _ _ _ _ ht.le]
      rfl
  exact aux _ _ h

theorem after {r : List Test} (h : valid (r.map (move true m z)) (T-z))
    (a b : ℝ) (X : Pair) :
    observe r (path T a b m z X) =
      observe (r.map (move true m z)) (pinned (T-z) (axis (b-m)) X.2) := by
  have aux (l : List Test) (u : ℝ) (hl : valid (l.map (move true m z)) u) :
      observe l (path T a b m z X) =
      observe (l.map (move true m z)) (pinned (T-z) (axis (b-m)) X.2) := by
    induction l generalizing u with
    | nil => rfl
    | cons g l ih =>
      rw [List.map_cons,valid] at hl
      have ht : z < g.time := sub_pos.mp (show 0 < g.time-z from hl.1)
      rw [List.map_cons,observe,observe,ih _ hl.2.2,right _ _ _ _ _ ht.le]
      rfl
  exact aux _ _ h


def density (T a b m z : ℝ) := 2*first z (a-m)*first (T-z) (b-m)

/-- Conditional on m and z in the reconstructed model. Multiplication
by the joint density removes the two terminal denominators. -/
theorem weighted_tests {l r : List Test} (hz : z ∈ Ioo 0 T)
    (ha : m < a) (hb : m < b)
    (hl : valid (l.map (move false m z)) z)
    (hr : valid (r.map (move true m z)) (T-z)) :
    density T a b m z *
      (∫ X, observe (l++r.reverse) (path T a b m z X) ∂pairLaw) =
      2 * mass (l.map (move false m z)) z (a-m) *
        mass (r.map (move true m z)) (T-z) (b-m) := by
  have ha' := sub_pos.mpr ha
  have hb' := sub_pos.mpr hb
  have ht := sub_pos.mpr hz.2
  have hv : 0 < radius (axis (a-m)) := by rwa [norm_axis ha'.le]
  have hw : 0 < radius (axis (b-m)) := by rwa [norm_axis hb'.le]
  simp_rw [observe_append,observe_reverse,before hl,after hr]
  unfold pairLaw density
  rw [integral_prod_mul
    (fun X => observe (l.map (move false m z)) (pinned z (axis (a-m)) X))
    (fun Y => observe (r.map (move true m z)) (pinned (T-z) (axis (b-m)) Y)),
    finite_law hz.1 hv hl,finite_law ht hw hr,norm_axis ha'.le,norm_axis hb'.le]
  have hp := first_positive hz.1 ha'
  have hq := first_positive ht hb'
  field_simp

end OracleCount.Penalised.Extreme.Fast.ScanJoin
