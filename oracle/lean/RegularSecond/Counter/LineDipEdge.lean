module

public import RegularSecond.Counter.LineDefs
public import RegularSecond.LineValues.Low

/-! # How the wave changes the risk on an arbitrary grid

An integration on each cell and summation by parts express the mixed
projection term as a sum over edges. The background may be constant at
infinity, as for a half-line density with a positive boundary value. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter.LineDip
open LineValues

variable {g g' r ψ φ : ℝ → ℝ} {h a R : ℝ} {N : ℕ}

private theorem cell_cross (hg : Continuous g) (hr : Continuous r) (hh : 0 < h) (j : ℤ) :
    (∫ x in cell h a j, g x * r x) - (∫ x in cell h a j, dev g h a x * dev r h a x) =
      mass g h a j * mass r h a j / h := by
  let u := mass g h a j / h
  let v := mass r h a j / h
  have eq : (∫ x in cell h a j, dev g h a x * dev r h a x) =
      ∫ x in cell h a j, (g x * r x - (v * g x + u * r x) + u*v) := by
    refine setIntegral_congr_fun (measurableSet_cell _ _ _) fun x hx => ?_
    rw [dev, dev, avg, avg, (bin_eq_iff hh).mpr hx]
    unfold u v; ring
  have i1 : IntegrableOn (fun x => g x * r x) (cell h a j) := cont_cell (hg.mul hr) j
  have i2 : IntegrableOn (fun x => v * g x) (cell h a j) := (cont_cell hg j).const_mul v
  have i3 : IntegrableOn (fun x => u * r x) (cell h a j) := (cont_cell hr j).const_mul u
  have i4 : IntegrableOn (fun x => v * g x + u * r x) (cell h a j) := i2.add i3
  have i5 : IntegrableOn (fun x => g x * r x - (v * g x + u * r x)) (cell h a j) := i1.sub i4
  rw [eq, integral_add i5 (integrableOn_const (volume_cell_ne_top j)),
    setIntegral_const_cell hh, integral_sub i1 i4, integral_add i2 i3,
    integral_const_mul, integral_const_mul]
  unfold u v mass; field_simp; ring

private theorem mixed (hg : Ev g) (hr : Continuous r) (hz : ∀ x, R < |x| → r x = 0)
    (hh : 0 < h) (a : ℝ) :
    bias (g + r) h a = bias g h a + bias r h a +
      2 * ((∫ x, g x * r x) - (∑' k, mass g h a k * mass r h a k) / h) := by
  have he := Ev.of_supp hr hz
  have i1 := hg.integrable hh a
  have i2 := he.integrable hh a
  have l1 : MemLp (dev g h a) 2 volume :=
    (memLp_two_iff_integrable_sq (measurable_dev hg.cont).aestronglyMeasurable).mpr i1
  have l2 : MemLp (dev r h a) 2 volume :=
    (memLp_two_iff_integrable_sq (measurable_dev hr).aestronglyMeasurable).mpr i2
  have i3 : Integrable fun x => dev g h a x * dev r h a x := l1.integrable_mul l2
  have i4 : Integrable fun x => g x * r x :=
    integrable_of_supp (R := R) (hg.cont.mul hr) fun x hx => by rw [hz x hx, mul_zero]
  have e : (∫ x, g x * r x) - (∫ x, dev g h a x * dev r h a x) =
      (∑' k, mass g h a k * mass r h a k) / h := by
    rw [← ((hasSum_cells (a := a) hh i4).sub (hasSum_cells (a := a) hh i3)).tsum_eq, ← tsum_div_const]
    exact tsum_congr fun j => cell_cross hg.cont hr hh j
  have i5 : Integrable fun x => dev g h a x ^ 2 + dev r h a x ^ 2 := i1.add i2
  have eq : bias (g + r) h a = ∫ x, (dev g h a x ^ 2 + dev r h a x ^ 2 +
      2 * (dev g h a x * dev r h a x)) := by
    change (∫ x, dev (fun y => g y + r y) h a x ^ 2) = _
    congr 1; ext x
    rw [dev_add hg.cont hr]; ring
  rw [eq, integral_add i5 (i3.const_mul _), integral_add i1 i2, integral_const_mul, ← e]
  change _ = (∫ x, dev g h a x ^ 2) + (∫ x, dev r h a x ^ 2) + _
  ring

def projEdge (g φ : ℝ → ℝ) (h a : ℝ) : ℝ :=
  (∑' j : ℤ, (mass g h a (j-1) - mass g h a j) * φ (a + j * h)) / h

theorem edge_expansion (hg : Ev g) (hr : Continuous r)
    (hφ : ∀ x, HasDerivAt φ (r x) x) (hz : ∀ x, R < |x| → φ x = 0)
    (hrz : ∀ x, R < |x| → r x = 0) (hh : 0 < h) (a : ℝ) :
    bias (g + r) h a = bias g h a + bias r h a +
      2 * ((∫ x, g x * r x) - projEdge g φ h a) := by
  let t (j : ℤ) := φ (a + j * h)
  let M := mass g h a
  have sm (u : ℤ → ℝ) : Summable fun j => u j * t j :=
    summable_of_hasFiniteSupport ((edges_finite hh a hz).subset fun _ hne => right_ne_zero_of_mul hne)
  let y (j : ℤ) := M (j-1) * t j
  have s1 : Summable fun k => M k * t (k+1) := by
    have : Summable y := sm fun j => M (j-1)
    simpa [y, Function.comp_def] using (Equiv.addRight (1:ℤ)).summable_iff.mpr this
  have e1 : (∑' k : ℤ, M k * t (k+1)) = ∑' j : ℤ, M (j-1) * t j := by
    simpa [y] using (Equiv.addRight (1:ℤ)).tsum_eq y
  have e2 (k : ℤ) : mass r h a k = t (k+1) - t k := by
    rw [mass, cell, ← intervalIntegral.integral_of_le (by nlinarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x) (hr.intervalIntegrable _ _)]
    unfold t; push_cast; rfl
  have he : (∑' k, M k * mass r h a k) = ∑' j : ℤ, (M (j-1) - M j) * t j := by
    simp_rw [e2, mul_sub, sub_mul]
    rw [s1.tsum_sub (sm M), e1, (sm _).tsum_sub (sm M)]
  rw [mixed hg hr hrz hh, he]; rfl

end OracleCount.RegularSecond.Counter.LineDip
