module
public import GridCounts.StableCellMoment
public import GridCounts.StableCellSelect
import Mathlib.Tactic

/-! # Cells with many visits to a common height

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Test each possible starting site in the cell. All visits occur before
the right boundary, so the centered trace decides the entire event.
-/

open Real MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def cellDense (a D H : ℝ) (n P : ℕ) (W : ℝ → ℝ) :=
  ∃ i : ℕ, i < n ∧ P ≤ cellVisits (a+i*D) D H W (Icc 1 (n-1-i))

theorem cellDense_trace {a D H : ℝ} {n P : ℕ} (hD : 0 < D) (p : Path × Path) :
    cellDense a D H n P (slopeTrace a (a+n*D) p) ↔ cellDense a D H n P (linePath p) := by
  have h (k : ℕ) (hk : k ≤ n) :
      slopeTrace a (a+n*D) p (a+k*D) = linePath p (a+k*D) - linePath p a := by
    rw [slopeTrace,max_eq_right (le_add_of_nonneg_right (by positivity)),
      min_eq_right (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hD.le) _)]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  suffices cellVisits (a+i*D) D H (slopeTrace a (a+n*D) p) (Icc 1 (n-1-i)) =
      cellVisits (a+i*D) D H (linePath p) (Icc 1 (n-1-i)) by rw [this]
  unfold cellVisits
  refine congrArg card (filter_congr fun j hj => ?_)
  obtain ⟨_,hj⟩ := mem_Icc.mp hj
  rw [show a+i*D+j*D = a+((i+j:ℕ):ℝ)*D by push_cast; ring,
    h i hi.le,h (i+j) (by omega),sub_sub_sub_cancel_right]

theorem measurableSet_cellDense (a D H : ℝ) (n P : ℕ) :
    MeasurableSet {W | cellDense a D H n P W} := by
  unfold cellDense
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  change MeasurableSet ({_W : ℝ → ℝ | i < n} ∩
    {W | P ≤ cellVisits (a+i*D) D H W (Icc 1 (n-1-i))})
  refine (MeasurableSet.const _).inter (measurableSet_le measurable_const ?_)
  simp only [cellVisits,card_filter]
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (by fun_prop) measurable_const

theorem cellDense_small {D H r : ℝ} {n P J : ℕ} (hD : 0 < D) (hH : 0 < H) (hr : 0 ≤ r)
    (hsmall : r*(8*H*√n) ≤ √D) (hp : 2*n ≤ (1/8:ℝ)^(2*J+2)*(1+r)^P) (a : ℝ) :
    let L := n*D
    cellSmall a L J (fun i => {W | cellDense (a+i*L) D H n P W}) := by
  intro L
  refine ⟨fun _ => measurableSet_cellDense _ _ _ _ _,fun k => ?_⟩
  let b := a+k*L
  let I (i : ℕ) := Icc 1 (n-1-i)
  let E (i : ℕ) := {p | P ≤ cellVisits (b+i*D) D H (linePath p) (I i)}
  have hcov : cellEvent a L (fun i => {W | cellDense (a+i*L) D H n P W}) k ⊆
      ⋃ i ∈ range n, E i := by
    intro p h
    change cellDense b D H n P (slopeTrace b (a+((k:ℝ)+1)*L) p) at h
    rw [show a+((k:ℝ)+1)*L = b+n*D by unfold b L; ring,cellDense_trace hD] at h
    obtain ⟨i,hi,h⟩ := h
    exact Set.mem_biUnion (mem_range.mpr hi) h
  have hE (i : ℕ) (_ : i ∈ range n) : (1+r)^P * lineLaw.real (E i) ≤ 2 := by
    obtain ⟨hi,hv⟩ := cellVisits_moment hD hH hr hsmall (b+i*D) (I i) (by
      intro j hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      omega)
    refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ => by positivity) hi ((1+r)^P)).trans hv)
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
    exact fun p h => pow_le_pow_right₀ (le_add_of_nonneg_right hr) h
  refine ((measureReal_mono hcov (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+r)^P)
  rw [mul_sum,mul_comm ((1+r)^P)]
  refine (sum_le_sum hE).trans (le_trans ?_ hp)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

end OracleCount.GridCone
