module
public import Penalised.FastScanSlice
public import Penalised.FastScanQuant
import Mathlib.Tactic

/-! Exact strict-left counts on a window, invariance at all exterior
thresholds, and decomposition of the iid law by label slices. -/

open MeasureTheory Set
open scoped Function
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCount
open ScanSlice ScanQuant GeneralPilot HaarRisk

variable {n : ℕ} {A : Finset (Fin n)} {f : ℝ → ℝ} {x y z p : ℝ}
  {X : Outside A} {U V : Fin A.card → ℝ}

def Y (A : Finset (Fin n)) (f : ℝ → ℝ) (y p : ℝ) :=
  join A (quant f y p)

theorem count_eq (hf : H1Density f) (hy : 0 ≤ y) (hz : z ≤ 1) (hp : 0 < p)
    (hA : 0 < A.card) (hX : ∀ i, X i ∉ Ico y z) (hU : ∀ j, 0 ≤ U j)
    (hx : x ∈ Icc y z) :
    (n : ℝ) * (leftCDF (Y A f y p X U) x - leftCDF (Y A f y p X U) y) =
      (A.card : ℝ) * leftCDF U ((prim (ext f) x - prim (ext f) y) / p) := by
  have hn : 0 < n := hA.trans_le (by simpa using A.card_le_univ)
  rw [← sampleMass_eq _ hx.1, sampleMass, leftCDF,
      mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0),
      mul_div_cancel₀ _ (by positivity : (A.card : ℝ) ≠ 0)]
  let g (i : Fin n) : ℝ := if y ≤ Y A f y p X U i ∧ Y A f y p X U i < x then 1 else 0
  have hout (i : Fin n) (_ : i ∈ Finset.univ) (hi : i ∉ A) : g i = 0 := by
    have he : Y A f y p X U i = X ⟨i,hi⟩ := join_outside A _ X U ⟨i,hi⟩
    apply ite_eq_right
    rw [he]
    exact fun h => hX ⟨i,hi⟩ ⟨h.1,h.2.trans_le hx.2⟩
  rw [← Finset.sum_subset (Finset.subset_univ A) hout, ← Finset.sum_attach]
  rw [← (index A).sum_comp (fun j =>
    if U j < (prim (ext f) x - prim (ext f) y) / p then (1:ℝ) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy' : y ≤ quant f y p (U (index A i)) := by
    apply not_lt.mp
    rw [quant_lt hf hy hz hp (hU _) (left_mem_Icc.mpr (hx.1.trans hx.2)), sub_self, zero_div]
    exact not_lt.mpr (hU _)
  simp only [g, Y, join_inside, hy', true_and, quant_lt hf hy hz hp (hU _) hx]

/-- Once all new coordinates are in the tile, the exterior empirical CDF
depends only on the outside coordinates and the number of new points. -/
theorem outside_eq (hf : H1Density f) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1)
    (hp : 0 < p) (he : p = prim (ext f) z - prim (ext f) y)
    (X : Outside A) (hU : ∀ j, U j ∈ Ico 0 1) (hV : ∀ j, V j ∈ Ico 0 1)
    (hx : x ≤ y ∨ z ≤ x) :
    leftCDF (Y A f y p X U) x = leftCDF (Y A f y p X V) x := by
  unfold leftCDF
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · have hu := quant_mem hf hy hyz hz hp he (hU (index A ⟨i,hi⟩))
    have hv := quant_mem hf hy hyz hz hp he (hV (index A ⟨i,hi⟩))
    simp only [Y, join, dite_eq_left hi]
    rcases hx with h | h
    · simp [not_lt.mpr (h.trans hu.1), not_lt.mpr (h.trans hv.1)]
    · simp [hu.2.trans_le h,hv.2.trans_le h]
  · simp only [Y, join, dite_eq_right hi]

variable {S : Set ℝ}

theorem slice_disjoint (S : Set ℝ) (n : ℕ) :
    Pairwise (Disjoint on (slice (n := n) S)) := by
  intro A B h
  refine Set.disjoint_left.mpr fun v ha hb => h (Finset.ext fun i => ?_)
  exact ((mem_slice.mp ha) i).symm.trans ((mem_slice.mp hb) i)

theorem slice_cover (S : Set ℝ) (n : ℕ) :
    (⋃ A : Finset (Fin n), slice S A) = univ := by
  classical
  refine eq_univ_of_forall fun v => mem_iUnion.mpr
    ⟨Finset.univ.filter (fun i => v i ∈ S), mem_slice.mpr fun i => ?_⟩
  simp

theorem sum_restrict (P : Measure (Fin n → ℝ)) (hS : MeasurableSet S) :
    (∑ A : Finset (Fin n), P.restrict (slice S A)) = P := by
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion (slice_disjoint S n)
    (slice_meas hS), slice_cover, Measure.restrict_univ]

theorem sum_slices (μ : Measure ℝ) (n : ℕ) (hS : MeasurableSet S) :
    (∑ A : Finset (Fin n), (iidLaw μ n).restrict (slice S A)) = iidLaw μ n :=
  sum_restrict _ hS

end OracleCount.Penalised.Extreme.Fast.ScanCount
