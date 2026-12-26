module
public import Penalised.ClockDrift
public import Penalised.SumMoment
import Mathlib.Tactic

/-! Integrate on disjoint cells, zero on gaps. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {k : ℕ} {a b : ℝ} {s t : Fin k → ℝ}

def piece (s t : Fin k → ℝ) (g : Fin k → ℝ → ℝ) (y : ℝ) :=
  ∑ i, (Ioc (s i) (t i)).indicator (g i) y

theorem piece_eq (h : DisjointIntervals a b s t) (g : Fin k → ℝ → ℝ)
    {y i} (hy : y ∈ Ioc (s i) (t i)) : piece s t g y = g i y := by
  rw [piece,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),indicator_of_mem hy]
  intro j _ hji
  apply indicator_of_notMem
  intro hj
  rcases h.sep hji with h'|h' <;> linarith [hy.1,hy.2,hj.1,hj.2]

theorem piece_zero (g : Fin k → ℝ → ℝ)
    {y} (hy : ¬∃ i, y ∈ Ioc (s i) (t i)) : piece s t g y = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hy ⟨i,h⟩) _

theorem piece_integral (h : DisjointIntervals a b s t) (g : Fin k → ℝ → ℝ)
    (hi : ∀ i, IntervalIntegrable (g i) volume (s i) (t i)) :
    IntegrableOn (piece s t g) (Ioc a b) ∧
    (∫ y in Ioc a b, piece s t g y) = ∑ i, ∫ y in s i..t i, g i y := by
  have he (i) : Integrable ((Ioc (s i) (t i)).indicator (g i)) volume :=
    ((hi i).1).integrable_indicator measurableSet_Ioc
  have hm (i) : Integrable ((Ioc (s i) (t i)).indicator (g i))
      (volume.restrict (Ioc a b)) := (he i).restrict
  refine ⟨integrable_finsetSum _ (fun i _ => hm i),?_⟩
  unfold piece
  rw [integral_finsetSum _ (fun i _ => hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc (h.left i) (h.right i)),
    intervalIntegral.integral_of_le (h.lt i).le]

theorem patch_sq_int {f : ℝ → ℝ} (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) (v : ℝ) : IntervalIntegrable (fun y => (deriv f y - v)^2) volume a b := by
  have sub : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hab,uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb
  rw [show (fun y => (deriv f y - v)^2) =
      (fun y => deriv f y ^ 2 - 2*v*deriv f y + v^2) by ext; ring]
  exact ((hf.sq.mono_set sub).sub
    ((hf.ac.intervalIntegrable_deriv.mono_set sub).const_mul _)).add intervalIntegrable_const

end OracleCount.Penalised.Local
