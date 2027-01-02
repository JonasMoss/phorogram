module
public import GridCounts.StableTollRatio
import Mathlib.Tactic

/-! # Monotonicity of price-normalized local savings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare a signed optimizer with the reference at the larger price
of the same sign. Optimality of the reference at zero gives the rest.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v h u M B ε q R η : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N n : ℕ} {I : Finset ℕ} {g : ℕ → ℝ}

theorem Route.toll_data_scale (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) (ha : a ≤ b) (hb : b ≤ j)
    {d w : ℝ} (hd : 0 < d) (hh : d ≤ h) (hv : h*w = d*v) :
    h*tollData S W x w a b ≤ d*tollData S W x v a b := by
  rcases ha.eq_or_lt with rfl|hab
  · rw [hx.toll_diag W v _ hb,hx.toll_diag W w _ hb,mul_zero,mul_zero]
  have hj := hab.le.trans hb
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site hj).2.1 (hx.site hb).2.2))
  obtain ⟨y,m,hl,hr,oy⟩ := finite_best_path (fee W id w)
    (hx.mem _ hj) (hx.mem _ hb) (hx.mono hj hb hab) hf
  have hy := oy.route hl hr
  have hc := (hy.minimum (P:=fun _ _ => True) trivial hf (fee W id v)).2
    (mem_routeCosts.mpr ⟨y,m,hy,trivial,rfl⟩)
  change segmentValue S (x a) (x b) _ ≤ pathCost _ y 0 m at hc
  have hshift (z : ℝ) :
      pathCost (fee W id z) x a b = pathCost (fee W id 0) x a b + ↑(b-a)*z := by
    simp only [pathCost,fee,add_zero,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
  have hzero := ox.segment hab.le hb y m hl hr oy.mem oy.inc
  rw [fee_path_price] at hc
  unfold tollData tollLocal
  rw [← hy.optimum_cost hf oy,hshift w,hshift v,fee_path_price]
  linarith only [mul_le_mul_of_nonneg_left hc hd.le,
    mul_le_mul_of_nonneg_left hzero (sub_nonneg.mpr hh),
    congrArg (fun z => (m:ℝ)*z) hv,congrArg (fun z => (↑(b-a):ℝ)*z) hv]

theorem Route.toll_average_scale (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) {d w : ℝ} (hd : 0 < d) (hh : d ≤ h)
    (hv : h*w = d*v) (N : ℕ) :
    h*tollAverage j N (tollData S W x w) N ≤ d*tollAverage j N (tollData S W x v) N := by
  unfold tollAverage tollWindows
  rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm h,mul_left_comm d]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  simp only [mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun a _ => hx.toll_data_scale hs ox
    (tollPad.mono j N (Nat.le_add_right a i)) (min_le_right ..) hd hh hv

def tollPairMean (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j N : ℕ) (v : ℝ) :=
  tollAverage j N (tollData S W x (-v)) N + tollAverage j N (tollData S W x v) N

theorem Route.toll_pair_mean_scale (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) {d : ℝ} (hd : 0 < d) (hh : d ≤ h)
    (hc : tollPairMean S W x j N (linePrice u h) ≤ h*ε*M*u) :
    tollPairMean S W x j N (linePrice u d) ≤ d*ε*M*u := by
  apply le_of_mul_le_mul_left _ (hd.trans_le hh)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc hd.le).trans_eq (by ring))
  unfold tollPairMean
  rw [mul_add,mul_add]
  exact add_le_add (hx.toll_average_scale hs ox hd hh (by unfold linePrice; ring) N)
    (hx.toll_average_scale hs ox hd hh (by unfold linePrice; ring) N)

end OracleCount.GridCone
