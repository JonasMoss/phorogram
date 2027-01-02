module
public import GridCounts.StableTollCommonGap
import Mathlib.Tactic

/-! # Clipped savings versus the cost of imposing any knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the optimum through those knots. An affine comparison bounds
its excess at zero without any restriction on its count.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {A : Finset ℝ} {p q H : ℝ}

/-- Twice the excess at v and a second difference in prices bound the
unpriced excess. No optimality at v is needed for the competing route. -/
theorem Route.toll_meter_double (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hy : Route S l r y m) (v : ℝ) :
    let G := fun z => tollMeter S l W x j z r
    let Y := fun z => tollMeter S l W y m z r
    Y 0 ≤ 2*Y v + (G (2*v)-2*G v) := by
  have hn := hy.toll_meter_mono hs W (2*v)
    (show UsesSite y m l from ⟨0,Nat.zero_le _,hy.left⟩)
    (show UsesSite y m r from ⟨m,le_rfl,hy.right⟩) ((hy.site le_rfl).2.1.trans_eq hy.right)
  rw [hy.toll_meter_start,hy.toll_meter_end,fee_path_price] at hn
  dsimp only
  rw [hy.toll_meter_end,hy.toll_meter_end,hx.toll_meter_end,hx.toll_meter_end,
    fee_path_price _ _ v y,fee_path_price _ _ (2*v) x,fee_path_price _ _ v x,
    hx.optimum_cost hs ox]
  linarith only [hn]

def tollThrough (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (v : ℝ) (A : Finset ℝ) :=
  ∑ p ∈ A, pinToll S l p (pinNext A r p) (fee W id v)

theorem Route.toll_through (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ha : viaSites A x j) (W : ℝ → ℝ) (v : ℝ) :
    ∃ y m, Route S l r y m ∧ viaSites A y m ∧
      pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) x 0 j ∧
      tollMeter S l W y m v r = tollThrough S l r W v A := by
  have ha' (z) (hz : z ∈ A) : z ∈ S ∩ Icc l r := by
    obtain ⟨i,hi,rfl⟩ := ha z hz
    exact hx.site hi
  have hmin := viaSites_min (hx.left ▸ hx.mem _ (Nat.zero_le _)) (hx.right ▸ hx.mem _ le_rfl)
    ((hx.site le_rfl).2.1.trans_eq hx.right) hs ha' (fee W id v)
  obtain ⟨y,m,hy,hb,he⟩ := mem_routeCosts.mp hmin.1
  refine ⟨y,m,hy,hb,he.trans_le (hmin.2
    (mem_routeCosts.mpr ⟨x,j,hx,ha,rfl⟩)),?_⟩
  rw [hy.toll_meter_end,he,tollThrough,add_sub_cancel_left]

theorem visitTurnCover.clip {D e : ℝ} (hc : visitTurnCover S l r 0 s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 ≤ γ) (hD : 0 ≤ D)
    (hx : Route S l r x j) (ox : BestPath S (fee W id 0) x j)
    (h : ∀ ⦃y m⦄, Route S l r y m →
      pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) x 0 j →
      (N.card:ℝ) + (badTriple W s R x j).card + (badTriple W s R y m).card ≤ e)
    (hl : l ∈ A) (ha : viaSites A x j) :
    let G := tollMeter S l W x j
    tollClip A r (D*γ) (G v) ≤ 2*e*|v| + D*(G (2*v) r-2*G v r) +
      (2*D+1)*tollThrough S l r W v A := by
  obtain ⟨y,m,hy,hb,hle,he⟩ := hx.toll_through hs ha W v
  have hu := hc.common_sum hs hg hD hx ox hy hl ha hb v
  have hd := hx.toll_meter_double hs ox hy v
  dsimp only at hu hd ⊢
  rw [← he]
  linarith only [hu,mul_le_mul_of_nonneg_left hd hD,
    mul_le_mul_of_nonneg_right (h hy hle) (abs_nonneg v)]

end OracleCount.GridCone
