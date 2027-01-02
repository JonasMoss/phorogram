module
public import GridCounts.StableTollBarrierRate
public import GridCounts.StableScaleWindow
import Mathlib.Tactic

/-! # Charging intervals between consecutive common knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count a marked site at most twice, including any marks at the
endpoints. Sum prefix increments over arbitrary sets of shared pins.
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

theorem pinNext_sum (G : ℝ → ℝ) (hl : l ∈ A) (ha : ∀ z ∈ A, l ≤ z ∧ z ≤ r) :
    ∑ z ∈ A, (G (pinNext A r z) - G z) = G r - G l := by
  induction A using Finset.induction_on_max generalizing r with
  | empty => simp at hl
  | insert b A hb ih =>
    have hnb : b ∉ A := fun h => (hb b h).false
    have hbr := (ha b (mem_insert_self ..)).2
    rw [sum_insert hnb,pinNext_last hb]
    have he := sum_congr (s₁:=A) (s₂:=A)
      (f:=fun z => G (pinNext (insert b A) r z)-G z)
      (g:=fun z => G (pinNext A b z)-G z) rfl
      (fun z h => by rw [pinNext_insert hb hbr h])
    rw [he]
    rcases mem_insert.mp hl with h|h
    · subst l
      have hA := eq_empty_of_forall_notMem (s:=A)
        (fun z hz => (hb z hz).not_ge (ha _ (mem_insert_of_mem hz)).1)
      simp [hA]
    rw [ih h (fun z hz => ⟨(ha _ (mem_insert_of_mem hz)).1,(hb z hz).le⟩)]
    ring

theorem pinNext_inside (A D : Finset ℝ) (r : ℝ) :
    ∑ z ∈ A, ((visitInside D z (pinNext A r z)).card:ℝ) ≤ 2*D.card := by
  let U := fun z => D.filter fun p => z < p ∧ p ≤ pinNext A r z
  let V := fun z => D.filter fun p => z = p
  have hd : (↑A : Set ℝ).PairwiseDisjoint U := by
    intro z hz w hw hn
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hp'
    rcases lt_or_gt_of_ne hn with h|h
    · exact h₃.not_ge (h₂.trans (pinNext_le (.inr ⟨hw,h⟩)))
    exact h₁.not_ge (h₄.trans (pinNext_le (.inr ⟨hz,h⟩)))
  have hd' : (↑A : Set ℝ).PairwiseDisjoint V := by
    intro z _ w _ hn
    exact disjoint_left.mpr fun p hp hp' =>
      hn ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)
  have hsum (Y : ℝ → Finset ℝ) (h : (↑A : Set ℝ).PairwiseDisjoint Y)
      (hs : ∀ z, Y z ⊆ D) : ∑ z ∈ A, ((Y z).card:ℝ) ≤ D.card := by
    rw [← Nat.cast_sum,← card_biUnion h]
    exact Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr fun z _ => hs z))
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hsum U hd (fun _ => filter_subset ..))
    (hsum V hd' (fun _ => filter_subset ..)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hs : visitInside D z (pinNext A r z) ⊆ U z ∪ V z := by
    intro p hp
    obtain ⟨hp,hl,hr⟩ := mem_filter.mp hp
    exact mem_union.mpr (hl.lt_or_eq.imp
      (fun h => mem_filter.mpr ⟨hp,h,hr⟩) (fun h => mem_filter.mpr ⟨hp,h⟩))
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

/-- The same prefix excess function is used at both fees and on both paths. -/
def tollMeter (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (v : ℝ) :=
  tollSaving S l ∅ x j (fee W id v)

theorem Route.toll_meter_at (hx : Route S l r x j) (ha : a ≤ j) :
    tollMeter S l W x j v (x a) = tollGain S l x (fee W id v) a := by
  rw [tollMeter,hx.tollSaving_at ha,tollPrefix_empty,tollGain]

theorem Route.toll_meter_start (hx : Route S l r x j) (W : ℝ → ℝ) (v : ℝ) :
    tollMeter S l W x j v l = 0 := by
  have hz : Route S l l x 0 := ⟨hx.left,hx.left,fun i hi => hx.mem i (by omega),by simp⟩
  have hh := hz.edgeExcess_sum (fee W id v)
  rw [range_zero,sum_empty] at hh
  simpa only [hx.left,tollGain] using (hx.toll_meter_at (W:=W) (v:=v) (Nat.zero_le j)).trans
    (by rw [tollGain,hx.left]; exact hh.symm)

theorem Route.toll_meter_end (hx : Route S l r x j) (W : ℝ → ℝ) (v : ℝ) :
    tollMeter S l W x j v r =
      pathCost (fee W id v) x 0 j - segmentValue S l r (fee W id v) := by
  simpa only [hx.right,tollGain] using hx.toll_meter_at (W:=W) (v:=v) le_rfl

theorem Route.toll_meter_mono (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (v : ℝ) : MonotoneOn (tollMeter S l W x j v) {p | UsesSite x j p} :=
  hx.tollSaving_mono hs (by simp [viaSites]) _

theorem Route.toll_meter_gap (hx : Route S l r x j) (hab : a ≤ b) (hb : b ≤ j)
    (W : ℝ → ℝ) (v : ℝ) :
    tollMeter S l W x j v (x b) - tollMeter S l W x j v (x a) =
      pathCost (fee W id 0) x a b + (↑(b-a):ℝ)*v -
        (segmentValue S l (x b) (fee W id v) - segmentValue S l (x a) (fee W id v)) := by
  rw [hx.toll_meter_at hb,hx.toll_meter_at (hab.trans hb),tollGain,tollGain,
    fee_path_price,fee_path_price _ _ v x a,Nat.cast_sub hab,← pathCost_add _ x (Nat.zero_le a) hab]
  ring

end OracleCount.GridCone
