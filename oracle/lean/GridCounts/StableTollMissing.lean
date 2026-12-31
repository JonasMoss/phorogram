module
public import GridCounts.StableVisitResetSum
public import GridCounts.StableTollWindow
import Mathlib.Tactic

/-! # Counting missed knots on a single substituted interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only exceptional turns in the substituted part of the route are relevant.
The other route agrees outside the interval.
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

theorem visitTurnCover.toll_missing (hc : visitTurnCover S l r v s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j) (hy : Route S l r y m)
    (hx' : ∀ ⦃z n⦄, Route S l r z n →
      pathCost (fee W id v) x 0 j ≤ pathCost (fee W id v) z 0 n + γ)
    (hy' : ∀ ⦃z n⦄, Route S l r z n →
      pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) z 0 n + γ)
    (hb : b ≤ j) (hc' : c + (b-a) ≤ n) (he : ∀ k ≤ b-a, x (a+k) = z (c+k))
    (hout : ∀ i ≤ j, i ≤ a ∨ b ≤ i → UsesSite y m (x i)) {A : Finset ℝ}
    (hN : N ⊆ A) (hZ : visitFaultTimes W s R z n ⊆ A) :
    (missedKnots x j y m).card ≤ (visitInside A (x a) (x b)).card := by
  refine card_le_card_of_injOn (fun i => x (i+1)) ?_ ?_
  · intro i hi
    obtain ⟨_,hij,hn⟩ := mem_filter.mp hi
    have hu : ¬ (i+1 ≤ a ∨ b ≤ i+1) := fun h => hn (hout _ (by omega) h)
    refine mem_filter.mpr ⟨?_,(hx.mono (show a ≤ j by omega)
      (show i+1 ≤ j by omega) (by omega)).le,(hx.mono (show i+1 ≤ j by omega) hb (by omega)).le⟩
    by_contra h
    have hw : i+2 ≤ j := by omega
    have hf := fun h' => hc hx hx' i hw (And.left h') (And.right h')
      (fun hn' => h (hN hn')) ((visitAvoid.iff_costs hs).mpr ⟨y,m,hy,hn,hy'⟩)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
    simp only [Nat.add_assoc] at hf h
    rw [he _ (by omega),he _ (by omega),he _ (by omega)] at hf
    rw [he _ (by omega)] at h
    apply h
    apply hZ
    simp only [← Nat.add_assoc] at hf ⊢
    exact mem_image_of_mem (fun t => z (t+1))
      (show c+k ∈ badTriple W s R z n from mem_filter.mpr ⟨mem_range.mpr (by omega),hf⟩)
  · intro i hi k hk he
    have hi' := (mem_filter.mp hi).2.1
    have hk' := (mem_filter.mp hk).2.1
    exact Nat.succ.inj (hx.mono.injOn (show i+1 ≤ j by omega) (show k+1 ≤ j by omega) he)

theorem visitTurnCover.toll_count (hc : visitTurnCover S l r v s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 ≤ γ)
    (hx : Route S l r x j) (ox : BestPath S (fee W id v) x j)
    (hab : a ≤ b) (hb : b ≤ j) (hcd : c ≤ d) (hd : d ≤ m)
    (hy' : Route S (x a) (x b) (fun i => y (c+i)) (d-c))
    (hdrop : pathCost (fee W id v) (fun i => y (c+i)) 0 (d-c) ≤
      pathCost (fee W id v) x a b + γ) :
    let A := N ∪ visitFaultTimes W s R x j ∪ visitFaultTimes W s R y m
    |(↑(b-a):ℝ) - ↑(d-c)| ≤ (visitInside A (x a) (x b)).card := by
  intro A
  let B := fun i => y (c+i)
  obtain ⟨z,hz₀,hz₁,hm,hi,hleft,hmid,hright,hcost⟩ :=
    ox.splice_path hab hb B (d-c) hy'.left hy'.right hy'.mem hy'.inc
  let n := a+(d-c)+(j-b)
  have hz : Route S l r z n := ⟨hz₀.trans hx.left,hz₁.trans hx.right,hm,hi⟩
  have hnear : pathCost (fee W id v) z 0 n ≤ pathCost (fee W id v) x 0 j + γ := by
    unfold n
    rw [hcost,← pathCost_add _ x (Nat.zero_le b) hb,← pathCost_add _ x (Nat.zero_le a) hab]
    linarith only [hdrop]
  have hmin ⦃w k⦄ (hw : Route S l r w k) :=
    ox.best _ _ (hw.left.trans hx.left.symm) (hw.right.trans hx.right.symm) hw.mem hw.inc
  have hv ⦃w k⦄ (hw : Route S l r w k) := (hmin hw).trans (le_add_of_nonneg_right hg)
  have hv' ⦃w k⦄ (hw : Route S l r w k) := hnear.trans (add_le_add_left (hmin hw) γ)
  have h₁ : (missedKnots x j z n).card ≤ (visitInside A (x a) (x b)).card := by
    refine hc.toll_missing hs hx hz hv hv' hb (z:=x) (n:=j) (c:=a) (by omega)
      (fun _ _ => rfl) ?_ (fun _ h => mem_union_left _ (mem_union_left _ h))
      (fun _ h => mem_union_left _ (mem_union_right _ h))
    intro i hi he
    rcases he with hi'|hi'
    · exact ⟨i,by unfold n; omega,hleft i hi'⟩
    exact ⟨a+(d-c)+(i-b),by unfold n; omega,
      (hright (i-b) (by omega)).trans (by rw [Nat.add_sub_of_le hi'])⟩
  have h₂ : (missedKnots z n x j).card ≤ (visitInside A (x a) (x b)).card := by
    have he : z (a+(d-c)) = x b := (hmid _ le_rfl).trans hy'.right
    rw [← hleft a le_rfl,← he]
    refine hc.toll_missing hs hz hx hv' hv (by unfold n; omega) (z:=y) (n:=m) (c:=c)
      (by omega) (fun i hi => hmid i (by omega)) ?_
      (fun _ h => mem_union_left _ (mem_union_left _ h)) (fun _ h => mem_union_right _ h)
    intro i hi he
    unfold n at hi
    rcases he with hi'|hi'
    · exact ⟨i,by omega,(hleft i hi').symm⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi'
    exact ⟨b+k,by omega,(hright k (by omega)).symm⟩
  have he : (↑(b-a):ℝ) - ↑(d-c) = (j:ℝ)-n := by
    unfold n
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hb,Nat.cast_sub hab]
    ring
  rw [he,← neg_sub,abs_neg,hx.count_missing hz]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr h₂),
    (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr h₁)⟩

end OracleCount.GridCone
