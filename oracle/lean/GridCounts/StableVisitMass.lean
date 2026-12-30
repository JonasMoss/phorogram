module
public import GridCounts.StableLongBridgeMass
import Mathlib.Tactic

/-! # Measuring the union of forward intervals from all knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The last start at or before a point determines which piece of the union
pays for it. This also works for flat portions of the primitive. Enlarging
the intervals affects only the gaps after wide starts and the two ends.
-/

open Real MeasureTheory Finset
open scoped ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitMassSet (f : ℝ → ℝ) (d : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ⋃ i ∈ range (j+1), Set.Ico (f (x i)) (f (x i+d))

theorem measurableSet_visitMassSet (f : ℝ → ℝ) (d : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    MeasurableSet (visitMassSet f d x j) :=
  MeasurableSet.biUnion (range (j+1)).countable_toSet fun _ _ => measurableSet_Ico

theorem volume_visitMassSet_ne_top (f : ℝ → ℝ) (d : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    volume (visitMassSet f d x j) ≠ ⊤ :=
  measure_biUnion_ne_top (range (j+1)).finite_toSet fun _ _ => measure_Ico_lt_top.ne

variable {S : Set ℝ} {L b d : ℝ} {x : ℕ → ℝ} {j : ℕ} {f : ℝ → ℝ}

theorem Route.visitMassSet_real (hx : Route S 0 L x j) (hf : Monotone f) (hd : 0 < d) :
    volume.real (visitMassSet f d x j) = longBridgeMass f d x j + (f (L+d) - f L) := by
  let e (i : ℕ) := if i < j then min (x i+d) (x (i+1)) else x i+d
  let U (i : ℕ) := Set.Ico (f (x i)) (f (e i))
  have he (i : ℕ) : e i ≤ x i+d := by
    unfold e
    split
    · exact min_le_left _ _
    exact le_rfl
  have hc (i k : ℕ) (hik : i < k) (hk : k ≤ j) : e i ≤ x k := by
    rw [show e i = min (x i+d) (x (i+1)) from ite_eq_left (hik.trans_le hk)]
    exact (min_le_right _ _).trans (hx.mono.monotoneOn (hik.trans_le hk) hk hik)
  have hu : visitMassSet f d x j = ⋃ i ∈ range (j+1), U i := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,hz⟩ := Set.mem_iUnion₂.mp h
      let I := (range (j+1)).filter fun k => f (x k) ≤ z
      have hi' : i ∈ I := mem_filter.mpr ⟨hi,hz.1⟩
      have hI : I.Nonempty := ⟨i,hi'⟩
      let k := I.max' hI
      obtain ⟨hk,hk'⟩ := mem_filter.mp (I.max'_mem hI)
      have hkj : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
      have hik : i ≤ k := le_max' _ _ hi'
      have hl := hx.mono.monotoneOn (hik.trans hkj) hkj hik
      have hzk := hz.2.trans_le (hf (add_le_add_left hl d))
      refine Set.mem_iUnion₂.mpr ⟨k,hk,hk',?_⟩
      unfold e
      split
      · rename_i hkj'
        rcases le_total (x k+d) (x (k+1)) with h|h
        · rwa [min_eq_left h]
        rw [min_eq_right h]
        by_contra! hz'
        have hm : k+1 ∈ I := mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le hkj'),hz'⟩
        exact (Nat.lt_succ_self k).not_ge (le_max' I _ hm)
      exact hzk
    intro h
    obtain ⟨i,hi,hz⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨i,hi,hz.1,hz.2.trans_le (hf (he i))⟩
  have hdis : (↑(range (j+1)) : Set ℕ).PairwiseDisjoint U := by
    intro i hi k hk hik
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases lt_or_gt_of_ne hik with h|h
    · exact hz.2.not_ge ((hf (hc i k h (Nat.le_of_lt_succ (mem_range.mp hk)))).trans hz'.1)
    exact hz'.2.not_ge ((hf (hc k i h (Nat.le_of_lt_succ (mem_range.mp hi)))).trans hz.1)
  rw [hu,measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ico)
    (fun _ _ => measure_Ico_lt_top.ne),sum_range_succ]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
  · have h := mem_range.mp hi
    dsimp [U,e]
    rw [ite_eq_left h,volume_real_Ico,max_eq_left (sub_nonneg.mpr
      (hf (le_min (le_add_of_nonneg_right hd.le) (hx.inc _ h).le)))]
  dsimp [U,e]
  rw [ite_eq_right (lt_irrefl _),hx.right,volume_real_Ico,
    max_eq_left (sub_nonneg.mpr (hf (le_add_of_nonneg_right hd.le)))]

theorem Route.visitMassSet_expand (hx : Route S 0 L x j) (hf : Monotone f)
    (hLip : ∀ a c : ℝ, |f a-f c| ≤ |a-c|) (hd : 0 < d) (hb : 0 < b) :
    volume.real (visitMassSet (fun z => f (z-b)) (d+2*b) x j) ≤
      volume.real (visitMassSet f d x j) + 2*b*(1+((wideStarts d 1 x j).card:ℝ)) := by
  let g (z : ℝ) := f (z-b)
  have hg : Monotone g := fun _ _ h => hf (sub_le_sub_right h _)
  have hl (a : ℝ) : f a - g a ≤ b := by
    refine ((le_abs_self _).trans (hLip a (a-b))).trans ?_
    rw [sub_sub_cancel,abs_of_pos hb]
  have hr (a : ℝ) : g (a+(d+2*b)) - f (a+d) ≤ b := by
    refine ((le_abs_self _).trans (hLip (a+(d+2*b)-b) (a+d))).trans ?_
    rw [show a+(d+2*b)-b-(a+d) = b by ring,abs_of_pos hb]
  let A := wideStarts d 1 x j
  have hs : (∑ i ∈ range j, max 0 (f (x (i+1)) - f (x i+d))) ≤
      (∑ i ∈ range j, max 0 (g (x (i+1)) - g (x i+(d+2*b)))) +
        ∑ i ∈ range j, if i ∈ A then 2*b else 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    split
    · refine max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_
      linarith only [hl (x (i+1)),hr (x i),
        le_max_right 0 (g (x (i+1)) - g (x i+(d+2*b)))]
    rename_i h
    have he : x (i+1) ≤ x i+d := by
      by_contra! hn
      have hij := mem_range.mp hi
      exact h (mem_filter.mpr ⟨hi,i,i+1,by omega,by omega,by omega,hij,by omega,
        by linarith only [hn]⟩)
    rw [max_eq_left (sub_nonpos.mpr (hf he)),add_zero]
    exact le_max_left _ _
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hs
  have he : ((range j).filter (· ∈ A)).card ≤ A.card :=
    card_le_card (show (range j).filter (· ∈ A) ⊆ A from fun _ hi => (mem_filter.mp hi).2)
  rw [hx.visitMassSet_real hg (by positivity),hx.visitMassSet_real hf hd]
  linarith only [hx.longBridgeMass_compl hf d,hx.longBridgeMass_compl hg (d+2*b),
    hs,hl 0,hr L,mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he)
      (by positivity : 0 ≤ 2*b)]

end OracleCount.GridCone
