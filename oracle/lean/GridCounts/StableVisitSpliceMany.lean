module
public import GridCounts.TieMinimum
import Mathlib.Tactic

/-! # Replacing disjoint sections of a route

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Different sections can have different lengths after replacement. Keep
all requested sites on each replacement and add the local cost bounds.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r : ℝ} {x : ℕ → ℝ} {j : ℕ}

private theorem visit_join_routes {s : ℝ} {y : ℕ → ℝ} {m : ℕ}
    (hx : Route S l s x j) (hy : Route S s r y m) (F : ℝ → ℝ → ℝ) :
    ∃ z, Route S l r z (j+m) ∧ (∀ i ≤ j, z i = x i) ∧ (∀ i ≤ m, z (j+i) = y i) ∧
      pathCost F z 0 (j+m) = pathCost F x 0 j + pathCost F y 0 m := by
  let z (i : ℕ) := if i ≤ j then x i else y (i-j)
  have hl (i) (hi : i ≤ j) : z i = x i := by simp [z,hi]
  have hr (i) : z (j+i) = y i := by
    cases i with
    | zero => simpa using (hl j le_rfl).trans (hx.right.trans hy.left.symm)
    | succ i => simp [z]
  refine ⟨z,⟨(hl 0 (Nat.zero_le _)).trans hx.left,(hr m).trans hy.right,?_,?_⟩,
    hl,fun i _ => hr i,?_⟩
  · intro i hi
    by_cases h : i ≤ j
    · rw [hl i h]
      exact hx.mem i h
    rw [show i = j+(i-j) by omega,hr]
    exact hy.mem _ (by omega)
  · intro i hi
    by_cases h : i < j
    · rw [hl i h.le,hl _ h]
      exact hx.inc i h
    rw [show i = j+(i-j) by omega,add_assoc,hr,hr]
    exact hy.inc _ (by omega)
  · have h₁ : pathCost F z 0 j = pathCost F x 0 j := by
      simpa using pathCost_shift F (x:=z) (y:=x) (a:=0) (b:=0) (m:=j)
        (fun i hi => by simpa using hl i hi)
    have h₂ : pathCost F z j (j+m) = pathCost F y 0 m := by
      simpa using pathCost_shift F (x:=z) (y:=y) (a:=j) (b:=0) (m:=m)
        (fun i _ => by simpa using hr i)
    rw [← pathCost_add F z (Nat.zero_le j) (by omega),h₁,h₂]

/-- Simultaneous replacements need disjoint edges only. Consecutive sections
may share their common vertex. -/
theorem visit_splice_many {ι : Type*} (hx : Route S l r x j) (F : ℝ → ℝ → ℝ)
    (I : Finset ι) (a b : ι → ℕ) (U : ι → Finset ℝ) (g : ι → ℝ)
    (hab : ∀ i ∈ I, a i < b i ∧ b i ≤ j)
    (hd : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (Ico (a i) (b i)) (Ico (a k) (b k)))
    (hrep : ∀ i ∈ I, ∃ z n, Route S (x (a i)) (x (b i)) z n ∧
      (∀ v ∈ U i, ∃ k ≤ n, z k = v) ∧ pathCost F z 0 n ≤ pathCost F x (a i) (b i) + g i) :
    ∃ z n, Route S l r z n ∧ (∀ i ∈ I, ∀ v ∈ U i, ∃ k ≤ n, z k = v) ∧
      pathCost F z 0 n ≤ pathCost F x 0 j + ∑ i ∈ I, g i := by
  classical
  induction I using Finset.strongInductionOn generalizing r j with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hne
    · exact ⟨x,j,hx,by simp,by simp⟩
    obtain ⟨i,hi,hmax⟩ := I.exists_max_image b hne
    obtain ⟨hai,hbi⟩ := hab i hi
    have hp : Route S l (x (a i)) x (a i) :=
      ⟨hx.left,rfl,fun k hk => hx.mem k (by omega),fun k hk => hx.inc k (by omega)⟩
    have he : ∀ k ∈ I.erase i, a k < b k ∧ b k ≤ a i := by
      intro k hk
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      have hlt := (hab k hk).1
      refine ⟨hlt,le_of_not_gt fun h => ?_⟩
      have hki := hmax k hk
      exact disjoint_left.mp (hd k hk i hi hne)
        (mem_Ico.mpr ⟨le_max_left _ _,max_lt hlt h⟩)
        (mem_Ico.mpr ⟨le_max_right _ _,(max_lt hlt h).trans_le hki⟩)
    obtain ⟨p,n,hp,hs,hc⟩ := ih (I.erase i) (erase_ssubset hi) hp he
      (fun k hk t ht => hd k (mem_of_mem_erase hk) t (mem_of_mem_erase ht))
      (fun k hk => hrep k (mem_of_mem_erase hk))
    obtain ⟨y,m,hy,hu,hg⟩ := hrep i hi
    obtain ⟨q,hq,hqp,hqy,hqc⟩ := visit_join_routes hp hy F
    let t (k : ℕ) := x (b i+k)
    have ht : Route S (x (b i)) r t (j-b i) := by
      refine ⟨rfl,by simp [t,Nat.add_sub_of_le hbi,hx.right],fun k hk => hx.mem _ (by omega),?_⟩
      intro k hk
      exact hx.inc (b i+k) (by omega)
    obtain ⟨z,hz,hzq,_,hzc⟩ := visit_join_routes hq ht F
    refine ⟨z,_,hz,?_,?_⟩
    · intro k hk v hv
      by_cases h : k = i
      · subst k
        obtain ⟨d,hd,hdv⟩ := hu v hv
        exact ⟨n+d,by omega,(hzq _ (by omega)).trans ((hqy d hd).trans hdv)⟩
      obtain ⟨d,hd,hdv⟩ := hs k (mem_erase.mpr ⟨h,hk⟩) v hv
      exact ⟨d,by omega,(hzq _ (by omega)).trans ((hqp d hd).trans hdv)⟩
    · have htc : pathCost F t 0 (j-b i) = pathCost F x (b i) j := by
        simpa only [Nat.zero_add,Nat.add_sub_of_le hbi] using
          pathCost_shift F (x:=t) (y:=x) (a:=0) (b:=b i) (m:=j-b i)
            (fun _ _ => by simp [t])
      rw [hzc,hqc,htc,← sum_erase_add _ _ hi]
      linarith only [hc,hg,pathCost_add F x (Nat.zero_le _) hai.le,
        pathCost_add F x (Nat.zero_le _) hbi]

end OracleCount.GridCone
