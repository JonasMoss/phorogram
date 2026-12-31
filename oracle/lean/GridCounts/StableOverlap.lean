module
public import GridCounts.StableVariationSecant
import Mathlib.Tactic

/-! # Slope comparison on overlapping bins

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Both bins lie between the same two consecutive common knots.
Each slope is close to the slope of that common chord, with the
error controlled by the variation at missing knots.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

variable {S : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ} {j m i n a b : ℕ}

private theorem common_bounds (hx : Route S l r x j) (hy : Route S l r y m) (hi : i < j) :
    ∃ a b, i ∈ Ico a b ∧ b ≤ j ∧ UsesSite y m (x a) ∧ UsesSite y m (x b) ∧
      ∀ k ∈ Ico a (b-1), ¬ UsesSite y m (x (k+1)) := by
  let A := (Iic i).filter fun k => UsesSite y m (x k)
  let B := (Ioc i j).filter fun k => UsesSite y m (x k)
  have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le i),
    0,Nat.zero_le m,hy.left.trans hx.left.symm⟩⟩
  have hb : B.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi,le_rfl⟩,
    m,le_rfl,hy.right.trans hx.right.symm⟩⟩
  have h₁ := mem_filter.mp (A.max'_mem ha)
  have h₂ := mem_filter.mp (B.min'_mem hb)
  obtain ⟨hib,hbj⟩ := mem_Ioc.mp h₂.1
  refine ⟨A.max' ha,B.min' hb,mem_Ico.mpr ⟨mem_Iic.mp h₁.1,hib⟩,hbj,h₁.2,h₂.2,?_⟩
  intro k hk hk'
  obtain ⟨hak,hkb⟩ := mem_Ico.mp hk
  rcases le_or_gt (k+1) i with h|h
  · have := A.le_max' _ (mem_filter.mpr ⟨mem_Iic.mpr h,hk'⟩)
    omega
  · have := B.min'_le _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,by omega⟩,hk'⟩)
    omega

theorem Route.overlap_common (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i < j) (hn : n < m) (h₁ : x i < y (n+1)) (h₂ : y n < x (i+1)) :
    ∃ a b c d, i ∈ Ico a b ∧ b ≤ j ∧ n ∈ Ico c d ∧ d ≤ m ∧ x a = y c ∧ x b = y d ∧
      (∀ k ∈ Ico a (b-1), ¬ UsesSite y m (x (k+1))) ∧
      (∀ k ∈ Ico c (d-1), ¬ UsesSite x j (y (k+1))) := by
  obtain ⟨a,b,hi',hb,⟨c,hc,hc'⟩,⟨d,hd,hd'⟩,h⟩ := common_bounds hx hy hi
  obtain ⟨hai,hib⟩ := mem_Ico.mp hi'
  have ha := hai.trans hi.le
  have hcn : c < n+1 := (hy.mono.lt_iff_lt hc (show n+1 ≤ m from hn)).mp
    (hc'.trans_lt ((hx.mono.monotoneOn ha hi.le hai).trans_lt h₁))
  have hnd : n < d := (hy.mono.lt_iff_lt hn.le hd).mp
    ((h₂.trans_le (hx.mono.monotoneOn (show i+1 ≤ j from hi) hb hib)).trans_eq hd'.symm)
  refine ⟨a,b,c,d,hi',hb,mem_Ico.mpr ⟨by omega,hnd⟩,hd,hc'.symm,hd'.symm,h,?_⟩
  rintro k hk ⟨p,hp,he⟩
  obtain ⟨hck,hkd⟩ := mem_Ico.mp hk
  have hk' : k+1 ≤ m := by omega
  have hap : a < p := (hx.mono.lt_iff_lt ha hp).mp (by
    rw [← hc',he]
    exact hy.mono hc hk' (by omega))
  have hpb : p < b := (hx.mono.lt_iff_lt hp hb).mp (by
    rw [he,← hd']
    exact hy.mono hk' hd (by omega))
  exact h (p-1) (mem_Ico.mpr ⟨by omega,by omega⟩) ⟨k+1,hk',by rw [show p-1+1=p by omega,he]⟩

private theorem missedTurn_secant (hx : Route S l r x j) (hb : b ≤ j)
    (hi : i ∈ Ico a b) (h : ∀ k ∈ Ico a (b-1), ¬ UsesSite y m (x (k+1))) (W : ℝ → ℝ) :
    |edgeSlope W (x i) (x (i+1)) - edgeSlope W (x a) (x b)| ≤ missedTurn W x j y m := by
  have he := hx.missedTurn_secants ({()} : Finset Unit) (fun _ => a) (fun _ => b)
    (fun _ => i) (fun _ _ => hb) (fun _ _ => hi) (fun _ _ => h)
    (fun _ _ _ _ hne => (hne (Subsingleton.elim _ _)).elim) W
  simpa only [sum_singleton] using he

theorem Route.missedTurn_overlap (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i < j) (hn : n < m) (h₁ : x i < y (n+1)) (h₂ : y n < x (i+1)) (W : ℝ → ℝ) :
    |edgeSlope W (x i) (x (i+1)) - edgeSlope W (y n) (y (n+1))| ≤
      missedTurn W x j y m + missedTurn W y m x j := by
  obtain ⟨a,b,c,d,hi',hb,hn',hd,hac,hbd,hm,hm'⟩ := hx.overlap_common hy hi hn h₁ h₂
  refine (abs_sub_le _ (edgeSlope W (x a) (x b)) _).trans
    (add_le_add (missedTurn_secant hx hb hi' hm W) ?_)
  rw [hac,hbd,abs_sub_comm]
  exact missedTurn_secant hy hd hn' hm' W

end OracleCount.GridCone
