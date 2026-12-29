module
public import GridCounts.StableHeight
public import GridCounts.StableHeightPack
import Mathlib.Tactic

/-! # Knots near the endpoints of rival bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Two selected knots are separated by at least twice the width of an
endpoint neighbourhood. Assigning each knot a nearby endpoint is
therefore injective, even if two rival bins share that endpoint.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

variable {S : Set ℝ} {l r s : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem Route.height_ends (hx : Route S l r x j) (hy : Route S l r y m) (hs : 0 < s)
    (I J : Finset ℕ) (h : ∀ i ∈ I, i+2 ≤ j ∧ 2*s ≤ x (i+1)-x i ∧
      ∃ n ∈ J, n < m ∧ y n < x (i+1) ∧ x (i+1) < y (n+1) ∧
        (x (i+1) < y n+s ∨ y (n+1) < x (i+1)+s)) :
    I.card ≤ 2*J.card := by
  let A := J.image y ∪ J.image (fun n => y (n+1))
  let K := A.filter (· ∈ S)
  have near (i) (hi : i ∈ I) : ∃ z ∈ K, z-s < x (i+1) ∧ x (i+1) < z+s := by
    obtain ⟨_,_,n,hn,hm,hl,hr,h₁|h₂⟩ := h i hi
    · refine ⟨y n,mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem y hn),hy.mem n hm.le⟩,
        ?_,h₁⟩
      linarith only [hs,hl]
    · refine ⟨y (n+1),mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem (fun n => y (n+1)) hn),
        hy.mem _ hm⟩,?_,?_⟩ <;> linarith only [hs,hr,h₂]
  choose! f hf hlo hhi using near
  have hmono : StrictMonoOn f (I : Set ℕ) := by
    intro i hi k hk hik
    obtain ⟨hk',hw,_⟩ := h k hk
    have hm := hx.mono.monotoneOn (show i+1 ≤ j by omega) (show k ≤ j by omega)
      (show i+1 ≤ k from hik)
    linarith only [hm,hw,hlo i hi,hhi k hk]
  rw [two_mul]
  exact (card_le_card_of_injOn f hf hmono.injOn).trans
    ((card_filter_le A _).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)))

end OracleCount.GridCone
