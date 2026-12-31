module
public import GridCounts.StableTollPack
import Mathlib.Tactic

/-! # Where the cost of a prescribed knot can be positive

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
All choices of prescribed sites share the same exceptional indices.
Long gaps cost at most the total number of bins divided by the horizon.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

variable {A : Finset ℝ} {I J : Finset ℕ} {K : ℕ}

theorem Route.toll_window_pin (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (h : tollWindow S l v γ K W x j I) (hg : 0 ≤ γ)
    (hi : i ≤ m) (hm : m ≤ j) (hgap : m-i ≤ K)
    (hn : x i ∉ I.image (fun n => x (n+1))) :
    pinToll S l (x i) (x m) (fee W id v) ≤ 0 := by
  have hu := hx.site hm
  have hs' := hs.subset (Set.inter_subset_inter_right S (Set.Icc_subset_Icc le_rfl hu.2.2))
  have hl : l ∈ S := hx.left ▸ hx.mem _ (Nat.zero_le _)
  obtain ⟨y,n,hy,_,he⟩ := mem_routeCosts.mp (segment_min hs' hl hu.1 hu.2.1 (fee W id v)).1
  have hh : UsesSite y n (x i) := by
    rcases hi.eq_or_lt with rfl|hi
    · exact ⟨n,le_rfl,hy.right⟩
    cases i with
    | zero => exact ⟨0,Nat.zero_le _,hy.left.trans hx.left.symm⟩
    | succ i =>
      by_contra ha
      apply h i (fun hh => hn (mem_image.mpr ⟨i,hh,rfl⟩)) m hi hm (by omega)
      exact ⟨y,n,hy,ha,he.trans_le (le_add_of_nonneg_right hg)⟩
  have hp := (hx.pinToll_min hs ⟨i,hi.trans hm,rfl⟩ ⟨m,hm,rfl⟩
    (hx.mono.monotoneOn (hi.trans hm) hm hi) (fee W id v)).2
    (mem_routeCosts.mpr ⟨y,n,hy,hh,he⟩)
  linarith only [hp]

def tollSupport (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (v : ℝ) (A : Finset ℝ) :=
  A.filter fun z => 0 < pinCharge S l z (pinNext A r z) W v

theorem Route.toll_support (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (h₁ : tollWindow S l (-v) γ K W x j I) (h₂ : tollWindow S l v γ K W x j J)
    (hg : 0 ≤ γ) (ha : viaSites A x j) :
    (tollSupport S l r W v A).card ≤ I.card + J.card + (tollLong A r x j K).card := by
  let f := fun n => x (n+1)
  have hsub : tollSupport S l r W v A ⊆ (I.image f ∪ J.image f) ∪ tollLong A r x j K := by
    intro z hz
    obtain ⟨ha',hp⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := ha z ha'
    by_contra hn
    simp only [mem_union,not_or] at hn
    have hm : UsesSite x j (pinNext A r (x i)) ∧ x i ≤ pinNext A r (x i) := by
      rcases pinNext_mem A r (x i) with he|⟨he,hl⟩
      · rw [he]
        exact ⟨⟨j,le_rfl,hx.right⟩,(hx.site hi).2.2⟩
      exact ⟨ha _ he,hl.le⟩
    obtain ⟨⟨m,hm,he⟩,hl⟩ := hm
    rw [← he] at hp hl
    have hik := (hx.mono.le_iff_le hi hm).mp hl
    have hgap : m-i ≤ K := by
      apply le_of_not_gt
      intro h
      exact hn.2 (mem_filter.mpr ⟨ha',by rw [← he,hx.toll_interval hi hm,Nat.card_Ico]; exact h⟩)
    exact hp.not_ge (add_nonpos (hx.toll_window_pin hs h₁ hg hik hm hgap hn.1.1)
      (hx.toll_window_pin hs h₂ hg hik hm hgap hn.1.2))
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) _))

end OracleCount.GridCone
