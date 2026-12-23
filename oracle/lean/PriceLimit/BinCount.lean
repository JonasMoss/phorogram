module

public import PriceLimit.Sandwich
public import PriceLimit.Blocks
import Mathlib.Tactic

/-! # The price as a number of bins

`tot_pen_cnt`: the total price of a set K with ends p and q is s times the number `cnt K p q` of its
points in [p,q). So the cost of thinning is at least the price of one bin (`le_mrg`), and one bin
gives an upper bound (`mrg_le_one`). -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {s d : ℝ} {K Y Z : Finset ℕ} {p q r x : ℕ}

/-- Number of points of K in [p,q). This is the number of bins, if p and q are in K. -/
def cnt (K : Finset ℕ) (p q : ℕ) : ℕ := (K ∩ Finset.Ico p q).card

theorem cnt_self (K : Finset ℕ) (p : ℕ) : cnt K p p = 0 := by simp [cnt]

theorem cnt_add (K : Finset ℕ) (h1 : p ≤ r) (h2 : r ≤ q) : cnt K p q = cnt K p r + cnt K r q := by
  unfold cnt
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint]
  exact (Finset.Ico_disjoint_Ico_consecutive p r q).mono Finset.inter_subset_right
    Finset.inter_subset_right

theorem cnt_bin {i j : ℕ} (hs : i ∈ K) (hij : i < j) (h : ∀ k ∈ K, i < k → j ≤ k) :
    cnt K i j = 1 := by
  rw [cnt, Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext k
  simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_contra h4
    have := h k h1 (by omega)
    omega
  · rintro rfl; exact ⟨hs, le_rfl, hij⟩

/-- The total cost: cubes and s for each bin. -/
theorem tot_pen_cnt (s d : ℝ) (hp : p ∈ K) (hq : q ∈ K) (h : p ≤ q) :
    tot (pen s d) K p q = cub d K p q + s * cnt K p q := by
  refine chain_induct (P := fun q => tot (pen s d) K p q = cub d K p q + s * cnt K p q) hp
    (by simp [cub, tot_self, cnt_self]) (fun i j hi hj h1 h2 h3 ih => ?_) q hq h
  rw [tot_add _ K h1 h2.le, cub_add d K h1 h2.le, cnt_add K h1 h2.le, tot_bin hi hj h3,
    stepOf_pen s d h2, cub_bin hi hj h2 h3, cnt_bin hi h2 h3, ih]
  push_cast; ring

theorem one_le_cnt (hp : p ∈ K) (h : p < q) : 1 ≤ cnt K p q :=
  Finset.card_pos.2 ⟨p, by simp [hp, h]⟩

/-- One bin is always there. -/
theorem le_mrg (hs : 0 ≤ s) (hd : 0 < d) (hp : p ∈ Z) (hq : q ∈ Z) (h : p < q) :
    s ≤ mrg s d Z p q := by
  obtain ⟨K, hK, h1, h2, he⟩ := exists_mrg s d hp hq
  rw [he, tot_pen_cnt s d h1 h2 h.le]
  have h3 : (1:ℝ) ≤ cnt K p q := by exact_mod_cast one_le_cnt h1 h
  linarith [cub_mono hd hK h1 h2, mul_le_mul_of_nonneg_left h3 hs]

theorem cub_pair (d : ℝ) (h : p < q) : cub d {p,q} p q = wid d p q ^ 3 / 12 :=
  cub_bin (by simp) (by simp) h fun k hk h1 => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega

theorem cnt_pair (h : p < q) : cnt {p,q} p q = 1 :=
  cnt_bin (by simp) h fun k hk h1 => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega

/-- One bin is enough. -/
theorem mrg_le_one (hd : 0 < d) (hp : p ∈ Z) (hq : q ∈ Z) (h : p < q) :
    mrg s d Z p q ≤ s + wid d p q ^ 3 / 12 := by
  have h1 : ({p,q} : Finset ℕ) ⊆ Z := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hp, hq⟩
  refine (mrg_le_of h1 (by simp) (by simp)).trans ?_
  rw [tot_pen_cnt s d (by simp) (by simp) h.le, cub_pair d h, cnt_pair h]
  have := cub_nonneg hd Z p q
  push_cast; linarith

/-- Without inner points the cost is the price of one bin. -/
theorem mrg_pair (hs : 0 ≤ s) (hd : 0 < d) (h : p < q) : mrg s d {p,q} p q = s := by
  refine le_antisymm ?_ (le_mrg hs hd (by simp) (by simp) h)
  refine (mrg_le_of (Finset.Subset.refl _) (by simp) (by simp)).trans ?_
  rw [tot_pen_cnt s d (by simp) (by simp) h.le, cnt_pair h]
  push_cast; linarith

/-- An optimal set has few bins. -/
theorem cnt_opt (hd : 0 < d) (hK : K ⊆ Z) (h1 : p ∈ K) (h2 : q ∈ K) (h : p < q)
    (he : mrg s d Z p q = tot (pen s d) K p q - cub d Z p q) :
    s * cnt K p q ≤ s + wid d p q ^ 3 / 12 := by
  have h3 := mrg_le_one (s := s) hd (hK h1) (hK h2) h
  rw [he, tot_pen_cnt s d h1 h2 h.le] at h3
  linarith [cub_mono hd hK h1 h2]

end OracleCount.PriceLimit
