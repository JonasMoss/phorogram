module
public import GridCounts.StableBlockCover
import Mathlib.Tactic

/-! # Reversing a run of bounded vertical gaps

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A piece of the second path lying inside a bounded run of the first
path inherits the same height bound.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r H : ℝ} {x y : ℕ → ℝ} {W : ℝ → ℝ} {j m k i M N : ℕ}

theorem boundedStarts.antitone (h : M ≤ N) :
    boundedStarts W H N x j y m ⊆ boundedStarts W H M x j y m := by
  intro i hi
  obtain ⟨hi,hj,hrun⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,by omega,hrun.restrict le_rfl (by omega)⟩

theorem Route.reverse_bounded (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ∈ boundedStarts W H N y m x j) (hk : k+1+M ≤ j)
    (hl : x k < y (i+1)) (hr : y (i+1) < x (k+1))
    (he : x (k+1+M) ≤ y (i+1+N)) : k ∈ boundedStarts W H M x j y m := by
  obtain ⟨_,hm,hrun⟩ := mem_filter.mp hi
  have hstart : y (i+1) ∈ Set.Ioo (x k) (x (k+1)) := ⟨hl,hr⟩
  have hleft (p : ℕ) (ha : k+1 ≤ p) (hp : p ≤ j) : y (i+1) < x p :=
    hstart.2.trans_le (hx.mono.monotoneOn (ha.trans hp) hp ha)
  have hright (p : ℕ) (hb : p ≤ k+1+M) : x p ≤ y (i+1+N) :=
    (hx.mono.monotoneOn (hb.trans hk) hk hb).trans he
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),hk,?_,?_⟩
  · intro p ha hb
    have hp := hb.trans hk
    have ht : ∃ n : ℕ, x p ≤ y n := ⟨i+1+N,hright p hb⟩
    have hu : Nat.find ht ≤ i+1+N := Nat.find_min' ht (hright p hb)
    have hv := Nat.find_spec ht
    have hl' : i+1 < Nat.find ht := (hy.mono.lt_iff_lt
      (show i+1 ≤ m by omega) (hu.trans hm)).mp ((hleft p ha hp).trans_le hv)
    generalize hn : Nat.find ht = n at hu hv hl'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hn₀ := lt_of_not_ge (Nat.find_min ht (show n < Nat.find ht by omega))
    have hn₁ : x p < y (n+1) := by
      apply lt_of_le_of_ne hv
      intro heq
      obtain ⟨q,hq,hq₀,hq₁,_⟩ := hrun.1 (n+1) hl'.le hu
      rw [← heq] at hq₀ hq₁
      have := (hx.mono.lt_iff_lt hq.le hp).mp hq₀
      have := (hx.mono.lt_iff_lt hp hq).mp hq₁
      omega
    exact ⟨n,by omega,hn₀,hn₁,hrun.2 n (by omega) hu p hp hn₀ hn₁⟩
  · intro p ha hb n hn hn₀ hn₁
    have hnleft := (hy.mono.lt_iff_lt (show i+1 ≤ m by omega) hn).mp
      ((hleft p ha (by omega)).trans hn₀)
    have hnright := (hy.mono.lt_iff_lt hn hm).mp (hn₁.trans_le (hright _ hb))
    obtain ⟨q,hq,hq₀,hq₁,hgap⟩ := hrun.1 n hnleft.le hnright.le
    have := (hx.mono.lt_iff_lt hq.le (show p+1 ≤ j by omega)).mp (hq₀.trans hn₁)
    have := (hx.mono.lt_iff_lt (show p ≤ j by omega) hq).mp (hn₀.trans hq₁)
    obtain rfl : q = p := by omega
    exact hgap

end OracleCount.GridCone
