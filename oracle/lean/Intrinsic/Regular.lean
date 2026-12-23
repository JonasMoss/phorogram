module

public import Intrinsic.Resolution

open MeasureTheory Set Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Layout

variable {N k q : ℕ} {f : ℝ → ℝ}

def regular (hn : 0 < N) (h : k*q = N) (hq : 2 ≤ q) : Layout (Fin N) (1/N) where
  k := k
  q := q
  two := hq
  size := by rw [mul_assoc, ← Nat.cast_mul, h]; field_simp
  index := ((finProdFinEquiv (m := k) (n := q)).trans (finCongr h)).symm

def cut (N i : ℕ) := (i:ℝ) * (1/N)

theorem regular_edges (hn : 0 < N) (h : k*q = N) (hq : 2 ≤ q) (a : Fin N) :
    (regular hn h hq).left a = cut N a ∧
      (regular hn h hq).right a = cut N (a.val+1) := by
  let G := regular hn h hq
  obtain ⟨⟨i,j⟩,rfl⟩ := G.index.symm.surjective a
  have hi : (G.index.symm (i,j)).val = j.val + G.q*i.val := rfl
  change G.left _ = _ ∧ G.right _ = _
  unfold left right subedge
  rw [G.index.apply_symm_apply, G.width, hi]
  unfold edge cut
  push_cast
  constructor <;> ring

theorem cut_inc (hn : 0 < N) : StrictMono (cut N) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i:ℝ) < j) (by positivity)

theorem cut_last (hn : 0 < N) : cut N N = 1 := by unfold cut; field_simp

theorem cut_inside (hn : 0 < N) (a : Fin N) :
    Icc (cut N a) (cut N (a.val+1)) ⊆ Icc (0:ℝ) 1 :=
  Icc_subset_Icc (by unfold cut; positivity)
    (((cut_inc hn).monotone a.isLt).trans_eq (cut_last hn))

def law (hn : 0 < N) (hf : Continuous f) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (ht : (∫ x in (0:ℝ)..1, f x) = 1) : CellLaw (Fin N) where
  p a := ∫ x in cut N a..cut N (a.val+1), f x
  pos a := intervalIntegral.integral_nonneg ((cut_inc hn) (Nat.lt_succ_self a.val)).le
    fun x hx => hp x (cut_inside hn a hx)
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in cut N i..cut N (i+1), f x)]
    have H := intervalIntegral.sum_integral_adjacent_intervals (a := cut N)
      (n := N) (μ := volume) (fun _ _ => hf.intervalIntegrable _ _)
    rwa [cut_last hn, show cut N 0 = 0 by simp [cut], ht] at H

theorem regular_masses (hn : 0 < N) (h : k*q = N) (hq : 2 ≤ q)
    (hf : Continuous f) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (ht : (∫ x in (0:ℝ)..1, f x) = 1) :
    (regular hn h hq).Masses (law hn hf hp ht) f := by
  intro a
  rw [(regular_edges hn h hq a).1, (regular_edges hn h hq a).2]
  rfl

theorem mass_bound (hn : 0 < N) (hf : Continuous f)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (ht : (∫ x in (0:ℝ)..1, f x) = 1)
    {M : ℝ} (hb : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (a : Fin N) :
    (law hn hf hp ht).p a ≤ M*(1/N) := by
  have H := intervalIntegral.integral_mono_on (μ := volume)
    ((cut_inc hn) (Nat.lt_succ_self a.val)).le (hf.intervalIntegrable _ _)
    (intervalIntegrable_const (c := M)) (fun x hx => hb x (cut_inside hn a hx))
  rw [intervalIntegral.integral_const, smul_eq_mul] at H
  refine H.trans (le_of_eq ?_)
  unfold cut; push_cast; ring

end OracleCount.Intrinsic.Layout
