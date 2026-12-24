module

public import HaarRisk.RationalBase
public import GridGeneral.BlockLower
import Mathlib.Tactic

/-! Within each block the final step of the optimal chain gives a rational
split with denominator bounded by the block size. Combining a power of two
such blocks requires only midpoint splits. -/

noncomputable section
namespace OracleCount.HaarRisk
open GridGeneral SharpRisk

variable {f : ℝ → ℝ} {n D G K : ℕ} {X : Fin n → ℝ} {l t r a b : ℝ}

private def realized (f : ℝ → ℝ) (X : Fin n → ℝ) (D : ℕ) (l r a : ℝ) : Prop :=
  ∃ T : Tree, T.Valid 0 l r ∧ T.Allowed (rationalCuts D) l r ∧
    n * lossOf f X (T.bins l r) = a

private theorem realized_leaf (f : ℝ → ℝ) (X : Fin n → ℝ) (D : ℕ) (h : l < r) :
    realized f X D l r (n * binLossOf f X l r) :=
  ⟨.leaf, h, trivial, by simp [Tree.bins,lossOf]⟩

private theorem realized_join (hL : realized f X D l t a) (hR : realized f X D t r b)
    (h : t ∈ rationalCuts D l r) : realized f X D l r (a+b) := by
  obtain ⟨L,hl,hal,hel⟩ := hL
  obtain ⟨R,hr,har,her⟩ := hR
  have hv : (Tree.split t L R).Valid 0 l r :=
    ⟨hl.lt,hr.lt,by rw [zero_mul]; exact sub_nonneg.mpr hl.lt.le,
      by rw [zero_mul]; exact sub_nonneg.mpr hr.lt.le,hl,hr⟩
  refine ⟨.split t L R,hv,⟨h,hal,har⟩,?_⟩
  unfold lossOf at hel her ⊢
  rw [Tree.bins, Finset.sum_union hv.bins_disjoint, mul_add, hel, her]

private theorem realized_chain (f : ℝ → ℝ) (X : Fin n → ℝ) (z : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hk : K ≤ D) :
    realized f X D z (pt z δ K) (opt (cellCost f X z δ) K) := by
  induction K using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨i,hi,h⟩ := opt_eq (cellCost f X z δ) hK
    have hr := pt_strict z hδ hi
    rw [h,cellCost]
    rcases Nat.eq_zero_or_pos i with rfl|hi'
    · rw [opt_zero,zero_add,pt_zero] at *
      exact realized_leaf f X D hr
    refine realized_join (ih i hi hi' (hi.le.trans hk)) (realized_leaf f X D hr) ?_
    have he : z + (i:ℝ)/j*(pt z δ j - z) = pt z δ i := by
      unfold pt
      field_simp
      ring
    exact he ▸ rational_cut hi' hi hk z (pt z δ j)

private theorem realized_dyadic (f : ℝ → ℝ) (X : Fin n → ℝ) (hG : 0 < G)
    (hK : 2 ≤ K) (hk : K ≤ D) (a J : ℕ) :
    realized f X D (((J*K:ℕ):ℝ)/G) ((((J+2^a)*K:ℕ):ℝ)/G)
      (∑ i ∈ Finset.range (2^a), opt (cellCost f X ((((J+i)*K:ℕ):ℝ)/G) (1/G)) K) := by
  induction a generalizing J with
  | zero =>
    have h := realized_chain f X (((J*K:ℕ):ℝ)/G) (show (0:ℝ) < 1/G by positivity)
      (show 0 < K by omega) hk
    rw [pt_grid] at h
    simpa [add_mul] using h
  | succ a ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, ← Nat.add_assoc]
    simp only [← Nat.add_assoc]
    refine realized_join (ih J) (ih (J+2^a)) ?_
    have h := rational_cut (D:=D) (i:=1) (j:=2) (by decide) (by decide) (hK.trans hk)
      (((J*K:ℕ):ℝ)/G) ((((J+2^a+2^a)*K:ℕ):ℝ)/G)
    convert h using 1
    push_cast
    ring

/-- The sum of full grid optima on dyadically many blocks is realized
exactly by a finite recursive tree with rational fractions. -/
public theorem rational_tree (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) {D G K : ℕ}
    (hK : 2 ≤ K) (hk : K ≤ D) (hG : ∃ a : ℕ, G = 2^a * K) :
    ∃ T : Tree, T.Valid 0 0 1 ∧ T.Allowed (rationalCuts D) 0 1 ∧
      n * lossOf f X (T.bins 0 1) = ∑ J ∈ Finset.range (G/K),
        opt (cellCost f X (((J*K:ℕ):ℝ)/G) (1/G)) K := by
  obtain ⟨a,ha⟩ := hG
  have hk' : 0 < K := by omega
  have hg : 0 < G := by rw [ha]; positivity
  have h := realized_dyadic f X hg hK hk a 0
  have hq : G/K = 2^a := by rw [ha,Nat.mul_div_cancel _ hk']
  rw [hq]
  simp only [Nat.zero_mul,Nat.cast_zero,zero_div, Nat.zero_add,← ha,
    div_self (by positivity : (G:ℝ) ≠ 0)] at h
  exact h

end OracleCount.HaarRisk
