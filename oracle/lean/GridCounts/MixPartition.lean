module
public import GridCounts.LongMean
import Mathlib.Tactic

/-! # Subdivision into steep and flat intervals

For oracle/notes/ratio-one-general.md, §2. Use a fixed mesh on which
the derivative oscillates by less than δ. If some interior slope has
magnitude greater than 2δ, all interior slopes have the same sign and
magnitude at least δ.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem mixed_subdivision {f : ℝ → ℝ} {δ : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i : ℕ, i < N →
      BoundedSlope ((i:ℝ)/N) (((i:ℝ)+1)/N) (2*δ) f ∨
      SteepOn ((i:ℝ)/N) (((i:ℝ)+1)/N) δ f := by
  have hc := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) δ hd
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  let N := m+1
  have hn : 0 < (N:ℝ) := by unfold N; positivity
  have hmesh : 1/(N:ℝ) < ε := by simpa [N] using hm
  refine ⟨N,Nat.succ_pos m,?_⟩
  intro i hi
  let l := (i:ℝ)/N
  let r := ((i:ℝ)+1)/N
  have hl : 0 ≤ l := by unfold l; positivity
  have hr : r ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast (show i+1 ≤ N from hi))
  have hsub := Icc_subset_Icc hl hr
  have hsub' := Ioo_subset_Ioo hl hr
  have hcont := hf.continuousOn.mono hsub
  have hdiff := (hf.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hsub)
  by_cases hflat : ∀ t ∈ Ioo l r, |deriv f t| ≤ 2*δ
  · exact Or.inl ⟨by positivity,hcont,hdiff,hflat⟩
  push Not at hflat
  obtain ⟨t,ht,hs⟩ := hflat
  have hw : r-l < ε := by unfold r l; rw [← sub_div,add_sub_cancel_left]; exact hmesh
  have hosc (x) (hx : x ∈ Ioo l r) : |deriv f x - deriv f t| < δ := by
    have hxt : dist x t < ε := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith only [ht.1,ht.2,hx.1,hx.2,hw]
    have hx' := hsub' hx
    have ht' := hsub' ht
    have hd' := he x (Ioo_subset_Icc_self hx') t (Ioo_subset_Icc_self ht') hxt
    rw [Real.dist_eq,derivWithin_of_mem_nhds (Icc_mem_nhds hx'.1 hx'.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)] at hd'
    exact hd'
  refine Or.inr ⟨hcont,hdiff,?_⟩
  rcases lt_abs.mp hs with hp|hp
  · left
    intro x hx
    linarith only [hp,(abs_lt.mp (hosc x hx)).1]
  · right
    intro x hx
    linarith only [hp,(abs_lt.mp (hosc x hx)).2]

end OracleCount.GridCone
