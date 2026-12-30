module
public import GridCounts.StableVisitMatch
import Mathlib.Tactic

/-! # Paying for both traces and the flags

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the block density before the count cap. Increasing the skip
bound after the cap makes the added anchors fit the remaining budget.
A single bit per anchor of the first path records the chosen blocks.
-/

open Real Filter Finset
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_trace_budget {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∃ n > (0:ℝ), ∀ K : ℝ, ∃ P : ℕ, 0 < P ∧ K ≤ (P:ℝ) ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), let t := (1/u)^((1:ℝ)/5)
        ∀ {I : Finset ℕ} {j l : ℕ}, (I.card:ℝ) ≤ n*t → (j:ℝ) ≤ C*t →
          l ≤ 2*I.card + j/P + 1 → (l:ℝ) ≤ d*t := by
  refine ⟨d/8,by positivity,?_⟩
  intro K
  obtain ⟨P,hP⟩ := exists_nat_gt (max K (4*C/d))
  obtain ⟨hK,hP⟩ := max_lt_iff.mp hP
  have hp : 0 < (P:ℝ) := lt_trans (by positivity) hP
  refine ⟨P,Nat.cast_pos.mp hp,hK.le,?_⟩
  filter_upwards [stable_large_scale.eventually_ge_atTop (2/d),self_mem_nhdsWithin]
    with u hu hu' t I j l hi hj hl
  change 0 < u at hu'
  have ht : 0 < t := by unfold t; positivity
  have h₁ : 2 ≤ d*t := (div_le_iff₀' hd).mp hu
  have h₂ : ((j/P:ℕ):ℝ) ≤ d*t/4 := by
    refine (Nat.cast_div_le.trans (div_le_div_of_nonneg_right hj hp.le)).trans ?_
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hP).le ht.le]
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr hl
  push_cast at h₃
  linarith only [hi,h₁,h₂,h₃]

theorem visit_flag_budget {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ d > (0:ℝ), ∀ {t : ℝ} {l r : ℕ}, 0 < t → (l:ℝ) ≤ d*t → (r:ℝ) ≤ d*t →
      ((l+r:ℕ):ℝ) ≤ δ*t ∧ (Fintype.card (Finset (Fin l)):ℝ) ≤ Real.exp (ρ*t) := by
  refine ⟨min ρ (δ/2),lt_min hρ (half_pos hδ),?_⟩
  intro t l r ht hl hr
  constructor
  · rw [Nat.cast_add]
    linarith only [hl,hr,mul_le_mul_of_nonneg_right (min_le_right ρ (δ/2)) ht.le]
  rw [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  refine (pow_le_pow_left₀ (by norm_num) h l).trans ?_
  rw [← exp_natCast_mul,mul_one]
  exact exp_le_exp.mpr (hl.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le))

end OracleCount.GridCone
