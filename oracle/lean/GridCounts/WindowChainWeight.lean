module
public import GridCounts.WindowChainProduct
import Mathlib.Tactic

/-! # Summing the dyadic levels of a chain

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Divide the level k
matrix by 16^k. Its weighted row sum is at most (1/2)^k / 16 times the
initial weight, so summing all levels costs at most 1/8 per transition.
On chains with level sum at most s the division costs at most 16^s in all.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α : Type*} [Fintype α] {s m : ℕ} {P : ℕ → α → α → ℝ} {len : α → ℝ}

/-- The conclusion of weighted_level_eventually at Y = 2^k, grouped
by state. Ineligible transitions can be assigned coefficient zero. -/
def DyadicRows (P : ℕ → α → α → ℝ) (len : α → ℝ) (s : ℕ) : Prop :=
  ∀ k ≤ s, ∀ a, ∑ b, P k a b / √(len b) ≤
    ((2:ℝ)^k)^2*√((2:ℝ)^k)/16 / √(len a)

private theorem dyadic_geometric (k : ℕ) :
    ((2:ℝ)^k)^2*√((2:ℝ)^k)/16 / 16^k ≤ (1/2:ℝ)^k / 16 := by
  have h : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hs : √((2:ℝ)^k) ≤ (2:ℝ)^k := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) (by norm_num)) (by positivity)).trans_eq ?_
  rw [← pow_succ,← pow_mul,mul_comm k,pow_mul,div_right_comm,← div_pow]
  norm_num

private theorem DyadicRows.sum_div (h : DyadicRows P len s) (a : α) :
    ∑ e : Fin (s+1) × α, P e.1.val a e.2 / 16^e.1.val * (1 / √(len e.2)) ≤
      1/8 * (1 / √(len a)) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ k : Fin (s+1), (1/2:ℝ)^k.val * (1/16 / √(len a)) := by
      refine sum_le_sum fun k _ => ?_
      simp only [mul_one_div]
      simp_rw [div_right_comm _ ((16:ℝ)^k.val)]
      rw [← Finset.sum_div]
      refine (div_le_div_of_nonneg_right (h k.val (by omega) a) (by positivity)).trans ?_
      rw [div_right_comm,← mul_div_assoc,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (dyadic_geometric k.val) (sqrt_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j)]
      have hsum : ∑ j ∈ range (s+1), (1/2:ℝ)^j ≤ 2 := by
        linarith only [geom_sum_mul (1/2:ℝ) (s+1),show 0 ≤ (1/2:ℝ)^(s+1) by positivity]
      exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

omit [Fintype α] in
theorem chainProduct_nonneg (hP : ∀ k a b, 0 ≤ P k a b) (a : α) (v : LevelChain α s m) :
    0 ≤ chainProduct P a v := prod_nonneg fun _ _ => hP _ _ _

/-- The cost of all chains starting at a with m transitions and total
level at most s, retaining only the terminal inverse-root weight. -/
theorem DyadicRows.weighted_chains (h : DyadicRows P len s)
    (hP : ∀ k a b, 0 ≤ P k a b) (a : α) (m : ℕ) :
    ∑ v : LevelChain α s m with chainLevel v ≤ s,
      chainProduct P a v / √(len (chainState a v (Fin.last m))) ≤
        16^s * (1/8)^m / √(len a) := by
  let Q : ℕ → α → α → ℝ := fun k b c => P k b c / 16^k
  have hQ : ∀ k b c, 0 ≤ Q k b c := fun k b c =>
    div_nonneg (hP k b c) (by positivity)
  have hs := chainProduct_sum (P := Q) (W := fun b => 1 / √(len b))
    (by norm_num : (0:ℝ) ≤ 1/8) hQ h.sum_div a m
  calc
    _ ≤ ∑ v : LevelChain α s m with chainLevel v ≤ s, 16^s *
        (chainProduct Q a v * (1 / √(len (chainState a v (Fin.last m))))) := by
      refine sum_le_sum fun v hv => ?_
      have he : chainProduct Q a v = chainProduct P a v / 16^chainLevel v := by
        unfold chainProduct Q chainLevel
        rw [prod_div_distrib,prod_pow_eq_pow_sum]
      rw [he,mul_one_div,← mul_div_assoc,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hv).2) (chainProduct_nonneg hP a v)
    _ ≤ ∑ v : LevelChain α s m, 16^s *
        (chainProduct Q a v * (1 / √(len (chainState a v (Fin.last m))))) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => ?_
      have := chainProduct_nonneg hQ a v
      positivity
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

end OracleCount.GridCone
