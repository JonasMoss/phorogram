module
public import GridCounts.WindowChainWeight
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Exponential bound for chains with bounded total level

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The first state
is fixed. If every length lies between one grid cell and S, removing
the endpoint weights costs at most √(L S) once for the entire chain.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α : Type*} [Fintype α] {P : ℕ → α → α → ℝ} {len : α → ℝ}
  {L S : ℝ} {s : ℕ}

/-- Sum of the products of the transitions over every continuation of
a fixed initial state, under a total level budget. -/
def chainMass (P : ℕ → α → α → ℝ) (a : α) (s m : ℕ) : ℝ :=
  ∑ v : LevelChain α s m with chainLevel v ≤ s, chainProduct P a v

theorem DyadicRows.chain_bound (h : DyadicRows P len s)
    (hP : ∀ k a b, 0 ≤ P k a b) (hL : 0 < L)
    (hl : ∀ b, 1/L ≤ len b) (hu : ∀ b, len b ≤ S) (a : α) (m : ℕ) :
    chainMass P a s m ≤ √(L*S) * (16^s * (1/8)^m) := by
  have hp (b : α) : 0 < len b := lt_of_lt_of_le (by positivity) (hl b)
  have hw : 1 / √(len a) ≤ √L := by
    rw [one_div,← sqrt_inv]
    exact sqrt_le_sqrt (by simpa [one_div] using
      one_div_le_one_div_of_le (show 0 < 1/L by positivity) (hl a))
  calc
    _ ≤ √S * ∑ v : LevelChain α s m with chainLevel v ≤ s,
        chainProduct P a v / √(len (chainState a v (Fin.last m))) := by
      rw [chainMass,mul_sum]
      refine sum_le_sum fun v _ => ?_
      let b := chainState a v (Fin.last m)
      have hb := sqrt_pos.mpr (hp b)
      exact le_trans (mul_div_cancel₀ (chainProduct P a v) hb.ne').symm.le
        (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hu b))
          (div_nonneg (chainProduct_nonneg hP a v) hb.le))
    _ ≤ √S * (16^s * (1/8)^m / √(len a)) :=
      mul_le_mul_of_nonneg_left (h.weighted_chains hP a m) (sqrt_nonneg _)
    _ ≤ _ := by
      rw [sqrt_mul hL.le,show 16^s * (1/8:ℝ)^m / √(len a) =
        16^s * (1/8:ℝ)^m * (1 / √(len a)) by ring]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity))
        (sqrt_nonneg S)).trans_eq (by ring)

/-- There are m transitions after the given first bin. The sum includes
all choices of levels with sum at most s, including the zero level. -/
theorem DyadicRows.chain_exp (h : DyadicRows P len s)
    (hP : ∀ k a b, 0 ≤ P k a b) (hL : 0 < L)
    (hl : ∀ b, 1/L ≤ len b) (hu : ∀ b, len b ≤ S) (a : α) (m : ℕ) :
    chainMass P a s m ≤ √(L*S) * exp (log 16 * s - 2*m) := by
  refine (h.chain_bound hP hL hl hu a m).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  have he : exp 2 ≤ 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_lt_d9,exp_pos 1]
  rw [exp_sub,mul_comm (log 16),mul_comm 2,exp_natCast_mul,exp_natCast_mul,
    exp_log (by norm_num),div_pow,one_pow,mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le he m)

end OracleCount.GridCone
