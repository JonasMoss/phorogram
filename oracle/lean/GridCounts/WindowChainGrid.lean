module
public import GridCounts.WindowChain
public import GridCounts.WindowWeightNatural
import Mathlib.Tactic

/-! # From individual grid intervals to a sum over chains

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Several states
may have the same length. Group transitions by the next length before
using the interval estimate. The cutoff is simultaneous over finite
state spaces, transition matrices, budgets and bounded prices.
-/

open Real Finset Filter Asymptotics
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- At level k, both bins must fit the cutoff. For a fixed current
state, the total transition coefficient to all next states of a given
length is bounded by the interval estimate at that length. -/
def GridTransitions {α : Type*} [Fintype α] (P : ℕ → α → α → ℝ) (cells : α → ℕ)
    (s : ℕ) (L c C M β t : ℝ) : Prop :=
  ∀ k ≤ s, ∀ a, let x := c*(2:ℝ)^k*L^(-(2:ℝ)/5)
    (∀ b, P k a b ≠ 0 → (cells a:ℝ)/L ≤ x ∧ (cells b:ℝ)/L ≤ x) ∧
    ∀ j ∈ range ⌊L*x⌋₊, let y := ((j+1:ℕ):ℝ)/L
      ∑ b with cells b = j+1, P k a b ≤
        C*(2*transitionRadius M β L ((cells a:ℝ)/L) y+t)/√y

private theorem group_grid_lengths {α : Type*} [Fintype α] {cells : α → ℕ}
    {L x : ℝ} (hL : 0 < L) (hcells : ∀ b, 0 < cells b) (R : α → ℝ)
    (hcut : ∀ b, R b ≠ 0 → (cells b:ℝ)/L ≤ x) :
    ∑ b, R b / √((cells b:ℝ)/L) =
      ∑ j ∈ range ⌊L*x⌋₊, (∑ b with cells b = j+1, R b) / √(((j+1:ℕ):ℝ)/L) := by
  simp_rw [sum_div,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases hr : R b = 0
  · simp [hr]
  have hb := hcells b
  have hj : cells b-1 ∈ range ⌊L*x⌋₊ := by
    have hle : cells b ≤ ⌊L*x⌋₊ := Nat.le_floor (by
      rw [mul_comm]
      exact (div_le_iff₀ hL).mp (hcut b hr))
    rw [mem_range]
    omega
  rw [sum_eq_single_of_mem _ hj]
  · simp [Nat.sub_add_cancel (show 1 ≤ cells b by omega)]
  · intro i _ hi
    exact ite_eq_right (by omega)

/-- The fixed-state bound for all sufficiently large grid indices. It
is conditional on the one-step interval bound in GridTransitions. -/
theorem chain_exp_eventually {ι : Type*} {F : Filter ι} {L T : ι → ℝ}
    (hL : Tendsto L F atTop) (hT : ∀ᶠ i in F, 0 < T i)
    (hsmall : (fun i => (L i)^((4:ℝ)/5)*log (L i)) =o[F] T)
    {C : ℝ} (hC : 0 ≤ C) (M B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in F,
      ∀ {α : Type*} [Fintype α] {P : ℕ → α → α → ℝ} {cells : α → ℕ} {s : ℕ} {S β t : ℝ},
        |β| ≤ B → 0 ≤ t → t ≤ 1/T i → (∀ b, 0 < cells b) →
        (∀ b, (cells b:ℝ)/L i ≤ S) → (∀ k a b, 0 ≤ P k a b) →
        GridTransitions P cells s (L i) c C M β t → ∀ a m,
          chainMass P a s m ≤ √(L i*S) * exp (log 16 * s - 2*m) := by
  obtain ⟨c,hc,hc1,he⟩ := weighted_natural_eventually hL hT hsmall hC M B
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [he,hL.eventually_gt_atTop 0] with i hrow hi
  intro α _ P cells s S β t hβ ht ht1 hcells hu hP hstep a m
  have hl (b) : 1/L i ≤ (cells b:ℝ)/L i :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcells b) hi.le
  suffices h : DyadicRows P (fun b => (cells b:ℝ)/L i) s from h.chain_exp hP hi hl hu a m
  intro k hk b
  obtain ⟨hcut,hint⟩ := hstep k hk b
  by_cases h : ∃ d, P k b d ≠ 0
  · obtain ⟨d,hd⟩ := h
    rw [group_grid_lengths hi hcells (P k b) (fun z hz => (hcut z hz).2)]
    exact hrow hβ ht ht1 (one_le_pow₀ (by norm_num))
      (lt_of_lt_of_le (by positivity) (hl b)) (hcut d hd).1
      (P := fun j => ∑ z with cells z = j, P k b z) hint
  · push Not at h
    simp only [h,zero_div,sum_const_zero]
    positivity

end OracleCount.GridCone
