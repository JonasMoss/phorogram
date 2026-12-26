module

public import PilotFine.Step

/-! # Rounded profiles

A step function on 2^d blocks is rounded up to powers of two. With bounded mean square there are at
most exp(C 2^d) rounded functions. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open SharpRisk GridH1
variable {φ ψ p : ℝ → ℝ} {R : ℝ} {d K : ℕ}

theorem SlopeBound.mono (h : SlopeBound φ p) (hφ : SqInt φ) (hψ : SqInt ψ)
    (hle : ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ ψ x) : SlopeBound ψ p := fun x y hx hxy hy =>
  (h x y hx hxy hy).trans (intervalIntegral.integral_mono_on hxy (hφ.int _ _) (hψ.int _ _)
    fun z hz => hle z ⟨hx.trans hz.1, hz.2.trans hy⟩)

/-- Vectors of natural numbers with a bounded sum. -/
def profiles (α : Type) [Fintype α] (K : ℕ) : Finset (α → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (K+1)).filter fun κ => ∑ i, κ i ≤ K

theorem mem_profiles {α : Type} [Fintype α] {κ : α → ℕ} : κ ∈ profiles α K ↔ ∑ i, κ i ≤ K := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range_succ_iff.mpr ?_, h⟩⟩
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (κ j)) (Finset.mem_univ i)).trans h

theorem profiles_card (α : Type) [Fintype α] (K : ℕ) :
    ((profiles α K).card:ℝ) ≤ 2^(K+Fintype.card α) := by
  have h1 (κ : α → ℕ) (hκ : κ ∈ profiles α K) : (1:ℝ) ≤ 2^K*∏ i, (1/2:ℝ)^κ i := by
    rw [Finset.prod_pow_eq_pow_sum]
    have h2 := mem_profiles.mp hκ
    calc (1:ℝ) = 2^K*(1/2)^K := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2) (by positivity)
  calc ((profiles α K).card:ℝ) = ∑ _κ ∈ profiles α K, (1:ℝ) := by simp
    _ ≤ ∑ κ ∈ profiles α K, 2^K*∏ i, (1/2:ℝ)^κ i := Finset.sum_le_sum h1
    _ ≤ ∑ κ ∈ Fintype.piFinset fun _ : α => Finset.range (K+1), 2^K*∏ i, (1/2:ℝ)^κ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = 2^K*∏ _i : α, ∑ k ∈ Finset.range (K+1), (1/2:ℝ)^k := by
      rw [← Finset.mul_sum, Finset.prod_univ_sum]
    _ ≤ 2^K*∏ _i : α, (2:ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.prod_const, Finset.prod_const]
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ _
      have := geom_sum_mul (1/2:ℝ) (K+1)
      have : (0:ℝ) < (1/2)^(K+1) := by positivity
      linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, pow_add]

/-- The step function of a rounded profile. -/
def profileFun (d : ℕ) (κ : Fin (2^d) → ℕ) : ℝ → ℝ :=
  blockFun d fun i => if h : i < 2^d then 2^κ ⟨i, h⟩ else 0

theorem round_up (x : ℝ) : ∃ k : ℕ, x ≤ 2^k ∧ ((2:ℝ)^k)^2 ≤ 1+4*x^2 := by
  rcases le_total x 1 with h | h
  · exact ⟨0, by simpa using h, by rw [pow_zero]; nlinarith [sq_nonneg x]⟩
  · obtain ⟨k, h1, h2⟩ := exists_nat_pow_near h (show (1:ℝ) < 2 by norm_num)
    refine ⟨k+1, h2.le, ?_⟩
    have h3 : ((2:ℝ)^k)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) h1 2
    calc ((2:ℝ)^(k+1))^2 = 4*((2:ℝ)^k)^2 := by ring
      _ ≤ _ := by linarith

/-- Every step function of mean square at most R is below that of a profile in `profiles`. -/
theorem exists_profile (d : ℕ) {a : ℕ → ℝ}
    (ha : ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d) (hK : (1+4*R)*2^d ≤ K) :
    ∃ κ ∈ profiles (Fin (2^d)) K, (∀ x ∈ Icc (0:ℝ) 1, blockFun d a x ≤ profileFun d κ x) ∧
      ∑ i ∈ Finset.range (2^d), (if h : i < 2^d then (2:ℝ)^κ ⟨i, h⟩ else 0)^2 ≤ (1+4*R)*2^d := by
  choose k hk1 hk2 using round_up
  let κ : Fin (2^d) → ℕ := fun i => k (a i)
  have hsum : ∑ i ∈ Finset.range (2^d), (if h : i < 2^d then (2:ℝ)^κ ⟨i, h⟩ else 0)^2 ≤
      (1+4*R)*2^d := by
    calc _ ≤ ∑ i ∈ Finset.range (2^d), (1+4*a i^2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [dite_eq_left (Finset.mem_range.mp hi)]
          exact hk2 _
      _ = 2^d+4*∑ i ∈ Finset.range (2^d), a i^2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ _ := by linarith
  refine ⟨κ, mem_profiles.mpr ?_, fun x hx => ?_, hsum⟩
  · have h1 : (∑ i, (κ i:ℝ)) ≤ ∑ i ∈ Finset.range (2^d),
        (if h : i < 2^d then (2:ℝ)^κ ⟨i, h⟩ else 0)^2 := by
      rw [Finset.sum_range]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [dite_eq_left i.isLt]
      have h2 : (κ i:ℝ) ≤ 2^κ i := by exact_mod_cast (Nat.lt_two_pow_self).le
      have h3 : (1:ℝ) ≤ 2^κ i := one_le_pow₀ (by norm_num)
      nlinarith
    have h2 := h1.trans (hsum.trans hK)
    exact_mod_cast h2
  · have h1 : cellOf d x < 2^d := by
      rcases hx.1.eq_or_lt with rfl | h
      · simp [cellOf]
      · exact cellOf_lt h hx.2
    change a (cellOf d x) ≤ if h : cellOf d x < 2^d then (2:ℝ)^κ ⟨cellOf d x, h⟩ else 0
    rw [dite_eq_left h1]
    exact hk1 _

end OracleCount.PilotFine
