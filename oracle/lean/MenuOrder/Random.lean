import Mathlib

/-! # Taking away points one after the other, in random order

If the sum over k of the change `a (S \ k) - a (S ∪ k)` is at most C for every set S, then
`a ∅ - a O ≤ C`. Keep every point with probability p: the derivative of the mean of a in p is minus
the mean of the sum. -/

open Set
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.MenuOrder

variable {ι : Type*} [DecidableEq ι]

/-- The mean of a over the random subset of O that keeps each point with probability p. -/
def keep (p : ℝ) (O : Finset ι) (a : Finset ι → ℝ) : ℝ :=
  ∑ S ∈ O.powerset, p^S.card * (1-p)^(O.card - S.card) * a S

theorem keep_insert (p : ℝ) {O : Finset ι} {x : ι} (hx : x ∉ O) (a : Finset ι → ℝ) :
    keep p (insert x O) a = (1-p) * keep p O a + p * keep p O (fun S => a (insert x S)) := by
  unfold keep
  rw [Finset.sum_powerset_insert hx, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have h := Finset.card_le_card (Finset.mem_powerset.1 hS)
    rw [Finset.card_insert_of_notMem hx, Nat.sub_add_comm h, pow_succ]; ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hS' : x ∉ S := fun h => hx (Finset.mem_powerset.1 hS h)
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hS',
      Nat.add_sub_add_right, pow_succ]; ring

theorem keep_add (p : ℝ) (O : Finset ι) (a b : Finset ι → ℝ) :
    keep p O (fun S => a S + b S) = keep p O a + keep p O b := by
  unfold keep; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem keep_sub (p : ℝ) (O : Finset ι) (a b : Finset ι → ℝ) :
    keep p O (fun S => a S - b S) = keep p O a - keep p O b := by
  unfold keep; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem keep_congr (p : ℝ) (O : Finset ι) {a b : Finset ι → ℝ} (h : ∀ S ⊆ O, a S = b S) :
    keep p O a = keep p O b :=
  Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.1 hS)]

theorem keep_deriv (p : ℝ) (O : Finset ι) (a : Finset ι → ℝ) :
    HasDerivAt (fun p => keep p O a)
      (-keep p O fun S => ∑ k ∈ O, (a (S.erase k) - a (insert k S))) p := by
  induction O using Finset.induction_on generalizing a with
  | empty =>
    simp only [keep, Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty, mul_zero,
      Finset.card_empty, pow_zero, one_mul, neg_zero, Nat.sub_self]
    exact hasDerivAt_const p _
  | insert x O hx ih =>
    have e : (fun p => keep p (insert x O) a) = fun p =>
        (1-p) * keep p O a + p * keep p O (fun S => a (insert x S)) := by
      funext p; exact keep_insert p hx a
    rw [e]
    have h1 := (((hasDerivAt_id p).const_sub 1).mul (ih a)).add
      ((hasDerivAt_id p).mul (ih fun S => a (insert x S)))
    refine h1.congr_deriv ?_
    rw [keep_insert p hx]
    have e1 : keep p O (fun S => ∑ k ∈ insert x O, (a (S.erase k) - a (insert k S))) =
        (keep p O a - keep p O fun S => a (insert x S)) +
          keep p O fun S => ∑ k ∈ O, (a (S.erase k) - a (insert k S)) := by
      rw [← keep_sub, ← keep_add]
      refine keep_congr p O fun S hS => ?_
      rw [Finset.sum_insert hx, Finset.erase_eq_of_notMem fun h => hx (hS h)]
    have e2 : keep p O (fun S => ∑ k ∈ insert x O, (a ((insert x S).erase k) -
          a (insert k (insert x S)))) =
        (keep p O a - keep p O fun S => a (insert x S)) +
          keep p O fun S => ∑ k ∈ O, (a (insert x (S.erase k)) - a (insert x (insert k S))) := by
      rw [← keep_sub, ← keep_add]
      refine keep_congr p O fun S hS => ?_
      rw [Finset.sum_insert hx, Finset.erase_insert fun h => hx (hS h), Finset.insert_idem]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.erase_insert_of_ne (fun h : x = k => hx (by rw [h]; exact hk)), Finset.insert_comm]
    rw [e1, e2]
    simp only [id]
    ring

theorem keep_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (O : Finset ι) {a : Finset ι → ℝ} {C : ℝ}
    (h : ∀ S ⊆ O, a S ≤ C) : keep p O a ≤ C := by
  have h2 : keep p O a ≤ keep p O fun _ => C := Finset.sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.1 hS))
      (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _))
  refine h2.trans (le_of_eq ?_)
  unfold keep
  rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow]
  simp

/-- **Taking away all points.** -/
theorem drop_all (O : Finset ι) (a : Finset ι → ℝ) {C : ℝ}
    (h : ∀ S ⊆ O, ∑ k ∈ O, (a (S.erase k) - a (insert k S)) ≤ C) : a ∅ - a O ≤ C := by
  have h0 : keep 0 O a = a ∅ := by
    unfold keep
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [zero_pow (Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS))]; ring
    · intro h; exact absurd (Finset.empty_mem_powerset O) h
  have h1 : keep 1 O a = a O := by
    unfold keep
    rw [Finset.sum_eq_single O]
    · simp
    · intro S hS hne
      have := Finset.card_lt_card (lt_of_le_of_ne (Finset.mem_powerset.1 hS) hne)
      rw [sub_self, zero_pow (by omega)]; ring
    · intro h; exact absurd (Finset.mem_powerset_self O) h
  obtain ⟨p, hp, e⟩ := exists_hasDerivAt_eq_slope (fun p => keep p O a) _ zero_lt_one
    (fun p _ => (keep_deriv p O a).continuousAt.continuousWithinAt) fun p _ => keep_deriv p O a
  have h2 := keep_mono hp.1.le hp.2.le O h
  simp only [h0, h1, sub_zero, div_one] at e
  linarith

end OracleCount.MenuOrder
