module

public import Count.Tube
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter Set
open scoped Classical
@[expose] public section
namespace OracleCount.Tube

noncomputable section

/-! The event `bad n` is failure at positive integer level `n+1`. The
events need neither be nested nor independent. Choose one successful level
for the *whole* family, without taking a measurable supremum over curves. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C A : ℝ} (bad : ℕ → Set Ω)

omit [MeasurableSpace Ω] in
lemma level_exists (ω : Ω) :
    ∃ n, ω ∉ bad n ∨ ω ∈ ⋂ k, bad k := by
  by_cases h : ω ∈ ⋂ k, bad k
  · exact ⟨0, Or.inr h⟩
  rw [mem_iInter] at h
  obtain ⟨n, hn⟩ := not_forall.mp h
  exact ⟨n, Or.inl hn⟩

/-- Index of first success, set to zero on the null event of total failure. -/
def firstGood (ω : Ω) : ℕ := Nat.find (level_exists bad ω)

lemma firstGood_measurable (hm : ∀ n, MeasurableSet (bad n)) :
    Measurable (firstGood bad) := by
  apply measurable_find (level_exists bad)
  intro k
  exact (hm k).compl.union (MeasurableSet.iInter hm)

lemma firstGood_success (ht : ∀ n : ℕ, μ.real (bad n) ≤ C * Real.exp (-((n:ℝ)+1))) :
    ∀ᵐ ω ∂μ, ω ∉ bad (firstGood bad ω) := by
  have lim : Tendsto (fun n : ℕ => C * Real.exp (-((n:ℝ)+1))) atTop (nhds 0) := by
    have ht' : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht')
    simpa [Function.comp_def] using h.const_mul C
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto' lim
  intro n
  refine (measureReal_mono ?_).trans (ht n)
  intro ω h
  have hs : ω ∉ bad (firstGood bad ω) ∨ ω ∈ ⋂ k, bad k := Nat.find_spec (level_exists bad ω)
  exact mem_iInter.mp (hs.resolve_left h) n

lemma firstGood_tail {n : ℕ} (ht : ∀ k : ℕ, μ.real (bad k) ≤ C * Real.exp (-((k:ℝ)+1))) :
    μ.real {ω | n < firstGood bad ω} ≤ C * Real.exp (-((n:ℝ)+1)) := by
  refine (measureReal_mono ?_).trans (ht n)
  intro ω h
  by_contra hn
  exact Nat.find_min (level_exists bad ω) (show n < firstGood bad ω from h) (Or.inl hn)

/-- The exponent 12 comes from absorbing the 5/6 power in `bootstrap`. -/
def envelope (A : ℝ) (ω : Ω) : ℝ := A * ((firstGood bad ω : ℝ) + 1)^12

lemma envelope_measurable (hm : ∀ n, MeasurableSet (bad n)) (A : ℝ) :
    Measurable (envelope bad A) :=
  (measurable_of_countable (fun n : ℕ => A * ((n : ℝ) + 1)^12)).comp
    (firstGood_measurable bad hm)

omit [MeasurableSpace Ω] in
lemma envelope_ge_one (hA : 1 ≤ A) (ω : Ω) : 1 ≤ envelope bad A ω :=
  one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))

/-- No countability or measurability of the family is required. -/
theorem envelope_dominates {ι : Ω → Type*} (r : ∀ ω, ι ω → ℝ)
    (ht : ∀ n : ℕ, μ.real (bad n) ≤ C * Real.exp (-((n:ℝ)+1)))
    (h : ∀ n : ℕ, ∀ ω ∉ bad n, ∀ i, r ω i ≤ A * ((n : ℝ)+1)^12) :
    ∀ᵐ ω ∂μ, ∀ i, r ω i ≤ envelope bad A ω := by
  filter_upwards [firstGood_success bad ht] with ω hω
  exact h _ ω hω

/-- The fiber at index `n` has mass at most `(1+C) exp(-n)`. Writing
the exponential with index `n+1` exposes a polynomial times a geometric series. -/
def momentTerm (C A : ℝ) (k n : ℕ) : ℝ :=
  ((1+C) * Real.exp 1 * A^k) *
    (((n+1 : ℕ) : ℝ)^(12*k) * (Real.exp (-1))^(n+1))

private lemma momentTerm_summable (C A : ℝ) (k : ℕ) : Summable (momentTerm C A k) := by
  have h : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    norm_num
  have hs : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^(12*k) * Real.exp (-1)^(n+1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(12*k) * Real.exp (-1)^n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one (12*k) h)
  exact hs.mul_left ((1+C) * Real.exp 1 * A^k)

/-- A deterministic upper bound depending only on the two constants and moment order. -/
def momentBound (C A : ℝ) (k : ℕ) : ℝ := ∑' n, momentTerm C A k n

private lemma fiber_bound (hC : 0 ≤ C) (hA : 0 ≤ A)
    (ht : ∀ n : ℕ, μ.real (bad n) ≤ C * Real.exp (-((n:ℝ)+1))) (k n : ℕ) :
    μ.real (firstGood bad ⁻¹' {n}) * (A * ((n:ℝ)+1)^12)^k ≤ momentTerm C A k n := by
  have hm : μ.real (firstGood bad ⁻¹' {n}) ≤ (1+C) * Real.exp (-(n:ℝ)) := by
    cases n with
    | zero =>
      simpa using (measureReal_le_one (μ := μ) (s := firstGood bad ⁻¹' {0})).trans
        (le_add_of_nonneg_right hC)
    | succ n =>
      rw [Nat.cast_succ]
      refine le_trans ((measureReal_mono ?_).trans (firstGood_tail bad (n := n) ht)) ?_
      · intro ω h
        show n < firstGood bad ω
        rw [show firstGood bad ω = n+1 from h]
        exact Nat.lt_succ_self _
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (A * ((n:ℝ)+1)^12)^k)).trans_eq
  have hexp : Real.exp (-(n:ℝ)) = Real.exp 1 * Real.exp (-1)^(n+1) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Nat.cast_succ]
    congr 1
    ring
  rw [hexp, momentTerm, Nat.cast_succ, mul_pow, ← pow_mul]
  ring

/-- Every fixed integer moment has a bound uniform in the family, events,
and jump size when `C` and `A` are fixed. -/
theorem envelope_moment (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hm : ∀ n, MeasurableSet (bad n))
    (ht : ∀ n : ℕ, μ.real (bad n) ≤ C * Real.exp (-((n:ℝ)+1))) (k : ℕ) :
    Integrable (fun ω => envelope bad A ω ^ k) μ ∧
      (∫ ω, envelope bad A ω ^ k ∂μ) ≤ momentBound C A k := by
  let f := fun ω => envelope bad A ω ^ k
  let s := fun n => firstGood bad ⁻¹' {n}
  let w := fun n : ℕ => (A * ((n:ℝ)+1)^12)^k
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (measurableSet_singleton n).preimage (firstGood_measurable bad hm)
  have hu : ⋃ n, s n = univ := eq_univ_of_forall fun ω =>
    mem_iUnion.mpr ⟨firstGood bad ω, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro n l hnl
    exact disjoint_left.mpr fun _ hn hl => hnl
      ((show firstGood bad _ = n from hn).symm.trans hl)
  have heq (n : ℕ) : EqOn f (fun _ => w n) (s n) := by
    intro ω h
    unfold f envelope w
    rw [show firstGood bad ω = n from h]
  have hf (n : ℕ) : IntegrableOn f (s n) μ :=
    (integrableOn_congr_fun (heq n) (hs n)).mpr (integrable_const _)
  have hi (n : ℕ) : (∫ ω in s n, f ω ∂μ) = μ.real (s n) * w n := by
    rw [setIntegral_congr_fun (hs n) (heq n), setIntegral_const, smul_eq_mul]
  have hpos (ω : Ω) : 0 ≤ f ω := by unfold f envelope; positivity
  have hle (n : ℕ) : (∫ ω in s n, f ω ∂μ) ≤ momentTerm C A k n := by
    rw [hi n]
    exact fiber_bound bad hC hA ht k n
  have hsum := Summable.of_nonneg_of_le (fun _ => integral_nonneg hpos) hle
    (momentTerm_summable C A k)
  have hint : IntegrableOn f (⋃ n, s n) μ := by
    apply integrableOn_iUnion_of_summable_integral_norm hf
    simpa only [Real.norm_of_nonneg (hpos _)] using hsum
  have hfull := integral_iUnion hs hd hint
  rw [hu, setIntegral_univ] at hfull
  rw [hu, integrableOn_univ] at hint
  exact ⟨hint, hfull.le.trans (hsum.tsum_le_tsum hle (momentTerm_summable C A k))⟩

/-- Simultaneous fourth-moment envelope. The required good-event estimate
can be supplied by `uniform_tube_bound` with `y = n+1`. -/
theorem exists_envelope_fourth {ι : Ω → Type*} (r : ∀ ω, ι ω → ℝ)
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hm : ∀ n, MeasurableSet (bad n))
    (ht : ∀ n : ℕ, μ.real (bad n) ≤ C * Real.exp (-((n:ℝ)+1)))
    (h : ∀ n : ℕ, ∀ ω ∉ bad n, ∀ i, r ω i ≤ A * ((n : ℝ)+1)^12) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ ω, 1 ≤ Q ω) ∧
      Integrable (fun ω => Q ω ^ 4) μ ∧ (∫ ω, Q ω ^ 4 ∂μ) ≤ momentBound C A 4 ∧
      ∀ᵐ ω ∂μ, ∀ i, r ω i ≤ Q ω := by
  obtain ⟨hi, hb⟩ := envelope_moment bad hC (zero_le_one.trans hA) hm ht 4
  exact ⟨envelope bad A, envelope_measurable bad hm A, envelope_ge_one bad hA,
    hi, hb, envelope_dominates bad r ht h⟩

/-- At one integer level, require the same base and increment bounds as
`uniform_tube_bound`. The path budget and chain witnesses need not be
chosen measurably. -/
def chainControl {ι : Type*} {ε : ℝ} (P : ι → Path ε) (K y : ℝ) : Prop :=
  ∃ (H : ℝ) (M : ι → ℕ → ℝ) (level : ι → ℕ),
    0 ≤ H ∧ (∀ i, (P i).total ≤ H) ∧ (∀ i, M i (level i) = (P i).integral) ∧
    (∀ i, (P i).cost + |M i 0| ≤ K*y^2) ∧
    (∀ i, ∀ j < level i, |M i (j+1) - M i j| ≤
      K*y^2 * (peak P)^(5/6:ℝ) * (1 + ((j+1 : ℕ) : ℝ))^3 *
      ((1/2 : ℝ) ^ (1/6 : ℝ))^(j+1))

/-- The dyadic tube envelope conditional on the simultaneous chain estimates.
If the same `K` and `C` work for each `ε`, this fourth moment bound is uniform
in `ε`, even if the index set depends on the realized path. -/
theorem exists_tube_envelope {ι : Ω → Type*} {K ε : ℝ} (P : ∀ ω, ι ω → Path ε)
    (he : 0 < ε) (hK : 1 ≤ K) (hC : 0 ≤ C) (hm : ∀ n, MeasurableSet (bad n))
    (ht : ∀ n : ℕ, μ.real (bad n) ≤ C * Real.exp (-((n:ℝ)+1)))
    (hc : ∀ n : ℕ, ∀ ω ∉ bad n, chainControl (P ω) K ((n:ℝ)+1)) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ ω, 1 ≤ Q ω) ∧
      Integrable (fun ω => Q ω ^ 4) μ ∧
      (∫ ω, Q ω ^ 4 ∂μ) ≤ momentBound C ((2 * (chainFactor*K))^6) 4 ∧
      ∀ᵐ ω ∂μ, ∀ i, (P ω i).ratio ≤ Q ω := by
  have hA : 1 ≤ (2 * (chainFactor*K))^6 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le chainFactor_ge_one hK))
  apply exists_envelope_fourth bad (fun ω i => (P ω i).ratio) hC hA hm ht
  intro n ω hω
  obtain ⟨H, M, level, hH, htot, hM, hbase, hinc⟩ := hc n ω hω
  exact uniform_tube_bound (P ω) he hH htot M level hM hK
    (le_add_of_nonneg_left (Nat.cast_nonneg n)) hbase hinc

end
end OracleCount.Tube

