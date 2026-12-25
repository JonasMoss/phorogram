module

public import TameBins.SureWeakStep
public import TameBins.SureBlow
public import TameBins.SureInterface
public import TameBins.SureRates
import Mathlib.Tactic

/-!
# Majorants that one observation changes little

`Price D f n S T c M`: the number of bins that meet `S` has a majorant `U` with mean at most `c`, off
an event with probability at most `n⁻² ∫ M 1_T f`. If one observation moves from `x` to `y`, then `U`
changes by at most `n ^ (1 / 8) (M 1_T x + M 1_T y)`. All three bounds add. So a small mean gives a
bound off a very rare event (`Price.allBut`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount

variable {f : ℝ → ℝ} {D S S' T T' T'' : Set ℝ} {n : ℕ} {c c' M M' M'' : ℝ}

def cut (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 8 : ℝ)

theorem cut_nonneg (n : ℕ) : 0 ≤ cut n := by unfold cut; positivity

theorem one_le_cut (hn : 0 < n) : 1 ≤ cut n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- The weight `M` on `T`. -/
abbrev wt (T : Set ℝ) (M : ℝ) : ℝ → ℝ := T.indicator fun _ => M

/-- One observation in `T` changes `U` by at most `M n ^ (1 / 8)`. -/
def Local (n : ℕ) (T : Set ℝ) (M : ℝ) (U : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ i X Y, (∀ j, j ≠ i → X j = Y j) → U X ≤ U Y + cut n * (wt T M (X i) + wt T M (Y i))

def Price (D : Set ℝ) (f : ℝ → ℝ) (n : ℕ) (S T : Set ℝ) (c M : ℝ) : Prop :=
  MeasurableSet T ∧ ∃ U : (Fin n → ℝ) → ℝ, Integrable U (samples f n) ∧ (∀ X, 0 ≤ U X) ∧
    ∫ X, U X ∂samples f n ≤ c ∧ Local n T M U ∧
    (samples f n).real {X | ¬AtMost D f S (U X) X} ≤ ((n : ℝ) ^ 2)⁻¹ * ∫ x, wt T M x ∂tailLaw f

theorem wt_int (hf : Density f) (hT : MeasurableSet T) (M : ℝ) :
    Integrable (wt T M) (tailLaw f) := by
  have := hf.tail
  exact (integrable_const M).indicator hT

/-- **Prices add.** -/
theorem Price.add (hf : Density f) (h : Price D f n S T c M) (h' : Price D f n S' T' c' M')
    (hT : MeasurableSet T'') (hM : ∀ x, wt T M x + wt T' M' x ≤ wt T'' M'' x) :
    Price D f n (S ∪ S') T'' (c + c') M'' := by
  have := hf.prob_samples n
  obtain ⟨t1, U, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨t2, V, b1, b2, b3, b4, b5⟩ := h'
  refine ⟨hT, fun X => U X + V X, a1.add b1, fun X => add_nonneg (a2 X) (b2 X), ?_, ?_, ?_⟩
  · rw [integral_add a1 b1]; exact add_le_add a3 b3
  · intro i X Y h
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (hM (X i)) (hM (Y i))) (cut_nonneg n)
    have h2 := a4 i X Y h
    have h3 := b4 i X Y h
    change U X + V X ≤ U Y + V Y + _
    linarith
  · have h1 : ∫ x, wt T M x ∂tailLaw f + ∫ x, wt T' M' x ∂tailLaw f ≤ ∫ x, wt T'' M'' x ∂tailLaw f := by
      rw [← integral_add (wt_int hf t1 M) (wt_int hf t2 M')]
      exact integral_mono ((wt_int hf t1 M).add (wt_int hf t2 M')) (wt_int hf hT M'') hM
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((n : ℝ) ^ 2)⁻¹ by positivity)
    refine le_trans ((measureReal_mono (s₂ := {X | ¬AtMost D f S (U X) X} ∪
      {X | ¬AtMost D f S' (V X) X}) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _))
      ((add_le_add a5 b5).trans ((mul_add _ _ _).symm.trans_le h2))
    intro X hX
    by_contra h3
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h3
    obtain ⟨⟨τ, k1, k2⟩, τ', k3, k4⟩ := h3
    refine hX ⟨min τ τ', lt_min k1 k3, fun B hB => ?_⟩
    refine (Nat.cast_le.mpr (meets_union X B S S')).trans ?_
    push_cast
    exact add_le_add (k2 B (hB.mono (min_le_left _ _))) (k4 B (hB.mono (min_le_right _ _)))

/-- Two sets, with the same weight if the supports are disjoint. -/
theorem Price.disj (hf : Density f) (h : Price D f n S T c M) (h' : Price D f n S' T' c' M)
    (hd : Disjoint T T') : Price D f n (S ∪ S') (T ∪ T') (c + c') M :=
  h.add hf h' (h.1.union h'.1) fun x => by
    rw [wt, wt, wt, indicator_union_of_disjoint hd]

theorem Price.mono (hf : Density f) (h : Price D f n S T c M) (hS : S' ⊆ S)
    (hT' : MeasurableSet T') (hT : ∀ x, wt T M x ≤ wt T' M' x) (hc : c ≤ c') :
    Price D f n S' T' c' M' := by
  have := hf.prob_samples n
  obtain ⟨t1, U, a1, a2, a3, a4, a5⟩ := h
  refine ⟨hT', U, a1, a2, a3.trans hc, fun i X Y h => (a4 i X Y h).trans ?_, ?_⟩
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (hT _) (hT _)) (cut_nonneg n)) _
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (a5.trans (mul_le_mul_of_nonneg_left
      (integral_mono (wt_int hf t1 M) (wt_int hf hT' M') hT) (by positivity)))
    exact fun X (hX : ¬_) h1 => hX (AtMost.mono h1 hS le_rfl)

theorem wt_mono (hT : T ⊆ T') (h0 : 0 ≤ M) (hM : M ≤ M') (x : ℝ) : wt T M x ≤ wt T' M' x := by
  by_cases h : x ∈ T
  · rw [wt, wt, indicator_of_mem h, indicator_of_mem (hT h)]; exact hM
  · rw [wt, indicator_of_notMem h]; exact indicator_nonneg (fun _ _ => h0.trans hM) x

theorem Price.weaken (hf : Density f) (h : Price D f n S T c M) (hS : S' ⊆ S)
    (h0 : 0 ≤ M) (hM : M ≤ M') (hc : c ≤ c') : Price D f n S' T c' M' :=
  h.mono hf hS h.1 (wt_mono subset_rfl h0 hM) hc

/-- Two sets, with any supports. -/
theorem Price.union (hf : Density f) (h : Price D f n S univ c M) (h' : Price D f n S' univ c' M') :
    Price D f n (S ∪ S') univ (c + c') (M + M') :=
  h.add hf h' .univ fun x => by simp

/-- One observation changes the number of observations in `S` by at most one. -/
theorem tally_change {i : Fin n} {X Y : Fin n → ℝ} (h : ∀ j, j ≠ i → X j = Y j) (S : Set ℝ) :
    (tally X S : ℝ) ≤ tally Y S + (wt S 1 (X i) + wt S 1 (Y i)) := by
  classical
  have h1 : Function.update X i (Y i) = Y := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, h j hj]
  have h2 := hits_update X S i (Y i)
  rw [h1, ← tally_hits, ← tally_hits] at h2
  have h3 : 0 ≤ wt S 1 (Y i) := indicator_nonneg (fun _ _ => zero_le_one) _
  change _ = wt S 1 (X i) - wt S 1 (Y i) at h2
  linarith

/-- The number of observations is a price. -/
theorem price_tally (hf : Density f) (D : Set ℝ) (hn : 0 < n) (hS : MeasurableSet S) :
    Price D f n S S (n * (tailLaw f).real S) 1 := by
  have := hf.tail
  obtain ⟨m1, m2, -, -⟩ := tally_moments (n := n) (ν := tailLaw f) hS
  refine ⟨hS, fun X => tally X S, m1, fun X => Nat.cast_nonneg _, m2.le, fun i X Y h => ?_, ?_⟩
  · refine (tally_change h S).trans (add_le_add_right (le_mul_of_one_le_left (add_nonneg ?_ ?_)
      (one_le_cut hn)) _) <;> exact indicator_nonneg (fun _ _ => zero_le_one) _
  · have h1 : {X : Fin n → ℝ | ¬AtMost D f S (tally X S) X} = ∅ := eq_empty_of_forall_notMem
      fun X hX => hX ⟨1, one_pos, fun B hB => by exact_mod_cast meets_le_tally hB.1.1 S⟩
    rw [h1, measureReal_empty]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => indicator_nonneg
      (fun _ _ => zero_le_one) _)

/-- A set without mass has no observations. -/
theorem Price.union_null (hf : Density f) (h : Price D f n S T c M)
    (h0 : ∀ᵐ x, x ∈ S' → f x = 0) : Price D f n (S ∪ S') T c M := by
  have := hf.prob_samples n
  obtain ⟨t1, U, a1, a2, a3, a4, a5⟩ := h
  refine ⟨t1, U, a1, a2, a3, a4, le_trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae ?_)) a5⟩
  filter_upwards [ae_samples hf n (P := fun x => x ∉ S') (h0.mono fun x hx h1 h2 => h1 (hx h2))]
    with X h4 (h5 : ¬_)
  refine fun ⟨τ, hτ, hX⟩ => h5 ⟨τ, hτ, fun B hB =>
    le_trans (Nat.cast_le.2 (Finset.card_le_card fun e he => ?_)) (hX B hB)⟩
  obtain ⟨h5, i, h6, h7⟩ := mem_meetBins.1 he
  exact mem_meetBins.2 ⟨h5, i, h6, h7.resolve_right (h4 i)⟩

theorem price_empty (hf : Density f) (D : Set ℝ) (hn : 0 < n) (hM : 1 ≤ M) :
    Price D f n ∅ ∅ 0 M :=
  (price_tally hf D hn .empty).weaken hf subset_rfl zero_le_one hM (by simp)

/-- Finitely many sets with disjoint supports. -/
theorem Price.sum {ι : Type*} (hf : Density f) (hn : 0 < n) (hM : 1 ≤ M) (s : Finset ι)
    {S T : ι → Set ℝ} {c : ι → ℝ} (h : ∀ i ∈ s, Price D f n (S i) (T i) (c i) M)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j)) :
    Price D f n (⋃ i ∈ s, S i) (⋃ i ∈ s, T i) (∑ i ∈ s, c i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using price_empty hf D hn hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert, Finset.set_biUnion_insert]
    refine (h i (Finset.mem_insert_self _ _)).disj hf (ih (fun j hj =>
      h j (Finset.mem_insert_of_mem hj)) fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k
        (Finset.mem_insert_of_mem hk)) ?_
    refine disjoint_iUnion₂_right.2 fun j hj => hd i (Finset.mem_insert_self _ _) j
      (Finset.mem_insert_of_mem hj) ?_
    rintro rfl; exact hi hj

/-! ### The bound off a rare event -/

theorem Price.sure (hf : Density f) (hn : 0 < n) (hM : 0 ≤ M) (h : Price D f n S T c M) {t : ℝ}
    (ht : 0 ≤ t) : (samples f n).real {X | ¬AtMost D f S (4 * c + 1 + t * (2 * M * cut n)) X} ≤
      2 * Real.exp (-(t ^ 2 / n)) + M * ((n : ℝ) ^ 2)⁻¹ := by
  have := hf.prob_samples n
  have := hf.tail
  obtain ⟨t1, U, a1, a2, a3, a4, a5⟩ := h
  have hc : 0 ≤ c := (integral_nonneg a2).trans a3
  have h1 : Lip (2 * M * cut n) U := fun i X Y h => by
    refine (a4 i X Y h).trans (add_le_add_right ?_ _)
    have h2 : ∀ x, wt T M x ≤ M := fun x => indicator_le_self' (fun _ _ => hM) x
    have := mul_le_mul_of_nonneg_left (add_le_add (h2 (X i)) (h2 (Y i))) (cut_nonneg n)
    linarith
  have h2 : (samples f n).real {X | 4 * c + 1 < U X} < 1 - 1 / 2 := by
    have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall a2) a1 (4 * c + 1)
    have h4 := measureReal_mono (μ := samples f n) (s₁ := {X | 4 * c + 1 < U X})
      (s₂ := {X | 4 * c + 1 ≤ U X}) (fun X (hX : _ < _) => (hX.le : _ ≤ _)) (measure_ne_top _ _)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * c + 1 by linarith)
    by_contra! h6
    nlinarith [h3.trans a3]
  have h3 := lift (P := tailLaw f) hn (mul_nonneg (by linarith) (cut_nonneg n)) h1
    (p := 1 / 2) (by norm_num) h2 ht
  have h4 : ∫ x, wt T M x ∂tailLaw f ≤ M := by
    refine (integral_mono (wt_int hf t1 M) (integrable_const M) fun x =>
      indicator_le_self' (fun _ _ => hM) x).trans ?_
    simp
  have h6 : {X | ¬AtMost D f S (4 * c + 1 + t * (2 * M * cut n)) X} ⊆
      {X | 4 * c + 1 + t * (2 * M * cut n) < U X} ∪ {X | ¬AtMost D f S (U X) X} := by
    intro X hX
    by_contra h5
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at h5
    exact hX (AtMost.mono h5.2 subset_rfl h5.1)
  refine (measureReal_mono h6 (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (h3.trans (le_of_eq (by ring))) (a5.trans ?_)))
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right h4 (by positivity)

/-- **A price is a bound off a rare event**, up to `n ^ (16 / 25)` bins. -/
theorem Price.allBut (hf : Density f) (hM : 0 ≤ M) {S T : ℕ → Set ℝ} {c : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Price D f n (S n) (T n) (c n) M) :
    AllBut f fun n X => AtMost D f (S n) (4 * c n + (n : ℝ) ^ (16 / 25 : ℝ)) X := by
  refine AllBut.of_bound (summable_sq (2 + M)) ?_
  have h0 : (0 : ℝ) < 1 / (2 * (2 * M + 1)) := by positivity
  filter_upwards [h, exp_log_sq 2, log_pow_le 1 (show (0 : ℝ) < 3 / 200 by norm_num) h0,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 16 / 25 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ), eventually_gt_atTop 0]
    with n h1 h2 h3 h4 h5
  have := hf.prob_samples n
  have h5' : (1 : ℝ) ≤ n := by exact_mod_cast h5
  have hn0 : (0 : ℝ) < n := by linarith
  have h4 : 2 ≤ (n : ℝ) ^ (16 / 25 : ℝ) := h4
  rw [pow_one] at h3
  have hlog := Real.log_nonneg h5'
  have h6 : √n * Real.log n * (2 * M * cut n) ≤ (n : ℝ) ^ (16 / 25 : ℝ) / 2 := by
    calc _ ≤ √n * (1 / (2 * (2 * M + 1)) * (n : ℝ) ^ (3 / 200 : ℝ)) * ((2 * M + 1) * cut n) := by
          have := cut_nonneg n
          gcongr; linarith
      _ = (1 / 2) * (√n * (n : ℝ) ^ (3 / 200 : ℝ) * cut n) := by field_simp
      _ = _ := by
          rw [Real.sqrt_eq_rpow, cut, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num; ring
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((h1.sure hf h5 hM
    (t := √n * Real.log n) (by positivity)).trans ?_)
  · refine fun X (hX : ¬_) h7 => hX (AtMost.mono h7 subset_rfl ?_)
    linarith
  · calc _ ≤ 2 * (1 / (n : ℝ) ^ 2) + M * ((n : ℝ) ^ 2)⁻¹ := by gcongr
      _ = _ := by ring

end TameBins.Sure
