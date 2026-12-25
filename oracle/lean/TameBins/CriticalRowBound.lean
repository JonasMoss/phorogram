module

public import TameBins.CriticalRowCount
public import TameBins.CriticalShape
import Mathlib.Tactic

/-!
# Bounds in mean for near fits, and the cells of an arm as intervals

`BoundD` is stable under sums, and Markov's inequality holds. The strip of a cell is an interval up
to its ends.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Row
open OracleCount OracleCount.SharpCount TameBins.Sparse.Ends CritShape

variable {n : ℕ} {f : ℝ → ℝ} {D S T : Set ℝ} {Q Q' : (Fin n → ℝ) → Bins → ℝ} {c c' t v w : ℝ}
  {e : End}

/-! ### Bounds in mean -/

theorem bound_imp (h : BoundD D f n Q c)
    (hQ : ∀ᵐ X ∂samples f n, ∀ B, FitD D X B → Q' X B ≤ Q X B) (hc : c ≤ c') :
    BoundD D f n Q' c' := by
  obtain ⟨U, h1, h2, h3, h4⟩ := h
  refine ⟨U, h1, h2, h3.trans hc, ?_⟩
  filter_upwards [h4, hQ] with X ⟨τ, hτ, h5⟩ h6
  exact ⟨τ, hτ, fun B hB => (h6 B hB.1).trans (h5 B hB)⟩

theorem bound_mono (h : BoundD D f n Q c) (hQ : ∀ X B, Q' X B ≤ Q X B) (hc : c ≤ c') :
    BoundD D f n Q' c' := bound_imp h (.of_forall fun X B _ => hQ X B) hc

theorem bound_add (h : BoundD D f n Q c) (h' : BoundD D f n Q' c') :
    BoundD D f n (fun X B => Q X B + Q' X B) (c + c') := by
  obtain ⟨U, h1, h2, h3, h4⟩ := h
  obtain ⟨U', h1', h2', h3', h4'⟩ := h'
  refine ⟨fun X => U X + U' X, fun X => add_nonneg (h1 X) (h1' X), h2.add h2', ?_, ?_⟩
  · rw [integral_add h2 h2']; exact add_le_add h3 h3'
  · filter_upwards [h4, h4'] with X ⟨τ, hτ, h5⟩ ⟨τ', hτ', h5'⟩
    exact ⟨min τ τ', lt_min hτ hτ', fun B hB => add_le_add (h5 B (hB.mono (min_le_left _ _)))
      (h5' B (hB.mono (min_le_right _ _)))⟩

theorem bound_zero : BoundD D f n (fun _ _ => 0) 0 :=
  ⟨fun _ => 0, fun _ => le_rfl, integrable_zero _ _ _, by simp,
    .of_forall fun _ => ⟨1, one_pos, fun _ _ => le_rfl⟩⟩

theorem bound_sum {ι : Type*} (s : Finset ι) {Q : ι → (Fin n → ℝ) → Bins → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, BoundD D f n (Q i) (c i)) :
    BoundD D f n (fun X B => ∑ i ∈ s, Q i X B) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact bound_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Markov's inequality.** -/
theorem bound_markov (h : BoundD D f n Q c) (ht : 0 < t) :
    samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → Q X B ≤ t} ≤
      ENNReal.ofReal (c / t) := by
  obtain ⟨U, h1, h2, h3, h4⟩ := h
  have hsub : {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → Q X B ≤ t} ≤ᵐ[samples f n]
      {X | ENNReal.ofReal t ≤ ENNReal.ofReal (U X)} := by
    filter_upwards [h4] with X ⟨τ, hτ, h5⟩ h6
    by_contra h7
    have h7 : ENNReal.ofReal (U X) < ENNReal.ofReal t := not_le.1 h7
    exact h6 ⟨τ, hτ, fun B hB => (h5 B hB).trans ((ENNReal.ofReal_lt_ofReal_iff ht).1 h7).le⟩
  refine (measure_mono_ae hsub).trans ((meas_ge_le_lintegral_div
    h2.aemeasurable.ennreal_ofReal (by simpa using ht) ENNReal.ofReal_ne_top).trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall h1), ENNReal.ofReal_div_of_pos ht]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal h3) _

/-- The bound for the bins that meet a set, with a function that is nowhere negative. -/
theorem bound_meets (hf : Density f) (hD : IsDomain f D) (h : MeetD D f n S c) :
    BoundD D f n (fun X B => meets X B S) c := by
  obtain ⟨U, h1, h2, h3⟩ := h
  have h0 : ∀ᵐ X ∂samples f n, 0 ≤ U X := by
    filter_upwards [Finite.ae_links hf hD n, h3] with X hX ⟨τ, hτ, h4⟩
    obtain ⟨c, hc⟩ := hX.1
    obtain ⟨B, hB, -⟩ := hX.2 c hc τ hτ
    exact (Nat.cast_nonneg _).trans (h4 B hB)
  have e : (fun X => max (U X) 0) =ᵐ[samples f n] U := h0.mono fun X hX => max_eq_left hX
  refine ⟨fun X => max (U X) 0, fun X => le_max_right _ _, h1.congr e.symm,
    (integral_congr_ae e).trans_le h2, h3.mono fun X ⟨τ, hτ, h4⟩ =>
      ⟨τ, hτ, fun B hB => (h4 B hB).trans (le_max_left _ _)⟩⟩

/-! ### Strips -/

theorem step_lt : step < 1 := by
  have := Real.log_two_lt_d9
  unfold step; linarith

theorem measurableSet_strip (e : End) (v w : ℝ) : MeasurableSet (strip e v w) :=
  e.measurableSet_slice measurableSet_Ico

theorem strip_union {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    strip e a c = strip e a b ∪ strip e b c ∧ Disjoint (strip e a b) (strip e b c) := by
  refine ⟨by rw [strip, strip, strip, ← image_union, Ico_union_Ico_eq_Ico h h'], ?_⟩
  exact (disjoint_image_iff e.injective_pt).2 (Ico_disjoint_Ico_same)

/-- The strip of a cell is an interval up to its ends. -/
theorem cell_between (e : End) (v : ℝ) :
    Ioo (cellLeft e v) (cellLeft e v + cellLen e v) ⊆ strip e v (v + step) ∧
      strip e v (v + step) ⊆ Icc (cellLeft e v) (cellLeft e v + cellLen e v) := by
  refine ⟨fun x hx => ?_, by rw [cell_eq]; exact image_mono Ico_subset_Icc_self⟩
  obtain ⟨u, hu, rfl⟩ := (cell_eq e v).subset (Ioo_subset_Icc_self hx)
  refine mem_image_of_mem _ ⟨hu.1, hu.2.lt_of_ne ?_⟩
  rintro rfl
  rw [cellLeft, cellLen, ← max_sub_min_eq_abs, add_sub_cancel] at hx
  rcases le_total (e.pt v) (e.pt (v + step)) with h | h
  · rw [max_eq_right h] at hx; exact hx.2.false
  · rw [min_eq_right h] at hx; exact hx.1.false

theorem cell_integral (e : End) (v : ℝ) (g : ℝ → ℝ) :
    ∫ x in cellLeft e v..cellLeft e v + cellLen e v, g x = ∫ x in strip e v (v + step), g x := by
  rw [integral_cell, integral_strip _ _ (by linarith [step_pos])]

theorem weight_nonneg (hf : Density f) (n : ℕ) (S : Set ℝ) : 0 ≤ weightOf f n S :=
  mul_nonneg (by positivity) (integral_nonneg (Finite.rate_nonneg hf))

theorem weight_union (h : Disjoint S T) (hT : MeasurableSet T) (h1 : IntegrableOn (rate f) S)
    (h2 : IntegrableOn (rate f) T) : weightOf f n (S ∪ T) = weightOf f n S + weightOf f n T := by
  rw [weightOf, setIntegral_union h hT h1 h2, mul_add]; rfl

theorem mass_bounds (k : ℕ) : 0 ≤ mass₀ k ∧ mass₀ k ≤ 1 := by
  unfold mass₀
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨borelMass_nonneg k, borelMass_le_one (Nat.one_le_iff_ne_zero.2 h)⟩

end TameBins.Profile.Tails.Row
