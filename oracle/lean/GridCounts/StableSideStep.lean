module
public import GridCounts.StableSideTrace
import Mathlib.Tactic

/-! # A marked bridge and a slope test on the same bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Test the increment first. Even after conditioning on its value and
the full preceding trace, a marked bin contributes the factor a.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {t u a B : ℝ} {x D : ℕ → ℝ} {m j : ℕ} {P : Finset ℕ}

theorem side_step_bound (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (ha : 0 < a) (hB : 0 < B) (hx : ∀ i < m+2, x i < x (i+1)) (hd : 0 ≤ D m)
    (P : Finset ℕ) :
    let H := sidePrefix u (B/t^2) (a/(8*√B)/t^4) x D P
    lineLaw.real {p | linePath p ∈ H (m+1)} ≤
      lineLaw.real {p | linePath p ∈ H m} *
        ((2*D m*√(x (m+2)-x (m+1))) * (if m ∈ P then a else 1)) := by
  intro H
  have hm : StrictMonoOn x (Iic (m+1)) :=
    strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ hi => hx i (by
      change i+1 ≤ m+1 at hi
      omega)
  have hs (i) (hi : i ≤ m+1) : x i ∈ Icc (x 0) (x (m+1)) :=
    ⟨hm.monotoneOn (Nat.zero_le _) hi (Nat.zero_le i),
      hm.monotoneOn hi (show m+1 ≤ m+1 from le_rfl) hi⟩
  let X := slopeTrace (x 0) (x (m+1))
  let Y := fun p => linePath p (x (m+2)) - linePath p (x (m+1))
  let g := fun W : ℝ → ℝ => edgeSlope W (x m) (x (m+1))
  let E := {v : (ℝ → ℝ) × ℝ | v.1 ∈ H m ∧ |v.2/(x (m+2)-x (m+1)) - g v.1| ≤ D m}
  have hH : MeasurableSet (H m) := measurableSet_sidePrefix hu _ _ _ _ _ _
  have hg : Measurable g := by unfold g edgeSlope; fun_prop
  have hE : MeasurableSet E := (hH.preimage measurable_fst).inter
    (measurableSet_le (show Measurable (fun v : (ℝ → ℝ) × ℝ =>
      |v.2/(x (m+2)-x (m+1)) - g v.1|) by fun_prop) measurable_const)
  have hy : Measurable Y := by unfold Y linePath; fun_prop
  have h₀ := hx (m+1) (by omega)
  have he : X ⁻¹' H m = {p | linePath p ∈ H m} := sidePrefix_trace hu _ _ _ _ hs
  have htest : lineLaw.real {p | (X p,Y p) ∈ E} ≤
      lineLaw.real {p | linePath p ∈ H m} * (2*D m*√(x (m+2)-x (m+1))) := by
    rw [← he]
    exact stable_slope_conditional (measurable_slopeTrace _ _) hH hg hy
      (slopeTrace_law h₀) (slopeTrace_indep (hs 0 (by omega)).2 h₀) (sub_pos.mpr h₀) hd
  have hmem (p : Path × Path) (hp : linePath p ∈ H (m+1)) : (X p,Y p) ∈ E := by
    refine ⟨?_,?_⟩
    · change p ∈ X ⁻¹' H m
      rw [he]
      exact fun i hi => hp i (by omega)
    · change |Y p/(x (m+2)-x (m+1)) - g (X p)| ≤ D m
      unfold g X
      rw [slopeTrace_edge (hs m (by omega)) (hs (m+1) le_rfl)]
      exact (hp m (by omega)).1
  split
  · rename_i h
    rw [← mul_assoc]
    refine (measureReal_mono ?_).trans ((side_contact_bound ht hu hut ha hB
      (hs 0 (by omega)).2 h₀ E hE).trans (mul_le_mul_of_nonneg_right htest ha.le))
    exact fun p hp => ⟨hmem p hp,(hp m (by omega)).2 h⟩
  · rw [mul_one]
    exact (measureReal_mono (fun p hp => hmem p hp)).trans htest

theorem side_product (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (ha : 0 < a) (hB : 0 < B) (hx : ∀ i < j, x i < x (i+1))
    (hd : ∀ i < j-1, 0 ≤ D i) (hp : P ⊆ Finset.range (j-1)) :
    lineLaw.real {p | linePath p ∈ sidePrefix u (B/t^2) (a/(8*√B)/t^4) x D P (j-1)} ≤
      (∏ i ∈ Finset.range (j-1), 2*D i*√(x (i+2)-x (i+1))) * a^P.card := by
  have hP : (∏ i ∈ Finset.range (j-1), if i ∈ P then a else 1) = a^P.card := by
    rw [← Finset.prod_filter,show (Finset.range (j-1)).filter (· ∈ P) = P by
      ext i; exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hp h)),Finset.prod_const]
  rw [← hP,← Finset.prod_mul_distrib]
  suffices ∀ m ≤ j-1, lineLaw.real {p | linePath p ∈
      sidePrefix u (B/t^2) (a/(8*√B)/t^4) x D P m} ≤ ∏ i ∈ Finset.range m,
      (2*D i*√(x (i+2)-x (i+1))) * (if i ∈ P then a else 1) from this _ le_rfl
  intro m
  induction m with
  | zero => intro; rw [Finset.prod_range_zero]; exact measureReal_le_one
  | succ m ih =>
    intro hm
    rw [Finset.prod_range_succ]
    have hd' := hd m hm
    refine (side_step_bound ht hu hut ha hB (fun i hi => hx i (by omega)) hd' P).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) ?_)
    split <;> positivity

end OracleCount.GridCone
