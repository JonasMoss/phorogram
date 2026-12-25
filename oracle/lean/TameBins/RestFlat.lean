module

public import TameBins.RestInside
public import TameBins.NormalMain

/-!
# Flat intervals

`flatClose_of_compare`: the comparison of best histograms with the problem on a flat interval, as in
Theorem B of `oracle/notes/flat-rayleigh.md`, gives the interface `FlatClose`. A best histogram with
the greatest count has at least as many bins as one with more knots in the interval, so it has nearly
the greatest number there. A best histogram with the least count has at most as many bins as one with
two knots there, so it has a bounded number there.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Rest
open OracleCount (Batch draw)
open OracleCount.CLT
open FreeCuts (Knot)
open _root_.TameBins.Normal

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {X : Fin n → ℝ} {s s' : List Knot} {a b : ℝ}

theorem core_steps (h : Gap.IsCore D X s) : Steps s := by
  cases s with
  | nil => exact h.elim
  | cons p s => exact h.1.chain

theorem inside_same {I I' : Set ℝ} : ∀ s : List Knot, (∀ z ∈ s, z.1 ∈ I ↔ z.1 ∈ I') →
    inside I s = inside I' s
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: s, h => by
    rw [inside, inside, inside_same (q :: s) fun z hz => h z (List.mem_cons_of_mem _ hz),
      h p (by simp), h q (by simp)]

theorem inside_Iic : ∀ s : List Knot, Steps s → inside (Iic a) s ≤ inside (Iio a) s + 1
  | [], _ => by simp [inside]
  | [_], _ => by simp [inside]
  | p :: q :: s, h => by
    have h1 := List.isChain_cons_cons.1 h
    have ih := inside_Iic (q :: s) h1.2
    have hp := h1.1.1
    rcases lt_trichotomy q.1 a with h2 | h2 | h2
    · simp only [inside, mem_Iic, mem_Iio, h2, h2.le, hp.trans h2, (hp.trans h2).le, and_true]
      omega
    · have h3 : inside (Iic a) (q :: s) = 0 := by
        cases s with
        | nil => rfl
        | cons r s =>
          have h4 : ∀ z ∈ r :: s, a < z.1 := fun z hz =>
            h2 ▸ ((List.pairwise_cons.1 (steps_iff.1 h1.2)).1 z hz).1
          have h5 := inside_same (I := Iic a) (I' := ∅) (r :: s) fun z hz => by
            simp [h4 z hz]
          have h6 : ∀ s, inside ∅ s = 0 := fun s => by
            induction s with
            | nil => rfl
            | cons p s ih => cases s <;> simp_all [inside]
          simp only [inside, mem_Iic, not_le.2 (h4 r (by simp)), and_false, ite_false, zero_add]
          rw [h5, h6]
      rw [inside, h3]
      split_ifs <;> omega
    · simp only [inside, mem_Iic, mem_Iio, not_le.2 h2, not_lt.2 h2.le, and_false, ite_false]
      omega

theorem inside_Ici : ∀ s : List Knot, Steps s → inside (Ici b) s ≤ inside (Ioi b) s + 1
  | [], _ => by simp [inside]
  | [_], _ => by simp [inside]
  | p :: q :: s, h => by
    have h1 := List.isChain_cons_cons.1 h
    have ih := inside_Ici (q :: s) h1.2
    have hp := h1.1.1
    rcases lt_trichotomy p.1 b with h2 | h2 | h2
    · simp only [inside, mem_Ici, mem_Ioi, not_le.2 h2, not_lt.2 h2.le, false_and, and_false,
        ite_false]
      omega
    · have h3 : inside (Ici b) (q :: s) = inside (Ioi b) (q :: s) := inside_same _ fun z hz => by
        have : b < z.1 := h2 ▸ ((List.pairwise_cons.1 (steps_iff.1 h)).1 z hz).1
        simp [this, this.le]
      rw [inside, inside, h3]
      split_ifs <;> omega
    · simp only [inside, mem_Ici, mem_Ioi, h2, h2.le, h2.trans hp, (h2.trans hp).le]
      omega

/-- The number of bins is the sum of those to the left of `a`, between `a` and `b`, and to the right
of `b`, up to 6. -/
theorem three_parts (h : Steps s) (hab : a < b) : inside (Iio a) s + inside (Icc a b) s +
      inside (Ioi b) s ≤ (Gap.cells n s).length ∧
    (Gap.cells n s).length ≤ inside (Iio a) s + inside (Icc a b) s + inside (Ioi b) s + 6 := by
  have h1 := sum_inside_le (I := ![Iio a, Icc a b, Ioi b]) (fun i j hij => by
    refine Set.subsingleton_of_subset_singleton (a := a) fun x hx => ?_
    exfalso
    fin_cases i <;> fin_cases j <;> simp at hij hx <;> linarith) s h
  have h2 := inside_le_sum (I := ![Iic a, Icc a b, Ici b]) {a, b} s h fun p _ q _ hpq _ hc => by
    have ha := hc a (by simp)
    have hb := hc b (by simp)
    simp only [mem_Ioo, not_and_or, not_lt] at ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact ⟨2, hb, hb.trans hpq.le⟩
      · exact ⟨1, ⟨ha, hpq.le.trans hb⟩, ha.trans hpq.le, hb⟩
    · exact ⟨0, hpq.le.trans ha, ha⟩
  have h3 := Finset.card_filter_le ({a, b} : Finset ℝ) fun z => ∀ p ∈ s.head?, p.1 < z
  have h4 : ({a, b} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  have h5 := cells_length n s
  have h6 := inside_Iic (a := a) s h
  have h7 := inside_Ici (b := b) s h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  omega

/-- **The interface for flat intervals** from the comparison of best histograms. -/
theorem flatClose_of_compare (h : FlatCompare) : FlatClose := by
  intro f D hf hD K J hJ k δ hδ
  have hfl := hJ.flat k
  obtain ⟨-, -, hab, eJ, -⟩ := hfl.shape hf.density
  have := hf.density.prob
  filter_upwards [h f D hf hD K J hJ k (δ / 4) (by positivity), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (196 / δ)] with n ⟨Δ, h1, h2, h3⟩ hn hn'
  have : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  set I := Icc (sInf (J k)) (sSup (J k))
  have mE : MemLp (fun X => |Δ X| + 7) 2 (samples f n) := h1.abs.add (memLp_const _)
  have iE : ∫ X, (|Δ X| + 7) ^ 2 ∂samples f n ≤ δ * n := by
    calc _ ≤ ∫ X, (2 * Δ X ^ 2 + 98) ∂samples f n := by
          refine integral_mono mE.integrable_sq ((h1.integrable_sq.const_mul 2).add
            (integrable_const _)) fun X => ?_
          have := sq_abs (Δ X)
          simp only
          nlinarith [sq_nonneg (|Δ X| - 7)]
      _ = 2 * ∫ X, Δ X ^ 2 ∂samples f n + 98 := by
          rw [integral_add (h1.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul]
          simp
      _ ≤ δ * n := by
          rw [div_le_iff₀ hδ] at hn'
          linarith
  have out {X : Fin n → ℝ} {s s' : List Knot} (hs : Steps s) (hs' : Steps s')
      (e : ∀ z : Knot, z.1 ∉ I → (z ∈ s ↔ z ∈ s')) :
      inside (Iio (sInf (J k))) s = inside (Iio (sInf (J k))) s' ∧
      inside (Ioi (sSup (J k))) s = inside (Ioi (sSup (J k))) s' :=
    ⟨inside_congr ordConnected_Iio hs hs' fun z hz => e z fun h => not_lt.2 h.1 hz,
      inside_congr ordConnected_Ioi hs hs' fun z hz => e z fun h => not_lt.2 h.2 hz⟩
  constructor
  · refine ⟨_, mE, iE, ?_⟩
    filter_upwards [h3] with X hX s hs hc
    obtain ⟨-, -, s', hs', h4, h5⟩ := hX s hs
    have k1 := three_parts (n := n) (core_steps hs.1) hab
    have k2 := three_parts (n := n) (core_steps hs'.1) hab
    have k3 := out (X := X) (core_steps hs'.1) (core_steps hs.1) h4
    have k4 := least_le (hs'.mem_best hf.density)
    have k5 : inside I s ≤ 7 := by simp only [I] at h5 ⊢; omega
    have k6 := hfl.least hf.density hn (draw n X)
    have k7 := ((hfl.facts hf.density (Or.inl rfl : IsWin winLo)).nonneg n hn (draw n X))
    have k8 : (inside I s : ℝ) ≤ 7 := by exact_mod_cast k5
    have k9 : (0 : ℝ) ≤ inside I s := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (Δ X)]
  · refine ⟨_, mE, iE, ?_⟩
    filter_upwards [h3] with X hX s hs hc
    obtain ⟨h4, ⟨s', hs', h5, h6, h7⟩, -⟩ := hX s hs
    have k1 := three_parts (n := n) (core_steps hs.1) hab
    have k2 := three_parts (n := n) (core_steps hs'.1) hab
    have k3 := out (X := X) (core_steps hs'.1) (core_steps hs.1) fun z hz => ⟨fun hz' => by
      by_contra h8
      have h9 := h6 z hz' h8
      rw [eJ] at h9
      exact hz ⟨h9.1.le, h9.2.le⟩, h5 z⟩
    have k4 := le_greatest (hs'.mem_best hf.density)
    have k5 : inside I s' ≤ inside I s + 6 := by simp only [I]; omega
    have k6 : (inside I s' : ℝ) ≤ inside I s + 6 := by exact_mod_cast k5
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Δ X)]

end TameBins.Rest
