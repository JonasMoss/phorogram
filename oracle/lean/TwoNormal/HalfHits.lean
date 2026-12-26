module

public import TameBins.FlatBirthday
public import TameBins.FlatMove
public import TwoNormal.HalfCond
import Mathlib.Tactic

/-!
# The meetings of a line with a uniform sample

`hitNo d Y` is the number of heights `j ≥ 1` at which the line from 0 to `d` meets the counting
function of the sample `Y` on [0,1]. `d` is any real number. `hit_tail`: the law of `hitNo`, by the
place of the `l`-th meeting. The data to the left of this place are a uniform sample again.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw inside sub mem_inside exactly abelWeight meet_counts)
open TameBins.FlatPiece (Restricts uniformLaw meetNo measurable_meetNo smp num' below_part slot)
open FreeCuts (below)

variable {k : ℕ} {d : ℝ}

/-- The heights up to `m` at which the line meets the counting function. -/
def hits (d : ℝ) (Y : Fin k → ℝ) (m : ℕ) : Finset ℕ :=
  open Classical in {j ∈ Finset.Icc 1 m | (j : ℝ) ≤ d ∧ below Y (j / d) = j}

/-- The number of meetings. -/
def hitNo (d : ℝ) (Y : Fin k → ℝ) : ℕ := (hits d Y k).card

theorem mem_hits {Y : Fin k → ℝ} {m j : ℕ} :
    j ∈ hits d Y m ↔ (1 ≤ j ∧ j ≤ m) ∧ (j : ℝ) ≤ d ∧ below Y (j / d) = j := by
  classical
  simp [hits]

theorem hitNo_le (d : ℝ) (Y : Fin k → ℝ) : hitNo d Y ≤ k := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Split at the `l`-th element. -/
theorem first_split (P : ℕ → Prop) [DecidablePred P] {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    (if l ≤ ((Finset.Icc 1 k).filter P).card then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (k + 1),
        if P j ∧ ((Finset.Icc 1 j).filter P).card = l then (1 : ℝ) else 0 := by
  induction k with
  | zero =>
    have h0 : l ≠ 0 := by omega
    rw [Finset.sum_range_one]
    simp [h0, h0.symm]
  | succ k ih =>
    have h : ((Finset.Icc 1 (k + 1)).filter P).card =
        ((Finset.Icc 1 k).filter P).card + if P (k + 1) then 1 else 0 := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ k + 1), Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [Finset.sum_range_succ, ← ih, h]
    by_cases h1 : P (k + 1)
    · simp only [h1, ite_true, true_and]
      split_ifs <;> first | omega | simp
    · simp [h1]

theorem measurable_below (t : ℝ) : Measurable fun Y : Fin k → ℝ => below Y t := by
  classical
  simp only [below, Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const

theorem measurable_hits (d : ℝ) (m : ℕ) : Measurable fun Y : Fin k → ℝ => (hits d Y m).card := by
  classical
  simp only [hits, Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter ((measurable_below _) (measurableSet_singleton j))

theorem measurable_hitNo (d : ℝ) : Measurable (hitNo d : (Fin k → ℝ) → ℕ) := measurable_hits d k

/-- A uniform law, seen in an interval. -/
theorem uniform_scaled {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {t : Set ℝ}
    (ht : MeasurableSet t) : uniformLaw (Ico a b ∩ (fun x => (x - a) / (b - a)) ⁻¹' t) =
      uniformLaw (Ico a b) * uniformLaw t := by
  have g := sub_pos.2 hab
  have hm : Measurable fun x : ℝ => (x - a) / (b - a) := by fun_prop
  have hS : Ico a b = (fun x : ℝ => (x - a) / (b - a)) ⁻¹' Ico 0 1 := by
    ext x
    simp only [mem_Ico, mem_preimage, div_lt_one g, le_div_iff₀ g]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsub : Ico a b ⊆ Ico 0 1 := Ico_subset_Ico ha hb
  have h1 (T : Set ℝ) : volume ((fun x : ℝ => (x - a) / (b - a)) ⁻¹' T) =
      ENNReal.ofReal (b - a) * volume T := by
    have : (fun x : ℝ => (x - a) / (b - a)) ⁻¹' T =
        (fun x => x + -a) ⁻¹' ((fun x => (b - a)⁻¹ * x) ⁻¹' T) := by
      ext x; simp only [mem_preimage]; congr! 1; ring
    rw [this, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero g.ne'),
      inv_inv, abs_of_pos g]
  simp only [uniformLaw]
  rw [Measure.restrict_apply (measurableSet_Ico.inter (hm ht)),
    Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply ht,
    inter_eq_left.2 (inter_subset_left.trans hsub), inter_eq_left.2 hsub, hS, ← preimage_inter,
    h1, ← hS, Real.volume_Ico, inter_comm]

theorem uniform_restricts {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (n : ℕ) :
    Restricts n uniformLaw uniformLaw (Ico a b) a (b - a) :=
  restricts_of (fun _ => uniform_scaled ha hab hb) n

theorem uniform_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformLaw.real (Ico a b) = b - a := by
  rw [measureReal_def, uniformLaw, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.2 (Ico_subset_Ico ha hb), Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]

/-- The probability of exactly `l` meetings with the diagonal. -/
def exactP (j l : ℕ) : ℝ := j.descFactorial l * abelWeight l (j - l) / (j : ℝ) ^ j

theorem exactP_eq {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    ∫ y, (if meetNo y = l then (1 : ℝ) else 0) ∂iidLaw uniformLaw j = exactP j l := by
  classical
  have h := TameBins.FlatPiece.slot_law (n := j) hj
    fun c => (OracleCount.meetTimes c j).card = l
  have h1 := (meet_counts hl j hj).2
  rw [exactly] at h1
  rw [exactP, ← h1, ← h]
  have : (fun y : Fin j → ℝ => if meetNo y = l then (1 : ℝ) else 0) =
      {y | meetNo y = l}.indicator fun _ => 1 := by
    funext y; simp [indicator]
  have hs : MeasurableSet {y : Fin j → ℝ | meetNo y = l} :=
    measurable_meetNo (measurableSet_singleton l)
  rw [this, integral_indicator hs]
  simp [meetNo]

/-- The part of the event in which the `l`-th meeting has the height `j`. -/
theorem hit_term (hd : 0 < d) {j l : ℕ} (hl : 1 ≤ l) (hj : 1 ≤ j) (hjd : (j : ℝ) ≤ d) :
    ∫ Y : Fin k → ℝ, (if ((j : ℝ) ≤ d ∧ below Y (j / d) = j) ∧ (hits d Y j).card = l
      then (1 : ℝ) else 0) ∂iidLaw uniformLaw k =
        k.choose j * ((j / d) ^ j * (1 - j / d) ^ (k - j)) * exactP j l := by
  classical
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hβ : (0 : ℝ) < j / d := by positivity
  have hβ1 : (j : ℝ) / d ≤ 1 := (div_le_one hd).2 hjd
  let G (i : ℕ) (y : Fin i → ℝ) : ℝ := if i = j ∧ meetNo y = l then 1 else 0
  have hG (i : ℕ) : Measurable (G i) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (measurable_meetNo (measurableSet_singleton l))
  have h0 : ∀ᵐ Y ∂iidLaw uniformLaw k, (if ((j : ℝ) ≤ d ∧ below Y (j / d) = j) ∧
      (hits d Y j).card = l then (1 : ℝ) else 0) =
        1 * G (num' 0 (j / d) Y) (smp 0 (j / d) Y) := by
    filter_upwards [TameBins.FlatPiece.uniform_ae k] with Y hY
    have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : below (smp 0 (j / d) Y) t = below Y (j / d * t) := by
      have h := below_part hβ Y ht
      have h2 : below Y 0 = 0 := by
        simp only [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun i _ => not_lt.2 (hY.1 i).1
      rw [h2, add_zero] at h
      rw [h]; congr 1; unfold OracleCount.CLT.aff; ring
    have hn : num' 0 (j / d) Y = below Y (j / d) := by
      have h := TameBins.FlatPiece.num_eq hβ Y
      have h2 : below Y 0 = 0 := by
        simp only [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun i _ => not_lt.2 (hY.1 i).1
      rw [h2, add_zero] at h; exact h
    rw [one_mul]
    simp only [G, hjd, true_and]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [← hn]
    refine and_congr_right fun h1 => ?_
    have h2 : hits d Y j = OracleCount.meetTimes (slot (smp 0 (j / d) Y)) (num' 0 (j / d) Y) := by
      ext i
      rw [mem_hits, TameBins.FlatPiece.meet_mem (TameBins.FlatPiece.part_mem hβ Y)]
      have h1' : (TameBins.FlatPiece.part 0 (j / d) Y).1 = j := h1
      simp only [h1']
      refine and_congr_right fun h3 => ?_
      have h4 : (i : ℝ) ≤ j := by exact_mod_cast h3.2
      rw [hb _ ⟨by positivity, (div_le_one hj0).2 h4⟩]
      have h5 : (j : ℝ) / d * (i / j) = i / d := by field_simp
      rw [h5]
      exact and_iff_right (h4.trans hjd)
    rw [h2]; rfl
  rw [integral_congr_ae h0]
  have h1 := split_real (n := k) measurableSet_Ico (nonempty_Ico.2 hβ)
    (uniform_restricts le_rfl hβ hβ1 k) (F := fun _ => 1) measurable_const (fun _ _ _ _ => rfl)
    (B := 1) (by simp) hG (B' := 1) (fun i _ y => by simp only [G]; split_ifs <;> simp)
  refine h1.trans ?_
  have h2 (i : ℕ) : ∫ y, G i y ∂iidLaw uniformLaw i = if i = j then exactP j l else 0 := by
    by_cases h : i = j
    · subst h; simp only [G, true_and, ite_true]; exact exactP_eq hj hl
    · simp [G, h]
  simp only [h2, one_mul]
  rw [card_law measurableSet_Ico (fun i => if i = j then exactP j l else 0),
    uniform_Ico le_rfl hβ.le hβ1, sub_zero]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **The law of the number of meetings.** -/
theorem hit_tail (hd : 0 < d) {l : ℕ} (hl : 1 ≤ l) :
    (iidLaw uniformLaw k).real {Y | l ≤ hitNo d Y} = ∑ j ∈ Finset.range (k + 1),
      if (j : ℝ) ≤ d then k.choose j * ((j / d) ^ j * (1 - j / d) ^ (k - j)) * exactP j l
        else 0 := by
  classical
  have h1 : (iidLaw uniformLaw k).real {Y | l ≤ hitNo d Y} =
      ∫ Y : Fin k → ℝ, (if l ≤ hitNo d Y then (1 : ℝ) else 0) ∂iidLaw uniformLaw k := by
    have : (fun y : Fin k → ℝ => if l ≤ hitNo d y then (1 : ℝ) else 0) =
        {y | l ≤ hitNo d y}.indicator fun _ => 1 := by
      funext y; simp [indicator]
    rw [this, integral_indicator (measurableSet_le measurable_const (measurable_hitNo d))]
    simp
  rw [h1]
  have h2 (Y : Fin k → ℝ) := first_split (fun j => (j : ℝ) ≤ d ∧ below Y (j / d) = j) hl k
  have h3 (Y : Fin k → ℝ) : (if l ≤ hitNo d Y then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (k + 1), if ((j : ℝ) ≤ d ∧ below Y (j / d) = j) ∧ (hits d Y j).card = l
        then (1 : ℝ) else 0 := by
    have h := h2 Y
    simp only [hitNo, hits]
    refine Eq.trans ?_ (h.trans ?_) <;> congr!
  simp_rw [h3]
  rw [integral_finsetSum _ fun j _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjd : (j : ℝ) ≤ d
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · have : ∀ Y : Fin k → ℝ, (hits d Y 0).card ≠ l := fun Y => by simp [hits]; omega
        simp [this, exactP, Nat.descFactorial_eq_zero_iff_lt.2 hl]
      · rw [hit_term hd hl hj hjd, ite_eq_left hjd]
    · simp [hjd]
  · refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (.of_forall fun Y => by
      split_ifs <;> simp)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((MeasurableSet.const _).inter ((measurable_below _) (measurableSet_singleton j))).inter
      ((measurable_hits d j) (measurableSet_singleton l))

end TwoNormal
