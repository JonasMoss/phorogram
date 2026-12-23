module

public import CountClt.ShapeProb
public import CountClt.Class
public import Mathlib.Tactic

/-! # The cost of a bin in local units

The marked cost of a bin is the cost of one step of a chain through the heights of the path
(`bin_step`). It is (2.1) and (2.2) of `oracle/notes/clt-lean.md`. A partition is a list of knots
(`part_list`), and a chain of knots gives marks (`chain_marks`). `split_gain`: a long bin with
heights of the size of the distance is worse than its two parts. -/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure SharpRisk

/-! ### Heights -/

/-- Number of observations before z, or up to z if z is marked. -/
def sideCnt (w : Batch) (σ : ℝ → Bool) (z : ℝ) : ℕ :=
  if σ z then countIn (Iic z) w else countIn (Iio z) w

theorem markCnt_side (w : Batch) (σ : ℝ → Bool) {l r : ℝ} (h : l < r) :
    (markCnt w σ (l,r) : ℝ) = sideCnt w σ r - sideCnt w σ l := by
  have h1 : countIn {x | if σ r then x ≤ r else x < r} w =
      countIn {x | if σ l then x ≤ l else x < l} w + countIn (markSet σ l r) w := by
    refine count_split w ?_ ?_
    · ext x
      simp only [markSet, mem_union, mem_ofPred_eq]
      split_ifs <;> grind
    · rw [disjoint_left]
      intro x
      simp only [markSet, mem_ofPred_eq]
      split_ifs <;> grind
  have h2 (z : ℝ) : countIn {x | if σ z then x ≤ z else x < z} w = sideCnt w σ z := by
    unfold sideCnt; split_ifs <;> rfl
  rw [h2, h2] at h1
  rw [markCnt, h1]; push_cast; ring

/-- The height of the path at z, with marks, from the left value at x, in local units. -/
def height (F : ℝ → ℝ) (Λ : ℝ) (n : ℕ) (T : ℝ) (w : Batch) (x : ℝ) (σ : ℝ → Bool) (z : ℝ) : ℝ :=
  if σ z then pathU F Λ n T w x (T*(z-x)) else pathL F Λ n T w x (T*(z-x))

section Bins
variable {F f φ : ℝ → ℝ} {Λ T x z l r : ℝ} {n : ℕ} {w : Batch} {σ : ℝ → Bool}

theorem height_eq (hT : 0 < T) : height F Λ n T w x σ z =
    Λ*((sideCnt w σ z - n*F z - compL F n w x)/T) := by
  have e : x + T*(z-x)/T = z := by rw [mul_div_cancel_left₀ _ hT.ne']; ring
  unfold height sideCnt pathU pathL
  split_ifs <;> rw [e] <;> rfl

theorem height_congr {ρ : ℝ → Bool} (h : ρ z = σ z) :
    height F Λ n T w x ρ z = height F Λ n T w x σ z := by unfold height; rw [h]

/-- One bin of a marked partition. -/
def markBin (f : ℝ → ℝ) (n : ℕ) (w : Batch) (σ : ℝ → Bool) (e : ℝ × ℝ) : ℝ :=
  n * ∫ x in e.1..e.2, (f x - markCnt w σ e / (n * (e.2 - e.1)))^2

theorem fit_bias (hf : Continuous f) (h : l < r) (m : ℝ) :
    ∫ x in l..r, (f x - m/(r-l))^2 = bias f l r + (m - ∫ x in l..r, f x)^2/(r-l) := by
  have h1 : IntervalIntegrable f volume l r := hf.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => f x ^ 2) volume l r := (hf.pow 2).intervalIntegrable _ _
  have h3 := (sub_pos.mpr h).ne'
  rw [CountClt.bias_expand hf h, (int_sub_sq h1 h2 _).2]
  field_simp
  ring

/-- **The marked cost in local units** (2.2). -/
theorem bin_step (hf : Continuous f) (hd : H1Density f) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (h0 : 0 ≤ l) (h1 : l < r) (h2 : r ≤ 1)
    (hφ : bias φ (T*(l-x)) (T*(r-x)) = T^3*Λ^2*bias f l r) :
    Λ^2 * markBin f n w σ (l,r) =
      CountClt.step φ (T*(l-x), height (lawTime (densLaw f)) Λ n T w x σ l)
        (T*(r-x), height (lawTime (densLaw f)) Λ n T w x σ r) := by
  have h3 := (sub_pos.mpr h1).ne'
  have h4 := densLaw_time hd h0 h1.le h2
  rw [CountClt.step, hφ, height_eq hT, height_eq hT, markBin, markCnt_side w σ h1]
  simp only
  rw [← div_div, fit_bias hf h1, ← h4, hn, show T*(r-x) - T*(l-x) = T*(r-l) by ring]
  have := hT.ne'
  field_simp
  ring

end Bins

/-! ### A long bin -/

/-- **The gain of a split** at distances A and D from the ends (4a). -/
theorem split_gain {A D C m d e : ℝ} {φ : ℝ → ℝ} {Λ l p r : ℝ} (hφ : CountClt.Steep Λ φ)
    (hA : A = p - l) (hD : D = r - p) (hm : 1 ≤ m) (hmC : 4*C < m) (hC : 0 ≤ C) (h1 : m ≤ A)
    (h2 : m ≤ D) (hd : |d| ≤ C*(1+A)) (he : |e| ≤ C*(1+D)) :
    d^2/A + bias φ l p + (e^2/D + bias φ p r) < (d+e)^2/(A+D) + bias φ l r := by
  have hA0 : 0 < A := by linarith
  have hD0 : 0 < D := by linarith
  have hb := hφ.bias_split (show l ≤ p by linarith) (show p ≤ r by linarith)
  rw [← hA, ← hD, show r - l = A + D by linarith] at hb
  have h3 : d^2/A + e^2/D - (d+e)^2/(A+D) = (D*d - A*e)^2/(A*D*(A+D)) := by
    field_simp; ring
  have h4 : |D*d - A*e| ≤ C*(A+D+2*(A*D)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hA0, abs_of_pos hD0]
    have := mul_le_mul_of_nonneg_left hd hD0.le
    have := mul_le_mul_of_nonneg_left he hA0.le
    linarith
  have h5 : A + D ≤ 2*(A*D) := by
    have h6 := mul_nonneg (sub_nonneg.mpr (hm.trans h1)) (sub_nonneg.mpr (hm.trans h2))
    have h7 := mul_le_mul (hm.trans h1) (hm.trans h2) zero_le_one hA0.le
    linarith
  have h6 : C*(A+D+2*(A*D)) < A*D*(A+D)/2 := by
    have h7 : 0 < A*D := by positivity
    have h8 : C*(A+D+2*(A*D)) ≤ C*(4*(A*D)) := mul_le_mul_of_nonneg_left (by linarith) hC
    have h9 : 4*C*(A*D) < m*(A*D) := mul_lt_mul_of_pos_right hmC h7
    have h10 : 2*m*(A*D) ≤ (A+D)*(A*D) := mul_le_mul_of_nonneg_right (by linarith) h7.le
    linarith
  have h7 : (D*d - A*e)^2 < (A*D*(A+D)/2)^2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ (h4.trans_lt h6) (abs_nonneg _) two_ne_zero
  have h8 : (D*d - A*e)^2/(A*D*(A+D)) < A*D*(A+D)/4 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-! ### Partitions and lists of knots -/

/-- A partition is a list of knots. -/
theorem part_list {P : Bins} {a b : ℝ} (hP : PartOn a b P) (hab : a < b) :
    ∃ (k : ℕ) (t : ℕ → ℝ), (∀ i < k, t i < t (i+1)) ∧ t 0 = a ∧ t k = b ∧
      (∀ i < k, (t i, t (i+1)) ∈ P) ∧
      ∀ φ : ℝ × ℝ → ℝ, ∑ e ∈ P, φ e = ∑ i ∈ Finset.range k, φ (t i, t (i+1)) := by
  induction hN : P.card using Nat.strong_induction_on generalizing P a with
  | _ N ih =>
    obtain ⟨e, he, h1⟩ := hP.covers a ⟨le_rfl, hab⟩
    obtain ⟨h2, h3, h4⟩ := hP.proper e he
    have h5 : e.1 = a := le_antisymm h1.1 h2
    subst h5
    have h6 : P.filter (fun d => d.2 ≤ e.1) = ∅ := Finset.filter_eq_empty_iff.mpr fun d hd h => by
      have := hP.proper d hd; linarith
    have hsum (φ : ℝ × ℝ → ℝ) := hP.sum_three he φ
    simp only [h6, Finset.sum_empty, zero_add] at hsum
    have hR := hP.right_of he
    rcases h4.eq_or_lt with h4 | h4
    · -- one bin
      have h7 : P.filter (fun d => e.2 ≤ d.1) = ∅ := Finset.filter_eq_empty_iff.mpr fun d hd h => by
        have := hP.proper d hd; linarith
      refine ⟨1, fun i => if i = 0 then e.1 else e.2, ?_, rfl, h4, ?_, fun φ => ?_⟩
      · intro i hi; obtain rfl : i = 0 := by omega
        exact h3
      · intro i hi; obtain rfl : i = 0 := by omega
        exact he
      · rw [hsum, h7]; simp
    · have h7 : (P.filter fun d => e.2 ≤ d.1).card < N := by
        rw [← hN]
        exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨e, he, not_le.mpr h3⟩)
      obtain ⟨k, t, t1, t2, t3, t4, t5⟩ := ih _ h7 hR h4 rfl
      refine ⟨k+1, fun i => Nat.casesOn i e.1 t, ?_, rfl, t3, ?_, fun φ => ?_⟩
      · rintro (_ | i) hi
        · change e.1 < t 0; rwa [t2]
        · exact t1 i (by omega)
      · rintro (_ | i) hi
        · change (e.1, t 0) ∈ P; rwa [t2]
        · exact (Finset.mem_filter.mp (t4 i (by omega))).1
      · rw [hsum, t5, Finset.sum_range_succ', add_comm]
        change _ = _ + φ (e.1, t 0)
        rw [t2]

/-- A chain gives a partition and marks. -/
theorem chain_marks {L U : ℝ → ℝ} {k : ℕ} {t y : ℕ → ℝ} (hC : CountClt.IsChain L U k t y) :
    ∃ ρ : ℝ → Bool, ∀ i ≤ k, (if ρ (t i) then U (t i) else L (t i)) = y i := by
  classical
  have hm (i j : ℕ) (hij : i < j) (hj : j ≤ k) : t i < t j := by
    induction j, hij using Nat.le_induction with
    | base => exact hC.mono i hj
    | succ j _ ih => exact (ih (by omega)).trans (hC.mono j hj)
  refine ⟨fun z => decide (∃ i ≤ k, t i = z ∧ y i ≠ L z), fun i hi => ?_⟩
  by_cases h : y i = L (t i)
  · rw [ite_eq_right]
    · exact h.symm
    · simp only [decide_eq_true_eq, not_exists, not_and, not_not]
      intro j hj hji
      rcases lt_trichotomy i j with h1 | rfl | h1
      · exact absurd hji (hm i j h1 hj).ne'
      · exact h
      · exact absurd hji (hm j i h1 hi).ne
  · rw [ite_eq_left (by simpa using ⟨i, hi, rfl, h⟩)]
    exact ((hC.mem i hi).resolve_left h).symm

end OracleCount.CLT
