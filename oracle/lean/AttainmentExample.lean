import GeneralPilot.Rule
import Mathlib.Tactic

/-! # Which features of a pilot matter: an example with ten observations

Ten observations have 2, 3 and 5 points in the three thirds of [0,1]. One cut is allowed, at 1/3 or
2/3. A pilot c + s x chooses the histogram closest to it. Only its slope matters: the cut 2/3 is
closer exactly when s > 1.35. -/
open MeasureTheory Set
noncomputable section
namespace OracleCount.AttainmentExample

/-- The two bins [0,t) and [t,1). -/
def cutAt (t : ℝ) : Bins := {(0,t), (t,1)}

/-- The sample has 2, 3 and 5 points in the three thirds. -/
structure Thirds (X : Fin 10 → ℝ) : Prop where
  left : (Finset.univ.filter fun i => X i ∈ Ico (0:ℝ) (1/3)).card = 2
  mid : (Finset.univ.filter fun i => X i ∈ Ico (1/3:ℝ) (2/3)).card = 3
  right : (Finset.univ.filter fun i => X i ∈ Ico (2/3:ℝ) 1).card = 5

variable {X : Fin 10 → ℝ}

theorem mass_eq (l r : ℝ) {k : ℕ} (h : (Finset.univ.filter fun i => X i ∈ Ico l r).card = k) :
    sampleMass X l r = k / 10 := by rw [sampleMass_card, h]; norm_num

theorem mass_add {l m r : ℝ} (h1 : l ≤ m) (h2 : m ≤ r) :
    sampleMass X l r = sampleMass X l m + sampleMass X m r := by
  unfold sampleMass
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge (X i) m with h | h
  · simp [h, h.not_ge, h.trans_le h2]
  · simp [h, h.not_gt, h1.trans h]

/-- The histogram with one cut has two heights. -/
theorem hist_left {t x : ℝ} (hx : x ∈ Ico 0 t) :
    histogram X (cutAt t) x = sampleMass X 0 t / t := by
  have hne : ((0:ℝ), t) ≠ (t, 1) := fun h => (hx.1.trans_lt hx.2).ne (Prod.mk.inj h).1
  have hn : x ∉ Ico t 1 := fun h => hx.2.not_ge h.1
  rw [histogram, cutAt, Finset.sum_pair hne, indicator_of_mem hx, indicator_of_notMem hn, add_zero, sampleHeight, sub_zero]

theorem hist_right {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ico t 1) :
    histogram X (cutAt t) x = sampleMass X t 1 / (1-t) := by
  have hne : ((0:ℝ), t) ≠ (t, 1) := fun h => ht.ne (Prod.mk.inj h).1
  have hn : x ∉ Ico 0 t := fun h => hx.1.not_gt h.2
  rw [histogram, cutAt, Finset.sum_pair hne, indicator_of_notMem hn, indicator_of_mem hx, zero_add, sampleHeight]

/-- Integrals of the histogram split at the cut. -/
theorem split {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {φ : ℝ → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a)) :
    ∫ x in (0:ℝ)..1, φ (histogram X (cutAt t) x) x =
      (∫ x in (0:ℝ)..t, φ (sampleMass X 0 t / t) x) +
        ∫ x in t..1, φ (sampleMass X t 1 / (1-t)) x := by
  have e1 : EqOn (φ (sampleMass X 0 t / t))
      (fun x => φ (histogram X (cutAt t) x) x) (uIoo 0 t) := fun x hx => by
    rw [uIoo_of_le h0.le] at hx
    simp only [hist_left (X := X) ⟨hx.1.le, hx.2⟩]
  have e2 : EqOn (φ (sampleMass X t 1 / (1-t)))
      (fun x => φ (histogram X (cutAt t) x) x) (uIoo t 1) := fun x hx => by
    rw [uIoo_of_le h1.le] at hx
    simp only [hist_right (X := X) h0 ⟨hx.1.le, hx.2⟩]
  have i1 := ((hφ (sampleMass X 0 t / t)).intervalIntegrable (μ := volume) 0 t).congr_uIoo e1
  have i2 := ((hφ (sampleMass X t 1 / (1-t))).intervalIntegrable (μ := volume) t 1).congr_uIoo e2
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_uIoo e1, intervalIntegral.integral_congr_uIoo e2]

theorem masses (h : Thirds X) : sampleMass X 0 (1/3) = 1/5 ∧ sampleMass X (1/3) 1 = 4/5 ∧
    sampleMass X 0 (2/3) = 1/2 ∧ sampleMass X (2/3) 1 = 1/2 := by
  have h1 := mass_eq _ _ h.left
  have h2 := mass_eq _ _ h.mid
  have h3 := mass_eq _ _ h.right
  have h4 := mass_add (X := X) (l := 1/3) (m := 2/3) (r := 1) (by norm_num) (by norm_num)
  have h5 := mass_add (X := X) (l := 0) (m := 1/3) (r := 2/3) (by norm_num) (by norm_num)
  norm_num at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The heights are 0.6 and 1.2 for the cut 1/3, and 0.75 and 1.5 for the cut 2/3. -/
theorem heights (h : Thirds X) :
    (∀ x ∈ Ico (0:ℝ) (1/3), histogram X (cutAt (1/3)) x = 0.6) ∧
    (∀ x ∈ Ico (1/3:ℝ) 1, histogram X (cutAt (1/3)) x = 1.2) ∧
    (∀ x ∈ Ico (0:ℝ) (2/3), histogram X (cutAt (2/3)) x = 0.75) ∧
    (∀ x ∈ Ico (2/3:ℝ) 1, histogram X (cutAt (2/3)) x = 1.5) := by
  obtain ⟨h1, h2, h3, h4⟩ := masses h
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hist_left hx, h1]; norm_num
  · rw [hist_right (by norm_num) hx, h2]; norm_num
  · rw [hist_left hx, h3]; norm_num
  · rw [hist_right (by norm_num) hx, h4]; norm_num

/-- The integrals of H² and of x H in the table. -/
theorem table (h : Thirds X) :
    ∫ x in (0:ℝ)..1, histogram X (cutAt (1/3)) x ^ 2 = 1.080 ∧
    ∫ x in (0:ℝ)..1, histogram X (cutAt (2/3)) x ^ 2 = 1.125 ∧
    ∫ x in (0:ℝ)..1, x * histogram X (cutAt (1/3)) x = 17/30 ∧
    ∫ x in (0:ℝ)..1, x * histogram X (cutAt (2/3)) x = 7/12 := by
  obtain ⟨h1, h2, h3, h4⟩ := masses h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [split (by norm_num) (by norm_num) (φ := fun a _ => a^2) fun a => by fun_prop, h1, h2]
    simp only [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  · rw [split (by norm_num) (by norm_num) (φ := fun a _ => a^2) fun a => by fun_prop, h3, h4]
    simp only [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  · rw [split (by norm_num) (by norm_num) (φ := fun a x => x * a) fun a => by fun_prop, h1, h2]
    simp only [intervalIntegral.integral_mul_const, integral_id]; norm_num
  · rw [split (by norm_num) (by norm_num) (φ := fun a x => x * a) fun a => by fun_prop, h3, h4]
    simp only [intervalIntegral.integral_mul_const, integral_id]; norm_num

theorem sq_integral (a c s l r : ℝ) : ∫ x in l..r, (a - (c + s*x))^2 =
    (a-c)^2 * (r-l) - (a-c)*s*(r^2-l^2) + s^2*(r^3-l^3)/3 := by
  have hd (x : ℝ) : HasDerivAt (fun x => (a-c)^2*x - (a-c)*s*x^2 + s^2*x^3/3) ((a - (c+s*x))^2) x := by
    have h := (((hasDerivAt_id' x).const_mul ((a-c)^2)).sub
      ((hasDerivAt_pow 2 x).const_mul ((a-c)*s))).add
      (((hasDerivAt_pow 3 x).const_mul (s^2)).div_const 3)
    refine h.congr_deriv ?_
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x => (a - (c+s*x))^2).intervalIntegrable _ _)]
  ring

/-- **Only the slope matters.** The squared distance to c + s x for the cut 2/3 minus that for the
cut 1/3 is 0.045 - s/30, whatever c is. -/
theorem distance_difference (h : Thirds X) (c s : ℝ) :
    GeneralPilot.sqDist (histogram X (cutAt (2/3))) (fun x => c + s*x) -
      GeneralPilot.sqDist (histogram X (cutAt (1/3))) (fun x => c + s*x) = 0.045 - s/30 := by
  obtain ⟨h1, h2, h3, h4⟩ := masses h
  unfold GeneralPilot.sqDist
  rw [split (by norm_num) (by norm_num) (φ := fun a x => (a - (c+s*x))^2) fun a => by fun_prop,
    split (by norm_num) (by norm_num) (φ := fun a x => (a - (c+s*x))^2) fun a => by fun_prop,
    h1, h2, h3, h4]
  simp only [sq_integral]
  norm_num; ring

/-- The cut 2/3 is strictly closer exactly for slopes above 1.35. -/
theorem second_cut_iff (h : Thirds X) (c s : ℝ) :
    GeneralPilot.sqDist (histogram X (cutAt (2/3))) (fun x => c + s*x) <
      GeneralPilot.sqDist (histogram X (cutAt (1/3))) (fun x => c + s*x) ↔ 1.35 < s := by
  have := distance_difference h c s
  constructor <;> intro h1 <;> norm_num at * <;> linarith

/-- A sample with these counts. -/
def points : Fin 10 → ℝ := ![0.1, 0.2, 0.4, 0.5, 0.6, 0.7, 0.75, 0.8, 0.85, 0.9]

theorem points_thirds : Thirds points := by
  constructor
  all_goals
    simp only [Finset.card_filter, Fin.sum_univ_succ, points, mem_Ico]
    norm_num [Fin.sum_univ_succ, Matrix.cons_val_succ]

end OracleCount.AttainmentExample

open OracleCount.AttainmentExample in
example : OracleCount.GeneralPilot.sqDist (OracleCount.histogram points (cutAt (2/3))) (fun x => 1/4 + 3/2*x) <
    OracleCount.GeneralPilot.sqDist (OracleCount.histogram points (cutAt (1/3))) (fun x => 1/4 + 3/2*x) :=
  (second_cut_iff points_thirds _ _).mpr (by norm_num)

#print axioms OracleCount.AttainmentExample.heights
#print axioms OracleCount.AttainmentExample.table
#print axioms OracleCount.AttainmentExample.distance_difference
#print axioms OracleCount.AttainmentExample.second_cut_iff
#print axioms OracleCount.AttainmentExample.points_thirds
