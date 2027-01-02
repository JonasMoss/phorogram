module
public import HaarRisk.Transfer
import Mathlib.Tactic

/-! Estimators that keep or drop Haar coefficients on a shifted dyadic grid.
Bessel's inequality bounds their loss from below by the band score. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

/-- The interval [l,r) is a cell of the dyadic grid with origin θ. Its width is 1/2^j for
some j ≥ 0. -/
def ShiftCell (θ l r : ℝ) : Prop :=
  ∃ (j : ℕ) (k : ℤ), l = θ + k/2^j ∧ r = θ + (k+1)/2^j

/-- The Haar coefficient of g on [l,r), times √(r-l): left half minus right half. -/
def haarCoef (g : ℝ → ℝ) (l r : ℝ) : ℝ :=
  (∫ x in l..(l+r)/2, g x) - ∫ x in (l+r)/2..r, g x

/-- The empirical Haar coefficient on [l,r), times √(r-l). -/
def sampleCoef {n : ℕ} (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  sampleMass X l ((l+r)/2) - sampleMass X ((l+r)/2) r

/-- On every grid cell inside [0,1] the Haar coefficient of g is dropped (zero) or kept
(the empirical one). Cells cut by 0 or 1 are not restricted. -/
def KeepOrDrop {n : ℕ} (θ : ℝ) (X : Fin n → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ l r, ShiftCell θ l r → 0 ≤ l → r ≤ 1 → haarCoef g l r = 0 ∨ haarCoef g l r = sampleCoef X l r

variable {f g : ℝ → ℝ} {l r m a b M θ : ℝ} {n : ℕ} {X : Fin n → ℝ}

theorem ShiftCell.lt (h : ShiftCell θ l r) : l < r := by
  obtain ⟨j,k,rfl,rfl⟩ := h
  gcongr
  linarith

theorem ShiftCell.left (h : ShiftCell θ l r) : ShiftCell θ l ((l+r)/2) := by
  obtain ⟨j,k,rfl,rfl⟩ := h
  refine ⟨j+1,2*k,?_,?_⟩ <;> push_cast <;> field_simp <;> ring

theorem ShiftCell.right (h : ShiftCell θ l r) : ShiftCell θ ((l+r)/2) r := by
  obtain ⟨j,k,rfl,rfl⟩ := h
  refine ⟨j+1,2*k+1,?_,?_⟩ <;> push_cast <;> field_simp <;> ring

theorem trueEnergy_half (hf : Continuous f) (n : ℕ) (h : l < r) :
    trueEnergy f n l ((l+r)/2) r = n * (haarCoef f l r ^2 / (r-l)) := by
  have hw := sub_pos.mpr h
  have hi (u v : ℝ) : prim f v - prim f u = ∫ x in u..v, f x :=
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
  rw [trueEnergy_eq hf n (by linarith) (by linarith), hi, hi, haarCoef]
  congr 1
  rw [show r-(l+r)/2 = (r-l)/2 by ring, show (l+r)/2-l = (r-l)/2 by ring]
  field_simp

/-- Difference of the two mass errors on the halves. -/
def errCoef (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  sampleCoef X l r - haarCoef f l r

theorem noiseEnergy_half (hf : Continuous f) (X : Fin n → ℝ) (h : l < r) :
    noiseEnergy f X l ((l+r)/2) r = n * (errCoef f X l r ^2 / (r-l)) := by
  have hw := sub_pos.mpr h
  have hi (u v : ℝ) : prim f v - prim f u = ∫ x in u..v, f x :=
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
  rw [noiseEnergy_eq f X (by linarith) (by linarith), massErr, massErr, hi, hi, errCoef,
    sampleCoef, haarCoef]
  congr 1
  rw [show r-(l+r)/2 = (r-l)/2 by ring, show (l+r)/2-l = (r-l)/2 by ring]
  field_simp
  ring

private theorem mean_sq {h : ℝ → ℝ} (hlr : l < r) (h1 : IntervalIntegrable h volume l r)
    (h2 : IntervalIntegrable (fun x => h x ^2) volume l r) :
    (∫ x in l..r, h x)^2/(r-l) ≤ ∫ x in l..r, h x ^2 := by
  have hw := sub_pos.mpr hlr
  let c := (∫ x in l..r, h x)/(r-l)
  have h0 : 0 ≤ ∫ x in l..r, (h x - c)^2 :=
    intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _
  have he : (∫ x in l..r, (h x - c)^2) =
      (∫ x in l..r, h x ^2) - 2*c*(∫ x in l..r, h x) + (r-l)*c^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h2 (h1.const_mul _),
      ← smul_eq_mul (r-l), ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_add (h2.sub (h1.const_mul _)) (by simp)]
    congr 1
    ext x
    ring
  rw [he] at h0
  have : (∫ x in l..r, h x)^2/(r-l) = 2*c*(∫ x in l..r, h x) - (r-l)*c^2 := by
    unfold c
    field_simp
    ring
  linarith

private theorem bessel (hf : Continuous f) (hX : KeepOrDrop θ X g) (d : ℕ)
    (hc : ShiftCell θ l r) (h0 : 0 ≤ l) (h1 : r ≤ 1)
    (hg : IntervalIntegrable g volume l r)
    (hg2 : IntervalIntegrable (fun x => (f x - g x)^2) volume l r) :
    (bisect d l r).score f m a b M X l r + n * ((∫ x in l..r, (f x - g x))^2/(r-l)) ≤
      n * ∫ x in l..r, (f x - g x)^2 := by
  have hh : IntervalIntegrable (fun x => f x - g x) volume l r :=
    (hf.intervalIntegrable _ _).sub hg
  induction d generalizing l r with
  | zero =>
    rw [bisect, Tree.score, Tree.fold, zero_add]
    exact mul_le_mul_of_nonneg_left (mean_sq hc.lt hh hg2) (Nat.cast_nonneg n)
  | succ d ih =>
    have hlr := hc.lt
    have hw := sub_pos.mpr hlr
    have sl : uIcc l ((l+r)/2) ⊆ uIcc l r := by
      rw [uIcc_of_le (by linarith), uIcc_of_le hlr.le]; exact Icc_subset_Icc_right (by linarith)
    have sr : uIcc ((l+r)/2) r ⊆ uIcc l r := by
      rw [uIcc_of_le (by linarith), uIcc_of_le hlr.le]; exact Icc_subset_Icc_left (by linarith)
    have hL := ih hc.left h0 (by linarith) (hg.mono_set sl) (hg2.mono_set sl) (hh.mono_set sl)
    have hR := ih hc.right (by linarith) h1 (hg.mono_set sr) (hg2.mono_set sr) (hh.mono_set sr)
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hg2.mono_set sl) (hg2.mono_set sr)
    have hsum' := intervalIntegral.integral_add_adjacent_intervals (hh.mono_set sl) (hh.mono_set sr)
    have hcoef : (∫ x in l..(l+r)/2, (f x - g x)) - (∫ x in (l+r)/2..r, (f x - g x)) =
        haarCoef f l r - haarCoef g l r := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.mono_set sl),
        intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.mono_set sr)]
      unfold haarCoef
      ring
    have hnode : nodeScore f m a b M X l ((l+r)/2) r ≤
        n * ((haarCoef f l r - haarCoef g l r)^2/(r-l)) := by
      unfold nodeScore
      split
      · rcases hX l r hc h0 h1 with h | h
        · rw [h, sub_zero, ← trueEnergy_half hf n hlr]
          exact min_le_left _ _
        · refine (min_le_right _ _).trans ((min_le_left _ _).trans_eq ?_)
          rw [noiseEnergy_half hf X hlr, h, errCoef, ← neg_sq (sampleCoef X l r - _), neg_sub]
      · positivity
    rw [← hcoef] at hnode
    rw [bisect, Tree.score, Tree.fold, ← hsum, ← hsum']
    unfold Tree.score at hL hR
    rw [show (l+r)/2-l = (r-l)/2 by ring] at hL
    rw [show r-(l+r)/2 = (r-l)/2 by ring] at hR
    set x := ∫ x in l..(l+r)/2, (f x - g x)
    set y := ∫ x in (l+r)/2..r, (f x - g x)
    have key : (n:ℝ) * (x^2/((r-l)/2)) + n * (y^2/((r-l)/2)) =
        n * ((x+y)^2/(r-l)) + n * ((x-y)^2/(r-l)) := by
      field_simp
      ring
    linarith

/-- The band score of a halved cell is a lower bound on n times the loss there. -/
theorem score_le_keep (hf : Continuous f) (hX : KeepOrDrop θ X g) (d : ℕ)
    (hc : ShiftCell θ l r) (h0 : 0 ≤ l) (h1 : r ≤ 1)
    (hg : IntervalIntegrable g volume l r)
    (hg2 : IntervalIntegrable (fun x => (f x - g x)^2) volume l r) :
    (bisect d l r).score f m a b M X l r ≤ n * ∫ x in l..r, (f x - g x)^2 :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n)
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hc.lt.le)))) (bessel hf hX d hc h0 h1 hg hg2)

end OracleCount.HaarRisk
