module
public import GridCounts.JumpWindowMean
import Mathlib.Tactic

/-! # Combining the three errors of the block comparison

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
Each block has length ku at least the number m of blocks. This
absorbs the m boundary errors into the fluctuation estimate.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u β C D B t : ℝ} {k m : ℕ}

theorem jump_deviation {S : Path × Path → ℝ} (hs : Integrable S lineLaw)
    (hu : 0 < u) (hm : 0 < m) (hk : 0 < k) (hl : (m:ℝ) ≤ (k:ℝ)*u)
    (ht : 0 < t) (hC : 0 < C) (hB : 0 < B)
    (hsplit : (∫ p, |(lineBins (m*k) u β p:ℝ) - S p| ∂lineLaw) ≤ C*m*t)
    (hsum : (∫ p, |S p - (m:ℝ)*(∫ q, (lineBins k u β q:ℝ) ∂lineLaw)| ∂lineLaw) ≤
      D*√(m:ℝ)*((k:ℝ)*u)*t)
    (hmean : |(∫ p, (lineBins k u β p:ℝ) ∂lineLaw) - (k:ℝ)*latticePsi (u^3) β| ≤ B*t) :
    (∫ p, |(lineBins (m*k) u β p:ℝ) - ((m*k:ℕ):ℝ)*latticePsi (u^3) β| ∂lineLaw) ≤
      (C+D+B)*√(m:ℝ)*((k:ℝ)*u)*t := by
  let a := ∫ p, (lineBins k u β p:ℝ) ∂lineLaw
  let b := (k:ℝ)*latticePsi (u^3) β
  have hi := integrable_lineBins (Nat.mul_pos hm hk) hu β
  have h₁ := (hi.sub hs).abs
  have h₂ := (hs.sub (integrable_const (m*a))).abs
  have h₃ : Integrable (fun _ : Path × Path => (m:ℝ)*|a-b|) lineLaw := integrable_const _
  refine (integral_mono (hi.sub (integrable_const _)).abs ((h₁.add h₂).add h₃) ?_).trans ?_
  · intro p
    simp only [Pi.add_apply,Pi.sub_apply,Nat.cast_mul]
    rw [mul_assoc _ (k:ℝ),add_assoc]
    refine (abs_sub_le _ (S p) _).trans (add_le_add le_rfl ?_)
    refine (abs_sub_le _ (m*a) _).trans (add_le_add le_rfl ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const,probReal_univ,one_smul]
  have hmb := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg (α := ℝ) m)
  have hmx := hl.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr
    (show (1:ℝ) ≤ m by exact_mod_cast hm)))
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmx hC.le) ht.le
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmx hB.le) ht.le
  simp only [Pi.sub_apply, a, b]
  linarith only [hsplit,hsum,hmb,hc,hb]

theorem jump_deviation_gap (hk : 0 < k) (hu : 0 < u) {h E : ℝ}
    (h₁ : (∫ p, |(lineBins k u (-h) p:ℝ) - (k:ℝ)*latticePsi (u^3) (-h)| ∂lineLaw) ≤ E)
    (h₂ : (∫ p, |(lineBins k u h p:ℝ) - (k:ℝ)*latticePsi (u^3) h| ∂lineLaw) ≤ E) :
    (∫ p, |lineBinsGap k u h p - (k:ℝ)*(latticePsi (u^3) (-h) - latticePsi (u^3) h)|
      ∂lineLaw) ≤ 2*E := by
  let a := (k:ℝ)*latticePsi (u^3) (-h)
  let b := (k:ℝ)*latticePsi (u^3) h
  have ha := ((integrable_lineBins hk hu (-h)).sub (integrable_const a)).abs
  have hb := ((integrable_lineBins hk hu h).sub (integrable_const b)).abs
  refine (integral_mono ((integrable_lineBinsGap hk hu h).sub (integrable_const _)).abs
    (ha.add hb) ?_).trans ?_
  · intro p
    simp only [Pi.sub_apply,lineBinsGap,Pi.add_apply,mul_sub]
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  rw [integral_add' ha hb,two_mul]
  exact add_le_add h₁ h₂

end OracleCount.GridCone
