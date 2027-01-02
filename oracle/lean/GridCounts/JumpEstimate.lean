module
public import GridCounts.JumpTieScale
public import GridCounts.JumpTruncate
import Mathlib.Tactic

/-! # A bound for the rescaled price difference

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
Estimate finite counts first, then pay the boundary error twice.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u h R K A t b D B : ℝ} {k : ℕ}

/-- The three terms pay for disputed short knots, long bins and the tail
of the count, respectively. -/
theorem jump_finite (ht : 1 ≤ t) (hR : 1 ≤ R) (hA : 0 < A) (hK : 0 < K)
    (hb : 0 < b) (hu : 0 < u) (hut : t = (1/u)^((1:ℝ)/5))
    (hk : 0 < k) (hku : (k:ℝ)*u ≤ 2*R) (hh : 0 ≤ h) (hhb : h ≤ b^2*u^3)
    (h2 : Integrable (fun p => (lineBins k u (-h) p:ℝ)^2) lineLaw ∧
      (∫ p, (lineBins k u (-h) p : ℝ)^2 ∂lineLaw) ≤ D*t^2) :
    (∫ p, (lineBins k u (-h) p:ℝ) ∂lineLaw) - (∫ p, (lineBins k u h p:ℝ) ∂lineLaw) ≤
      (48*R*exp 1*(A+1)*√(K*A)*b + 8*R/A + D/K)*t := by
  have ht' := zero_lt_one.trans_le ht
  have htie := jump_tie_scale ht hR hA hK hb hu (jump_units hu hut).1 hk hku hh hhb
  have hi := integrable_jumpTies k hu (A/t) (K*h*u)
  have hc : Integrable (fun _ : Path × Path => 8*R/A*t) lineLaw := integrable_const _
  have hminus := integrable_lineBins hk hu (-h)
  have hplus := integrable_lineBins hk hu h
  rw [← integral_sub hminus hplus]
  refine (integral_mono (hminus.sub hplus) ((hi.add hc).add (h2.1.div_const (K*t)))
    (jump_truncate hu hut (zero_lt_one.trans_le hR) hK hA hk hku hh)).trans ?_
  rw [integral_add' (hi.add hc) (h2.1.div_const (K*t)),integral_add' hi hc,
    integral_const,probReal_univ,one_smul,integral_div]
  have hm := div_le_div_of_nonneg_right h2.2 (show 0 ≤ K*t by positivity)
  rw [show D*t^2/(K*t) = D/K*t by field_simp] at hm
  linarith only [htie,hm]

/-- The factor on the left is the actual length ku of the window. -/
theorem jump_estimate (ht : 1 ≤ t) (hR : 1 ≤ R) (hA : 0 < A) (hK : 0 < K)
    (hb : 0 < b) (hu : 0 < u) (hut : t = (1/u)^((1:ℝ)/5))
    (hk : 0 < k) (hku : (k:ℝ)*u ≤ 2*R) (hh : 0 ≤ h) (hhb : h ≤ b^2*u^3) (hh1 : h ≤ 1)
    (h2 : Integrable (fun p => (lineBins k u (-h) p:ℝ)^2) lineLaw ∧
      (∫ p, (lineBins k u (-h) p : ℝ)^2 ∂lineLaw) ≤ D*t^2)
    (hm : ∀ β : ℝ, |β| ≤ 1 →
      |(∫ p, (lineBins k u β p:ℝ) ∂lineLaw) - (k:ℝ)*latticePsi (u^3) β| ≤ B*t) :
    (k:ℝ)*u*((u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h) - latticePsi (u^3) h)) ≤
      48*R*exp 1*(A+1)*√(K*A)*b + 8*R/A + D/K + 2*B := by
  have hf := jump_finite ht hR hA hK hb hu hut hk hku hh hhb h2
  have hl := (abs_le.mp (hm (-h) (by rwa [abs_neg,abs_of_nonneg hh]))).1
  have hr := (abs_le.mp (hm h (by rwa [abs_of_nonneg hh]))).2
  obtain ⟨h5,_,h4⟩ := jump_units hu hut
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le ht)
  rw [h4,show ∀ z : ℝ, (k:ℝ)*u*(t^4*z)*t = (k:ℝ)*z from fun z => by
    conv => rhs; rw [← mul_one ((k:ℝ)*z),← h5]
    ring]
  linarith only [hf,hl,hr]

end OracleCount.GridCone
