module

public import PseudoRegular.BrownianSegments
import HaarRisk.KnotFreeSupport
import Mathlib.Tactic

/-! # Positive probability on Brownian windows

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Scale the unit-radius
support result to an arbitrary tolerance. Events on three successive
windows can then be imposed together, even at shared endpoints.
-/

open MeasureTheory ProbabilityTheory Set OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Increments on a window stay near any prescribed continuous path
starting at zero with positive probability. -/
theorem window_support (h : IsBrownianReal W P) {a d e : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (he : 0 < e) {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0) :
    0 < P {ω | ∀ v : unitInterval, |windowMk h a d ω v - f (d*v.val)| ≤ e} := by
  have he2 := pow_pos he 2
  have hs := (h.shift a.toNNReal).smul (Real.toNNReal_pos.mpr he2).ne'
  obtain ⟨p,hp,hp'⟩ := Knot.Free.path_support hs (div_pos hd he2)
    (f := fun t => e⁻¹ * f (e^2 * t)) (by fun_prop) (by simp [h0])
  refine lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp (hp.trans_le (hp' 0 le_rfl))).1 ?_
  apply measure_mono_ae
  filter_upwards [windowMk_ae h a d] with ω hw
  intro hω v
  have hv := mul_nonneg hd.le v.property.1
  have ht := hω (d*v.val / e^2) (div_nonneg hv he2.le)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hd.le v.property.2) he2.le)
  simp only [zero_add, Real.toNNReal_zero, mul_zero, add_zero, sub_self, sub_zero,
    Real.coe_toNNReal _ he2.le, Real.sqrt_sq he.le, ← Real.toNNReal_mul he2.le,
    mul_div_cancel₀ _ he2.ne', ← Real.toNNReal_add ha hv, ← mul_sub, abs_mul, abs_inv,
    abs_of_pos he] at ht
  rw [hw]
  simpa using (inv_mul_le_iff₀ he).mp ht

/-- The probabilities multiply even when the windows touch. -/
theorem window_three_mul (h : IsBrownianReal W P) {a d b : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hb : 0 < b) {L C R : Set C(unitInterval, ℝ)}
    (hl : MeasurableSet L) (hc : MeasurableSet C) (hr : MeasurableSet R) :
    P {ω | windowMk h 0 a ω ∈ L ∧ windowMk h a d ω ∈ C ∧
      windowMk h (a+d) b ω ∈ R} =
    P (windowMk h 0 a ⁻¹' L) * P (windowMk h a d ⁻¹' C) * P (windowMk h (a+d) b ⁻¹' R) := by
  let start := ![0, a, a+d]
  let dur := ![a, d, b]
  let E := ![L, C, R]
  have hi := windowMk_indep h (a := start) (d := dur)
    (by intro i; fin_cases i <;> simp [dur, ha.le, hd.le, hb.le])
    (by intro i j hij; fin_cases i <;> fin_cases j <;>
        simp [start, dur, hd.le] at hij ⊢)
  have hm (i : Fin 3) : MeasurableSet (E i) := by
    fin_cases i <;> simp [E, hl, hc, hr]
  have he : {ω | windowMk h 0 a ω ∈ L ∧ windowMk h a d ω ∈ C ∧
      windowMk h (a+d) b ω ∈ R} = ⋂ i ∈ Finset.univ, windowMk h (start i) (dur i) ⁻¹' E i := by
    ext ω
    constructor
    · rintro ⟨hl,hc,hr⟩
      refine mem_iInter₂.mpr fun i _ => ?_
      fin_cases i
      · exact hl
      · exact hc
      · exact hr
    · exact fun hw => ⟨mem_iInter₂.mp hw 0 (Finset.mem_univ _),
        mem_iInter₂.mp hw 1 (Finset.mem_univ _),mem_iInter₂.mp hw 2 (Finset.mem_univ _)⟩
  rw [he,hi.measure_inter_preimage_eq_mul _ (fun i _ => hm i),Fin.prod_univ_three]
  rfl

/-- Any three measurable events of positive probability for adjacent
increment paths have positive joint probability. -/
theorem window_three (h : IsBrownianReal W P) {a d b : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hb : 0 < b) {L C R : Set C(unitInterval, ℝ)}
    (hl : MeasurableSet L) (hc : MeasurableSet C) (hr : MeasurableSet R)
    (pl : 0 < P (windowMk h 0 a ⁻¹' L)) (pc : 0 < P (windowMk h a d ⁻¹' C))
    (pr : 0 < P (windowMk h (a+d) b ⁻¹' R)) :
    0 < P {ω | windowMk h 0 a ω ∈ L ∧ windowMk h a d ω ∈ C ∧
      windowMk h (a+d) b ω ∈ R} := by
  rw [window_three_mul h ha hd hb hl hc hr]
  exact ENNReal.mul_pos (ENNReal.mul_pos pl.ne' pc.ne').ne' pr.ne'

end OracleCount.GridCone
