module
public import RegularSecond.Continuous.Tails
public import RegularSecond.Aggregate.PhaseDiagMean
public import RegularSecond.LineSpline.RhoLikely

/-! # Stochastic errors on a single shifted grid -/

open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (rowMean colMean allMean mean_abs mean_sq)

variable {U : Set ℝ} {f v p : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {C a δ h : ℝ} {n : ℕ}
variable (D : LineSpline.Dens U f v C) (K : Ker U δ k) (hδ : 0 < δ) (hh : 0 < h)
variable (ha : Aligned U a)
include D K hδ hh ha

theorem shifted_tail (H : Proj U δ f p) (h1 : δ ≤ 1) (hn : 0 < n) {t b R V s : ℝ} (ht : 0 < t)
    (hb : b = 7 * h / δ ^ 2) (hR : R = top v * (48 * h ^ 2 / δ ^ 3)) (hs : s = √(h * (196 * C * δ)))
    (hV : V = top v * (h ^ 2 * (196 * C * δ)))
    {j : ℕ} (hj : 2 ≤ j) (he : Even j) {T A B : ℝ} (hT : 1 ≤ T)
    (hT' : 2 * coeff j * n ≤ T^2) (hA : 0 < A) (ha' : 8*b ≤ A)
    (hR' : 2 * coeff j * n * (16*R) ≤ A^2)
    (hB : 0 < B) (hb' : 2*s ≤ B) (hV' : 2 * coeff j * n * V ≤ B^2) :
    sampleLaw f n {X | 2 * t + 3 * √R / n < |Shift.rhoOut a f h k X|} ≤
      ENNReal.ofReal ((T*A/n^2/t)^j) + ENNReal.ofReal ((B/n/t)^j) := by
  have hP := D.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF := top_pos v
  have hQ := Shift.dq_bdd K D.dom hδ hh ha D
  rw [← hb, ← hR] at hQ
  have t1 := core_tail hj he hQ hn ht hT hT' hA ha' hR'
  obtain ⟨w, hw, hw2⟩ := H.slope D hδ h1
  have hsup (x : ℝ) : |Shift.dev a (fun x => p x - f x) h x| ≤ s := by
    rw [hs]
    exact abs_le_sqrt ((Shift.osc_sup D.dom hw hh ha x).trans (mul_le_mul_of_nonneg_left hw2 hh.le))
  have hsq : ∫ x, Shift.dev a (fun x => p x - f x) h x ^ 2 ∂law f ≤ V := by
    rw [hV]
    exact (D.int_le (fun _ => sq_nonneg _) (Shift.dev_memLp a hh hw.sq).integrable_sq).trans
      (mul_le_mul_of_nonneg_left ((Shift.osc_sq D.dom hw hh ha).trans (mul_le_mul_of_nonneg_left hw2
        (by positivity))) hF.le)
  have t3 := linear_tail (P := law f) hj he (Shift.dev_meas a (hw.meas D.dom) h) hsup hsq hn ht hB hb' hV'
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add t1 t3))
  intro X hlt
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hlt
  obtain ⟨h2, h3⟩ := hcon
  have hrow (x : ℝ) : |rowMean (law f) (Shift.dq a k h) x| ≤ √R :=
    abs_le_sqrt ((mean_sq (hQ.sec x) (hQ.sup x)).1.trans (hQ.row x))
  have hcol (x : ℝ) : |colMean (law f) (Shift.dq a k h) x| ≤ √R :=
    abs_le_sqrt ((mean_sq (hQ.swap.sec x) (hQ.swap.sup x)).1.trans (hQ.col x))
  have hall : |allMean (law f) (Shift.dq a k h)| ≤ √R := mean_abs hrow
  have h6 : |allMean (law f) (Shift.dq a k h) / n| ≤ √R / n := by rw [abs_div, abs_of_pos hn']; gcongr
  have h7 : |(∑ i, (rowMean (law f) (Shift.dq a k h) (X i) + colMean (law f) (Shift.dq a k h) (X i))) / (n:ℝ) ^ 2| ≤
      2 * √R / n := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < n ^ 2), div_le_iff₀ (by positivity)]
    refine (Spline.sum_abs_le (b := 2 * √R) (φ := fun x => rowMean (law f) (Shift.dq a k h) x +
      colMean (law f) (Shift.dq a k h) x) (fun x => (abs_add_le _ _).trans (by linarith [hrow x, hcol x])) X).trans_eq ?_
    field_simp
  rw [Shift.rho_split D K H hδ hh ha hn X] at hlt
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp h7
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp h6
  have e : 3 * √R / (n:ℝ) = 2 * √R / n + √R / n := by ring
  rw [e] at hlt
  refine absurd hlt (not_lt.mpr (abs_le.mpr ⟨?_, ?_⟩)) <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem diagonal_tail (hn : 0 < n) {t b B : ℝ} (ht : 0 < t) (hb : b = 7*h/δ^2)
    {j : ℕ} (hj : 2 ≤ j) (he : Even j) (hB : 0 < B) (hb' : 2*b ≤ B)
    (hv : 2 * coeff j * n * b^2 ≤ B^2) :
    sampleLaw f n {X | t + (6 * h ^ 2 / δ ^ 3 + b * Shift.spread a f h) / n <
      |(∑ i, Shift.dq a k h (X i) (X i)) / (n:ℝ) ^ 2|} ≤
      ENNReal.ofReal ((B/n/(n*t))^j) := by
  have hP := D.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hqm : Measurable fun x => Shift.dq a k h x x := (Shift.dq_meas K D.dom hδ a).comp (measurable_id.prodMk measurable_id)
  have hqb : ∀ x, |Shift.dq a k h x x| ≤ b := fun x => hb ▸ Shift.dq_sup K D.dom hδ hh ha x x
  have hV : ∫ x, Shift.dq a k h x x ^ 2 ∂law f ≤ b ^ 2 := (le_abs_self _).trans <| mean_abs fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hqb x) 2
  refine le_trans (measure_mono ?_) (linear_tail (P := law f) hj he hqm hqb hV hn (t := n*t) (by positivity) hB hb' hv)
  intro X hX
  simp only [mem_ofPred_eq] at hX ⊢
  have h1 : |∫ x, Shift.dq a k h x x ∂law f| ≤
      6 * h ^ 2 / δ ^ 3 + 7 * h / δ ^ 2 * Shift.spread a f h := by
    rcases ha with rfl | rfl
    · exact diag_mean D K hδ hh
    · exact Shift.diag_mean D K hδ hh a
  rw [← hb] at h1
  set E := ∫ x, Shift.dq a k h x x ∂law f
  set M := 6 * h ^ 2 / δ ^ 3 + b * Shift.spread a f h
  set A := (∑ i, Shift.dq a k h (X i) (X i)) / (n:ℝ)
  have e : (∑ i, Shift.dq a k h (X i) (X i)) / (n:ℝ) ^ 2 = A / n := by simp only [A]; field_simp
  rw [e, abs_div, abs_of_pos hn', lt_div_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne'] at hX
  have := abs_sub_abs_le_abs_sub A E
  linarith

end OracleCount.RegularSecond.Continuous
