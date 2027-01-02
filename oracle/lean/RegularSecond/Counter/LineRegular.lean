module

public import RegularSecond.Counter.LineRegularHolder
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Fractional Sobolev regularity on the line below the endpoint

Near the diagonal we use a Hölder exponent strictly above the requested
fractional order. Far from the diagonal the kernel itself is integrable.
It suffices to integrate these bounds where one coordinate lies in the
compact support. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineValues

variable {g g' ψ : ℝ → ℝ}

variable {N : ℕ → ℕ}

private theorem kernel_bound {r s : ℝ} (hr : -1 < r) (hs : s < -1) :
    ∃ k : ℝ → ℝ, Integrable k ∧ Measurable k ∧ (∀ t, 0 ≤ k t) ∧
      (∀ t, |t| ≤ 1 → |t| ^ r ≤ k t) ∧ (∀ t, 1 < |t| → |t| ^ s ≤ k t) := by
  let u := (Icc (0:ℝ) 1).indicator (fun z => z ^ r)
  let v := (Ioi (1:ℝ)).indicator (fun z => z ^ s)
  have hu : Integrable u := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  have hv : Integrable v :=
    (integrableOn_Ioi_rpow_of_lt hs one_pos).integrable_indicator measurableSet_Ioi
  let w := fun t => u t + v t
  have h : Integrable w := hu.add hv
  have hm : Measurable w :=
    (Measurable.indicator (by fun_prop) measurableSet_Icc).add
      (Measurable.indicator (by fun_prop) measurableSet_Ioi)
  have h1 (t : ℝ) : 0 ≤ u t := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · rw [show u t = t ^ r from indicator_of_mem ht _]
      exact rpow_nonneg ht.1 _
    · exact le_of_eq (indicator_of_notMem ht _).symm
  have h2 (t : ℝ) : 0 ≤ v t := by
    by_cases ht : t ∈ Ioi (1:ℝ)
    · rw [show v t = t ^ s from indicator_of_mem ht _]
      exact rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _
    · exact le_of_eq (indicator_of_notMem ht _).symm
  have h0 (t : ℝ) : 0 ≤ w t := add_nonneg (h1 _) (h2 _)
  have hw (t : ℝ) : w |t| ≤ w t + w (0-t) := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]; exact le_add_of_nonneg_right (h0 _)
    · rw [abs_of_nonpos ht, zero_sub]; exact le_add_of_nonneg_left (h0 _)
  refine ⟨fun t => w t + w (0-t), h.add (h.comp_sub_left 0),
    hm.add (hm.comp (by fun_prop : Measurable fun z : ℝ => 0-z)),
    fun t => add_nonneg (h0 t) (h0 _), fun t ht => le_trans ?_ (hw t), fun t ht => le_trans ?_ (hw t)⟩
  · exact le_add_of_le_of_nonneg
      (le_of_eq (indicator_of_mem (show |t| ∈ Icc (0:ℝ) 1 from ⟨abs_nonneg _,ht⟩)
        (fun z => z ^ r)).symm) (h2 _)
  · exact le_add_of_nonneg_of_le (h1 _)
      (le_of_eq (indicator_of_mem (show |t| ∈ Ioi (1:ℝ) from ht) (fun z => z ^ s)).symm)

theorem line_fractional_of_holder {h : ℝ → ℝ} (hm : Continuous h) {R β σ C : ℝ}
    (hsupp : ∀ x, R < |x| → h x = 0) (hσ : 0 < σ) (hβ : σ < β)
    (hh : ∀ x y, |h x - h y| ≤ C * |x-y| ^ β) :
    LineFractional h σ := by
  obtain ⟨M,hM,hb⟩ := (Ev.of_supp hm hsupp).bound
  let r := β * 2 - (1 + 2*σ)
  let s := -(1 + 2*σ)
  obtain ⟨k,hk,mk,h0,u,w⟩ := kernel_bound (show -1 < r by unfold r; linarith)
    (show s < -1 by unfold s; linarith)
  let A := C^2 + (2*M)^2
  let S := Icc (-R) R ×ˢ (univ : Set ℝ)
  let f := fun p : ℝ × ℝ => A * k (p.1 - p.2)
  have hp : Integrable (S.indicator f) (volume.prod volume) := by
    apply IntegrableOn.integrable_indicator _ (measurableSet_Icc.prod MeasurableSet.univ)
    unfold IntegrableOn f
    rw [← Measure.restrict_prod_eq_prod_univ]
    apply Integrable.const_mul
    have me : Measurable (fun p : ℝ × ℝ => k (p.1 - p.2)) := mk.comp (measurable_fst.sub measurable_snd)
    rw [integrable_prod_iff me.aestronglyMeasurable]
    refine ⟨.of_forall fun x => hk.comp_sub_left x, ?_⟩
    have e (x : ℝ) : (∫ y, ‖k (x-y)‖) = ∫ y, ‖k y‖ :=
      integral_sub_left_eq_self (fun y => ‖k y‖) volume x
    simp only [e]
    exact integrable_const _
  have hp0 (p : ℝ × ℝ) : 0 ≤ S.indicator f p :=
    indicator_nonneg (fun _ _ => mul_nonneg (by unfold A; positivity) (h0 _)) _
  have bound (x y : ℝ) : (h x - h y)^2 / |x-y| ^ (1+2*σ) ≤ f (x,y) := by
    unfold f
    dsimp only
    by_cases he : x = y
    · rw [he, sub_self, sq, mul_zero, zero_div]
      exact mul_nonneg (by unfold A; positivity) (h0 _)
    have hxy : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr he)
    rcases le_or_gt |x-y| 1 with hd|hd
    · have hsq := pow_le_pow_left₀ (abs_nonneg _) (hh x y) 2
      rw [sq_abs, mul_pow] at hsq
      refine (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ |x-y| ^ (1+2*σ))).trans ?_
      apply le_trans _ (mul_le_mul (show C^2 ≤ A from le_add_of_nonneg_right (sq_nonneg _))
        (u _ hd) (by positivity) (by unfold A; positivity))
      unfold r
      rw [rpow_sub hxy, rpow_mul hxy.le, rpow_two, mul_div_assoc]
    · have hsq := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hb x) (hb y))) 2
      rw [sq_abs, ← two_mul] at hsq
      refine (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ |x-y| ^ (1+2*σ))).trans ?_
      apply le_trans _ (mul_le_mul (show (2*M)^2 ≤ A from le_add_of_nonneg_left (sq_nonneg _))
        (w _ hd) (by positivity) (by unfold A; positivity))
      unfold s
      rw [rpow_neg hxy.le, div_eq_mul_inv]
  refine (hp.add hp.swap).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  apply Eventually.of_forall
  rintro ⟨x,y⟩
  simp only [Pi.add_apply, Function.comp_apply, Prod.swap_prod_mk]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (h x-h y)^2 / |x-y| ^ (1+2*σ))]
  by_cases hx : |x| ≤ R
  · have e : (x,y) ∈ S := ⟨abs_le.mp hx, mem_univ _⟩
    rw [indicator_of_mem e]
    exact le_add_of_le_of_nonneg (bound _ _) (hp0 _)
  by_cases hy : |y| ≤ R
  · have e : (y,x) ∈ S := ⟨abs_le.mp hy, mem_univ _⟩
    rw [indicator_of_mem e, abs_sub_comm, sub_sq_comm]
    exact le_add_of_nonneg_of_le (hp0 _) (bound _ _)
  rw [hsupp x (not_le.mp hx), hsupp y (not_le.mp hy), sub_zero, zero_pow two_ne_zero, zero_div]
  exact add_nonneg (hp0 _) (hp0 _)

/-- A single line construction works at every fractional order below 1/2. -/
theorem line_fractional (hg : Smooth g g') (hb : Bump ψ)
    (h16 : ∀ i, 16 ≤ N i) (hN : ∀ i, 16 * N i ≤ N (i+1)) {σ : ℝ}
    (hσ : 0 < σ) (hu : σ < 1/2) : LineFractional (lineD g' ψ N) σ := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between hu
  obtain ⟨C,hh⟩ := line_holder hg hb h16 hN (hσ.trans hβ) hβ'
  obtain ⟨hc,R,hr⟩ := line_compact hg hb h16 hN
  exact line_fractional_of_holder hc hr hσ hβ hh

end OracleCount.RegularSecond.Counter
