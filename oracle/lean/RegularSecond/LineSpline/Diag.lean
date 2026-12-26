module

public import RegularSecond.LineSpline.Rho

/-! # The diagonal terms

Their mean is small up to the L¹ distance between f and its bin averages. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Spline (bdd_int mean_abs mean_tail)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {f v : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {C T δ h x y : ℝ} {j : ℤ} {n : ℕ}
variable (D : Dens U f v C) (K : Ker U δ k) (hδ : 0 < δ) (hh : 0 < h)

/-- The L¹ distance between f and its bin averages. -/
def spread (f : ℝ → ℝ) (h : ℝ) : ℝ := ∫ x, |dev f h x|

include K hδ hh in
/-- The diagonal in one bin. -/
theorem diag_cell (hU : IsDom U) (j : ℤ) :
    |∫ x in cell h 0 j, dq k h x x| ≤ h * (6 * h ^ 2 / δ ^ 3) := by
  have hm := K.meas hU hδ
  set S := cell h 0 j with hS
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using (volume_cell_ne_top _).lt_top⟩
  by_cases hj : ∃ x ∈ S, x ∈ U
  swap
  · push Not at hj
    rw [setIntegral_eq_zero_of_forall_eq_zero, abs_zero]
    · positivity
    · exact fun x hx => dev_off hU hh (H1.off (K.spl x)) (hj x hx)
  obtain ⟨x₀, hx₀, hxU⟩ := hj
  have hin (x : ℝ) (hx : x ∈ S) : x ∈ U := hU.side hh hx₀ hx hxU
  set F : ℝ → ℝ → ℝ := fun x z => k x x - k z x with hF
  have i1 : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict S)) := by
    refine Integrable.of_bound (C := 4 / δ + 4 / δ) ?_ (.of_forall fun q => (norm_sub_le _ _).trans
      (add_le_add (K.sup hU hδ _ _) (K.sup hU hδ _ _)))
    exact ((hm.comp (measurable_fst.prodMk measurable_fst)).sub (hm.comp measurable_swap)).aestronglyMeasurable
  have e1 : ∫ x in S, dq k h x x = (∫ x in S, ∫ z in S, F x z) / h := by
    rw [← integral_div]
    refine setIntegral_congr_fun (measurableSet_cell h 0 j) fun x hx => ?_
    rw [dq, dev_eq hh (H1.sq (K.spl x)), (bin_eq_iff hh).mpr hx]
  have e2 : ∫ x in S, ∫ z in S, F x z = ∫ x in S, ∫ z in S, F z x := integral_integral_swap i1
  have e3 : 2 * ∫ x in S, ∫ z in S, F x z = ∫ x in S, ∫ z in S, (F x z + F z x) := by
    have i2 := i1.swap
    have e4 : ∫ x in S, ∫ z in S, (F x z + F z x) =
        (∫ x in S, ∫ z in S, F x z) + ∫ x in S, ∫ z in S, F z x :=
      integral_integral_add' i1 i2
    rw [e4, ← e2]; ring
  have hb (x : ℝ) (hx : x ∈ S) (z : ℝ) (hz : z ∈ S) : |F x z + F z x| ≤ 12 * h ^ 2 / δ ^ 3 := by
    obtain ⟨a1, a2⟩ := K.dist hU hδ (hin x hx) (hin z hz)
    have e : F x z + F z x = ∫ t, (k t x - k t z) ^ 2 := by rw [a1]; simp only [F]; ring
    rw [e, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    refine a2.trans ?_
    rw [mul_div_right_comm]
    gcongr
    obtain ⟨a1, a2⟩ := hx
    obtain ⟨b1, b2⟩ := hz
    rw [abs_le]; constructor <;> linarith
  have h1 : |∫ x in S, ∫ z in S, (F x z + F z x)| ≤ 12 * h ^ 2 / δ ^ 3 * h * h := by
    have := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := 0) j).lt_top
      (f := fun x => ∫ z in S, (F x z + F z x)) (C := 12 * h ^ 2 / δ ^ 3 * h) fun x hx => by
        have := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := 0) j).lt_top
          (f := fun z => F x z + F z x) (C := 12 * h ^ 2 / δ ^ 3) (hb x hx)
        rwa [volume_cell hh] at this
    rwa [volume_cell hh] at this
  rw [← e3, abs_mul, abs_two] at h1
  rw [e1, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have e5 : h * (6 * h ^ 2 / δ ^ 3) * h = 12 * h ^ 2 / δ ^ 3 * h * h / 2 := by ring
  rw [e5]
  linarith

include D K hδ hh

/-- **The mean of the diagonal.** -/
theorem diag_mean : |∫ x, dq k h x x ∂law f| ≤ 6 * h ^ 2 / δ ^ 3 + 7 * h / δ ^ 2 * spread f h := by
  have hU := D.dom
  set b := 7 * h / δ ^ 2
  have hqm : Measurable fun x => dq k h x x := (dq_meas K hU hδ).comp (measurable_id.prodMk measurable_id)
  have hqb : ∀ x, |dq k h x x| ≤ b := fun x => dq_sup K hU hδ hh x x
  have hav := integrable_avg (a := 0) hh D.integrable
  have hdv : Integrable (dev f h) := D.integrable.sub hav
  have i1 : Integrable fun x => avg f h 0 x * dq k h x x :=
    hav.mul_bdd (c := b) hqm.aestronglyMeasurable (.of_forall hqb)
  have i2 : Integrable fun x => dev f h x * dq k h x x :=
    hdv.mul_bdd (c := b) hqm.aestronglyMeasurable (.of_forall hqb)
  have e : ∫ x, dq k h x x ∂law f = (∫ x, avg f h 0 x * dq k h x x) + ∫ x, dev f h x * dq k h x x := by
    rw [D.int_law fun x => dq k h x x, ← integral_add i1 i2]; congr 1; ext x; rw [dev]; ring
  have b1 : |∫ x, avg f h 0 x * dq k h x x| ≤ 6 * h ^ 2 / δ ^ 3 := by
    have s1 := hasSum_cells (a := 0) hh i1
    have s2 := (hasSum_mass (a := 0) hh D.integrable).mul_right (6 * h ^ 2 / δ ^ 3)
    rw [D.mass, one_mul] at s2
    have key (j : ℤ) : |∫ x in cell h 0 j, avg f h 0 x * dq k h x x| ≤
        mass f h 0 j * (6 * h ^ 2 / δ ^ 3) := by
      have h0 := mass_nonneg (h := h) (a := 0) D.nonneg j
      simp only [avg]
      rw [setIntegral_step hh fun j x => mass f h 0 j / h * dq k h x x, integral_const_mul, abs_mul,
        abs_of_nonneg (by positivity)]
      calc _ ≤ mass f h 0 j / h * (h * (6 * h ^ 2 / δ ^ 3)) :=
            mul_le_mul_of_nonneg_left (diag_cell K hδ hh hU j) (by positivity)
        _ = _ := by field_simp
    rw [abs_le]
    exact ⟨hasSum_le (fun j => (abs_le.mp (key j)).1) s2.neg s1,
      hasSum_le (fun j => (abs_le.mp (key j)).2) s1 s2⟩
  have b2 : |∫ x, dev f h x * dq k h x x| ≤ b * spread f h := by
    rw [spread, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hdv.abs.const_mul b) (.of_forall fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hqb x) (norm_nonneg _)
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-- **The tail of the diagonal.** -/
theorem diag_tail (hn : 0 < n) {t b : ℝ} (ht : 0 < t) (hb : b = 7 * h / δ ^ 2) :
    sampleLaw f n {X | t + (6 * h ^ 2 / δ ^ 3 + b * spread f h) / n <
      |(∑ i, dq k h (X i) (X i)) / (n:ℝ) ^ 2|} ≤
      ENNReal.ofReal ((4 * (b ^ 2) ^ 2 / n ^ 2 + 12 * b ^ 2 * b ^ 2 / n ^ 3) / (n * t) ^ 4) := by
  have hP := D.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hqm : Measurable fun x => dq k h x x := (dq_meas K D.dom hδ).comp (measurable_id.prodMk measurable_id)
  have hqb : ∀ x, |dq k h x x| ≤ b := fun x => hb ▸ dq_sup K D.dom hδ hh x x
  have hV : ∫ x, dq k h x x ^ 2 ∂law f ≤ b ^ 2 := (le_abs_self _).trans <| mean_abs fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hqb x) 2
  refine le_trans (measure_mono ?_) (mean_tail (P := law f) hqm hqb hV hn (t := n * t) (by positivity))
  intro X hX
  simp only [mem_ofPred_eq] at hX ⊢
  have h1 := diag_mean D K hδ hh
  rw [← hb] at h1
  set E := ∫ x, dq k h x x ∂law f
  set M := 6 * h ^ 2 / δ ^ 3 + b * spread f h
  set A := (∑ i, dq k h (X i) (X i)) / (n:ℝ)
  have e : (∑ i, dq k h (X i) (X i)) / (n:ℝ) ^ 2 = A / n := by simp only [A]; field_simp
  rw [e, abs_div, abs_of_pos hn', lt_div_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne'] at hX
  have := abs_sub_abs_le_abs_sub A E
  linarith

end OracleCount.RegularSecond.LineSpline
