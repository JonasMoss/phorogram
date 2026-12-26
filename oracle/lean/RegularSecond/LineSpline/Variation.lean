module

public import RegularSecond.LineSpline.Dom

/-! # The modulus of the slope bounds its variation inside bins -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {u v w : ℝ → ℝ} {C T h x t : ℝ} {j : ℤ}

/-- A measurable function in L², zero outside U, with modulus $(Ct)^{1/2}$ on U up to T. -/
structure Mod (U : Set ℝ) (v : ℝ → ℝ) (C T : ℝ) : Prop where
  meas : Measurable v
  sq : MemLp v 2 volume
  off : ∀ x ∉ U, v x = 0
  pos : 0 ≤ C
  shift : ∀ t ∈ Ioc 0 T, ∫ x in U, (v (x + t) - v x) ^ 2 ≤ C * t

theorem shift_memLp (hv : MemLp v 2 volume) (t : ℝ) : MemLp (fun x => v (x + t)) 2 volume :=
  hv.comp_measurePreserving (measurePreserving_add_right volume t)

theorem Mod.shift_lint (H : Mod U v C T) (ht : t ∈ Ioc 0 T) :
    ∫⁻ x in U, ENNReal.ofReal ((v (x + t) - v x) ^ 2) ≤ ENNReal.ofReal (C * t) := by
  have hi : Integrable (fun x => (v (x + t) - v x) ^ 2) (volume.restrict U) :=
    ((shift_memLp H.sq t).sub H.sq).integrable_sq.integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (H.shift t ht)

open Classical in
/-- The squared difference of two points in the same bin. -/
def same (v : ℝ → ℝ) (h x y : ℝ) : ℝ≥0∞ :=
  if bin h 0 x = bin h 0 y then ENNReal.ofReal ((v y - v x) ^ 2) else 0

theorem same_meas (hv : Measurable v) (h : ℝ) : Measurable (Function.uncurry (same v h)) := by
  classical
  refine Measurable.ite (measurableSet_eq_fun ((measurable_bin h 0).comp measurable_fst)
    ((measurable_bin h 0).comp measurable_snd)) ?_ measurable_const
  exact (((hv.comp measurable_snd).sub (hv.comp measurable_fst)).pow_const 2).ennreal_ofReal

theorem same_symm (v : ℝ → ℝ) (h x y : ℝ) : same v h x y = same v h y x := by
  simp only [same, eq_comm (a := bin h 0 x)]
  rw [show (v y - v x) ^ 2 = (v x - v y) ^ 2 by ring]

/-- Integral over all pairs with a fixed positive difference. -/
theorem same_shift (H : Mod U v C T) (hU : IsDom U) (hh : 0 < h) (hT : h ≤ T) (ht : 0 < t) :
    ∫⁻ x, same v h x (x + t) ≤ (Icc (-h) h).indicator (fun _ => ENNReal.ofReal (C * h)) t := by
  by_cases hth : t ≤ h
  · rw [indicator_of_mem (show t ∈ Icc (-h) h from ⟨by linarith, hth⟩)]
    refine le_trans ?_ ((H.shift_lint ⟨ht, hth.trans hT⟩).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hth H.pos)))
    rw [← lintegral_indicator hU.meas]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, same]; split_ifs
      exacts [le_rfl, zero_le]
    · rw [same]; split_ifs with hb
      · have : x + t ∉ U := fun hc => hx (hU.side hh (j := bin h 0 x) (hb ▸ mem_bin hh _) (mem_bin hh x) hc)
        rw [H.off x hx, H.off _ this]; simp
      · exact zero_le
  · have e (x : ℝ) : same v h x (x + t) = 0 := by
      rw [same, ite_eq_right fun hb => hth ?_]
      have h1 := mem_bin hh x
      have h2 := mem_bin hh (x + t)
      rw [← hb] at h2
      have := h1.1; have := h2.2
      nlinarith
    simp [e]

theorem same_shift' (H : Mod U v C T) (hU : IsDom U) (hh : 0 < h) (hT : h ≤ T) (ht : t ≠ 0) :
    ∫⁻ x, same v h x (x + t) ≤ (Icc (-h) h).indicator (fun _ => ENNReal.ofReal (C * h)) t := by
  rcases lt_or_gt_of_ne ht with h1 | h1
  · have h2 := same_shift H hU hh hT (neg_pos.mpr h1)
    have e : ∫⁻ x, same v h x (x + t) = ∫⁻ x, same v h x (x + -t) := by
      rw [← lintegral_add_right_eq_self (fun x => same v h x (x + t)) (-t)]
      refine lintegral_congr fun x => ?_
      rw [same_symm, neg_add_cancel_right]
    rw [e]
    refine h2.trans (le_of_eq ?_)
    simp only [indicator, mem_Icc]
    congr 1
    rw [eq_iff_iff]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · exact same_shift H hU hh hT h1

/-- **Variation.** -/
theorem Mod.var (H : Mod U v C T) (hU : IsDom U) (hh : 0 < h) (hT : h ≤ T) :
    ∫ x, dev v h x ^ 2 ≤ 2 * C * h := by
  have hC := H.pos
  have hd := (dev_memLp hh H.sq).integrable_sq
  have hm := same_meas H.meas h
  have key : ∫⁻ x, ENNReal.ofReal (dev v h x ^ 2) ≤ ENNReal.ofReal (1 / h) * ∫⁻ x, ∫⁻ y, same v h x y := by
    rw [← lintegral_const_mul _ (f := fun x => ∫⁻ y, same v h x y) hm.lintegral_prod_right']
    refine lintegral_mono fun x => ?_
    have : IsFiniteMeasure (volume.restrict (cell h 0 (bin h 0 x))) :=
      ⟨by simpa using (volume_cell_ne_top _).lt_top⟩
    have hL : MemLp (fun y => v x - v y) 2 (volume.restrict (cell h 0 (bin h 0 x))) :=
      (memLp_const (v x)).sub (H.sq.restrict _)
    have e : ∫⁻ y, same v h x y = ENNReal.ofReal (∫ y in cell h 0 (bin h 0 x), (v x - v y) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (.of_forall fun _ => sq_nonneg _),
        ← lintegral_indicator (measurableSet_cell _ _ _)]
      congr 1; ext y
      simp only [same, indicator, ← bin_eq_iff hh, eq_comm (a := bin h 0 x)]
      split_ifs <;> [(congr 1; ring); rfl]
    dsimp only
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := sq_setInt_le (volume_cell_ne_top _) hL
    rw [volume_cell hh] at h1
    rw [dev_eq hh H.sq, div_pow, div_le_iff₀ (by positivity)]
    refine h1.trans_eq (by field_simp)
  have e2 : ∫⁻ x, ∫⁻ y, same v h x y = ∫⁻ t, ∫⁻ x, same v h x (x + t) := by
    have e (x : ℝ) : ∫⁻ y, same v h x y = ∫⁻ t, same v h x (x + t) :=
      (lintegral_add_left_eq_self (fun y => same v h x y) x).symm
    simp only [e]
    refine lintegral_lintegral_swap ?_
    exact (hm.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).aemeasurable
  have h3 : ∫⁻ t, ∫⁻ x, same v h x (x + t) ≤ ENNReal.ofReal (C * h * (2 * h)) := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    refine (lintegral_mono_ae (h0.mono fun t ht => same_shift' H hU hh hT ht)).trans ?_
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [e2] at key
  replace key := key.trans (mul_le_mul_right h3 _)
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hd (.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  refine key.trans_eq ?_
  field_simp

end OracleCount.RegularSecond.LineSpline
