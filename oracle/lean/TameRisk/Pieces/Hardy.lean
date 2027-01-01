module

public import TameRisk.Interface

/-! # One interval inside a piece

If g and g' are monotone on (l,r), then some constant c has ∫ (g-c)² ≤ (∫ |g'|^(2/3))³ over (l,r). So b_I(g)^(2/3) is
at most the integral of |g'|^(2/3) over I, with the constant 1, also for an interval that touches a pole. This replaces
the dyadic pieces of the written proof.

Proof. Let φ = |g'|^(2/3) and A = ∫ φ, and let |g'| fall. Then (t-l) φ(t) ≤ A. By Cauchy-Schwarz
(∫_x^r φ^(1/2) φ)² ≤ A ∫_x^r φ², and ∫_l^r ∫_x^r φ(t)² dt dx = ∫ (t-l) φ(t)² dt ≤ A². -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Pieces

variable {g : ℝ → ℝ} {l r : ℝ}

/-- The inequality for a general relation R between x and t. -/
theorem kernel {μ : Measure ℝ} [SFinite μ] {H : ℝ → ℝ≥0∞} (hH : Measurable H) {R : Set (ℝ × ℝ)}
    (hR : MeasurableSet R)
    (hk : ∀ᵐ t ∂μ, H t ^ (2/3:ℝ) * μ {x | (x,t) ∈ R} ≤ ∫⁻ t, H t ^ (2/3:ℝ) ∂μ) :
    ∫⁻ x, (∫⁻ t in {t | (x,t) ∈ R}, H t ∂μ) ^ 2 ∂μ ≤ (∫⁻ t, H t ^ (2/3:ℝ) ∂μ) ^ 3 := by
  set A := ∫⁻ t, H t ^ (2/3:ℝ) ∂μ
  have hm : Measurable fun t => (H t ^ (2/3:ℝ)) ^ 2 := by fun_prop
  have hRx (x : ℝ) : MeasurableSet {t | (x,t) ∈ R} := measurable_prodMk_left hR
  have hRt (t : ℝ) : MeasurableSet {x | (x,t) ∈ R} := measurable_prodMk_right hR
  have h1 (x : ℝ) : (∫⁻ t in {t | (x,t) ∈ R}, H t ∂μ) ^ 2 ≤
      A * ∫⁻ t in {t | (x,t) ∈ R}, (H t ^ (2/3:ℝ)) ^ 2 ∂μ := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict {t | (x,t) ∈ R})
      Real.HolderConjugate.two_two (f := fun t => H t ^ (1/3:ℝ)) (g := fun t => H t ^ (2/3:ℝ))
      (by fun_prop) (by fun_prop)
    have e1 (t : ℝ) : ((fun t => H t ^ (1/3:ℝ)) * fun t => H t ^ (2/3:ℝ)) t = H t := by
      simp only [Pi.mul_apply]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    have e2 (t : ℝ) : (H t ^ (1/3:ℝ)) ^ (2:ℝ) = H t ^ (2/3:ℝ) := by
      rw [← ENNReal.rpow_mul]; norm_num
    simp only [e1, e2, ENNReal.rpow_two] at h
    refine (pow_le_pow_left₀ zero_le h 2).trans ?_
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    norm_num
    exact mul_le_mul' (lintegral_mono' Measure.restrict_le_self le_rfl) le_rfl
  refine (lintegral_mono h1).trans ?_
  have e3 (x : ℝ) : ∫⁻ t in {t | (x,t) ∈ R}, (H t ^ (2/3:ℝ)) ^ 2 ∂μ =
      ∫⁻ t, R.indicator (fun p => (H p.2 ^ (2/3:ℝ)) ^ 2) (x,t) ∂μ := by
    rw [← lintegral_indicator (hRx x)]; rfl
  have hj : Measurable (R.indicator fun p : ℝ × ℝ => (H p.2 ^ (2/3:ℝ)) ^ 2) :=
    (hm.comp measurable_snd).indicator hR
  simp only [e3]
  rw [lintegral_const_mul _ hj.lintegral_prod_right', lintegral_lintegral_swap
    (f := fun x t => R.indicator (fun p => (H p.2 ^ (2/3:ℝ)) ^ 2) (x,t)) hj.aemeasurable,
    pow_succ' A 2]
  gcongr
  have e4 (t : ℝ) : ∫⁻ x, R.indicator (fun p => (H p.2 ^ (2/3:ℝ)) ^ 2) (x,t) ∂μ =
      H t ^ (2/3:ℝ) * (H t ^ (2/3:ℝ) * μ {x | (x,t) ∈ R}) := by
    rw [← mul_assoc, ← sq, ← setLIntegral_const, ← lintegral_indicator (hRt t)]; rfl
  simp only [e4]
  refine (lintegral_mono_ae (g := fun t => H t ^ (2/3:ℝ) * A) ?_).trans_eq ?_
  · filter_upwards [hk] with t ht
    gcongr
  · rw [lintegral_mul_const _ (by fun_prop), ← sq]

/-- An interval with a bounded derivative: the difference of the values. -/
theorem diff_le (hlr : l ≤ r) (hi : IntervalIntegrable (deriv g) volume l r) :
    ‖∫ t in l..r, deriv g t‖ₑ ≤ ∫⁻ t in Ioo l r, ‖deriv g t‖ₑ := by
  rw [intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo]
  exact eNorm_integral_le_lintegral_eNorm _

theorem int_of_le {C : ℝ≥0∞} (hC : C ≠ ∞) (hlr : l ≤ r)
    (h : ∀ t ∈ Ioo l r, ‖deriv g t‖ₑ ≤ C) : IntervalIntegrable (deriv g) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlr]
  refine ⟨(measurable_deriv g).aestronglyMeasurable, ?_⟩
  refine (setLIntegral_mono measurable_const h).trans_lt ?_
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top

theorem diff_eq (hd : DifferentiableOn ℝ g (Ioo l r)) {x y : ℝ} (hx : x ∈ Ioo l r)
    (hy : y ∈ Ioo l r) (hi : IntervalIntegrable (deriv g) volume x y) :
    ∫ t in x..y, deriv g t = g y - g x :=
  intervalIntegral.integral_deriv_eq_sub (fun _ ht => hd.differentiableAt
    (isOpen_Ioo.mem_nhds (ordConnected_Ioo.uIcc_subset hx hy ht))) hi

/-- The case that |g'| falls. -/
theorem piece_anti (hlr : l < r) (hd : DifferentiableOn ℝ g (Ioo l r))
    (ha : AntitoneOn (fun t => ‖deriv g t‖ₑ) (Ioo l r)) : ∃ c, ∫⁻ x in Ioo l r, ‖g x - c‖ₑ ^ 2 ≤
      (∫⁻ x in Ioo l r, ‖deriv g x‖ₑ ^ (2/3:ℝ)) ^ 3 := by
  obtain ⟨m, hm⟩ := nonempty_Ioo.mpr hlr
  have hi (x) (hx : x ∈ Ioo l r) : IntervalIntegrable (deriv g) volume x r :=
    int_of_le (C := ‖deriv g x‖ₑ) eNorm_ne_top hx.2.le fun t ht => ha hx ⟨hx.1.trans ht.1, ht.2⟩ ht.1.le
  refine ⟨g m + ∫ t in m..r, deriv g t, ?_⟩
  have hk := kernel (μ := volume.restrict (Ioo l r)) (measurable_deriv g).eNorm
    (R := {p | p.1 < p.2}) (measurableSet_lt measurable_fst measurable_snd) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Measure.restrict_apply (show MeasurableSet {x : ℝ | x < t} from measurableSet_Iio),
        ← setLIntegral_const]
      have e : {x | (x,t) ∈ {p : ℝ × ℝ | p.1 < p.2}} ∩ Ioo l r ⊆ Ioo l r := inter_subset_right
      refine (setLIntegral_mono' (measurableSet_Iio.inter measurableSet_Ioo) fun x hx => ?_).trans (lintegral_mono_set e)
      exact ENNReal.rpow_le_rpow (ha hx.2 ht (le_of_lt hx.1)) (by norm_num))
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun x hx => ?_) hk
  have e : g x - (g m + ∫ t in m..r, deriv g t) = -∫ t in x..r, deriv g t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hi x hx).trans (hi m hm).symm) (hi m hm)
    rw [diff_eq hd hx hm ((hi x hx).trans (hi m hm).symm)] at h1
    linarith
  rw [e, eNorm_neg]
  refine pow_le_pow_left₀ zero_le ((diff_le hx.2.le (hi x hx)).trans ?_) 2
  change _ ≤ ∫⁻ t in {t : ℝ | x < t}, ‖deriv g t‖ₑ ∂volume.restrict (Ioo l r)
  rw [Measure.restrict_restrict (show MeasurableSet {t : ℝ | x < t} from measurableSet_Ioi)]
  exact lintegral_mono_set fun t ht => ⟨ht.1, hx.1.trans ht.1, ht.2⟩

/-- The case that |g'| rises. -/
theorem piece_mono (hlr : l < r) (hd : DifferentiableOn ℝ g (Ioo l r))
    (ha : MonotoneOn (fun t => ‖deriv g t‖ₑ) (Ioo l r)) : ∃ c, ∫⁻ x in Ioo l r, ‖g x - c‖ₑ ^ 2 ≤
      (∫⁻ x in Ioo l r, ‖deriv g x‖ₑ ^ (2/3:ℝ)) ^ 3 := by
  obtain ⟨m, hm⟩ := nonempty_Ioo.mpr hlr
  have hi (x) (hx : x ∈ Ioo l r) : IntervalIntegrable (deriv g) volume l x :=
    int_of_le (C := ‖deriv g x‖ₑ) eNorm_ne_top hx.1.le fun t ht => ha ⟨ht.1, ht.2.trans hx.2⟩ hx ht.2.le
  refine ⟨g m - ∫ t in l..m, deriv g t, ?_⟩
  have hk := kernel (μ := volume.restrict (Ioo l r)) (measurable_deriv g).eNorm
    (R := {p | p.2 < p.1}) (measurableSet_lt measurable_snd measurable_fst) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Measure.restrict_apply (show MeasurableSet {x : ℝ | t < x} from measurableSet_Ioi),
        ← setLIntegral_const]
      have e : {x | (x,t) ∈ {p : ℝ × ℝ | p.2 < p.1}} ∩ Ioo l r ⊆ Ioo l r := inter_subset_right
      refine (setLIntegral_mono' (measurableSet_Ioi.inter measurableSet_Ioo) fun x hx => ?_).trans (lintegral_mono_set e)
      exact ENNReal.rpow_le_rpow (ha ht hx.2 (le_of_lt hx.1)) (by norm_num))
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun x hx => ?_) hk
  have e : g x - (g m - ∫ t in l..m, deriv g t) = ∫ t in l..x, deriv g t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi m hm) ((hi m hm).symm.trans (hi x hx))
    rw [diff_eq hd hm hx ((hi m hm).symm.trans (hi x hx))] at h1
    linarith
  rw [e]
  refine pow_le_pow_left₀ zero_le ((diff_le hx.1.le (hi x hx)).trans ?_) 2
  change _ ≤ ∫⁻ t in {t : ℝ | t < x}, ‖deriv g t‖ₑ ∂volume.restrict (Ioo l r)
  rw [Measure.restrict_restrict (show MeasurableSet {t : ℝ | t < x} from measurableSet_Iio)]
  exact lintegral_mono_set fun t ht => ⟨ht.2, ht.1, ht.2.trans hx.2⟩

/-- **An interval inside a piece**, also at a pole. -/
theorem piece (hlr : l < r) (hd : DifferentiableOn ℝ g (Ioo l r)) (hg : Mono g (Ioo l r))
    (hg' : Mono (deriv g) (Ioo l r)) : ∃ c, ∫⁻ x in Ioo l r, ‖g x - c‖ₑ ^ 2 ≤
      (∫⁻ x in Ioo l r, ‖deriv g x‖ₑ ^ (2/3:ℝ)) ^ 3 := by
  have hs : (∀ t ∈ Ioo l r, 0 ≤ deriv g t) ∨ ∀ t ∈ Ioo l r, deriv g t ≤ 0 := by
    rcases hg with h | h
    · exact Or.inl fun t ht => by
        rw [← derivWithin_of_isOpen isOpen_Ioo ht]; exact h.derivWithin_nonneg
    · exact Or.inr fun t ht => by
        rw [← derivWithin_of_isOpen isOpen_Ioo ht]; exact h.derivWithin_nonpos
  have key : MonotoneOn (fun t => |deriv g t|) (Ioo l r) ∨
      AntitoneOn (fun t => |deriv g t|) (Ioo l r) := by
    rcases hs with h | h <;> rcases hg' with h' | h'
    · exact Or.inl (h'.congr fun t ht => (abs_of_nonneg (h t ht)).symm)
    · exact Or.inr (h'.congr fun t ht => (abs_of_nonneg (h t ht)).symm)
    · exact Or.inr (h'.neg.congr fun t ht => (abs_of_nonpos (h t ht)).symm)
    · exact Or.inl (h'.neg.congr fun t ht => (abs_of_nonpos (h t ht)).symm)
  simp only [← Real.norm_eq_abs] at key
  rcases key with h | h
  · exact piece_mono hlr hd fun x hx y hy hxy => eNorm_le_iff_norm_le.mpr (h hx hy hxy)
  · exact piece_anti hlr hd fun x hx y hy hxy => eNorm_le_iff_norm_le.mpr (h hx hy hxy)

end OracleCount.TameRisk.Pieces
