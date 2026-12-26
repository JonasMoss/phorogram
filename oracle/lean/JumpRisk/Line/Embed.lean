module

public import JumpRisk.Line.Uniform

/-! # A window of the line as a part of [0,1]

The window [o+Wα, o+Wβ] is moved to [α,β] by an affine map. The mass to the left of the window is
spread evenly over [0,α], and the mass to the right over [β,1]. No continuity is needed, so the new
density `emb` is explicit. It has bounded variation again. The same map moves the observations: the
map `move` is deterministic, monotone in each piece, and carries the law of an observation of f to
that of an observation of `emb`. So no coupling with additional random variables is needed. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open LineRisk

variable {f v : ℝ → ℝ} {M V o W α β x y : ℝ} {n : ℕ}

/-- A window. If it starts at the left end of [0,1], then f has no mass to its left. -/
structure Win (f : ℝ → ℝ) (o W α β : ℝ) : Prop where
  hW : 0 < W
  hα : 0 ≤ α
  hαβ : α < β
  hβ : β < 1
  left : α = 0 → below f (o+W*α) = 0

/-- The density on [0,1]. -/
def emb (f : ℝ → ℝ) (o W α β y : ℝ) : ℝ :=
  if y < α then below f (o+W*α)/α else if y ≤ β then W*f (o+W*y) else
    (1 - below f (o+W*β))/(1-β)

/-- The new place of an observation. -/
def move (f : ℝ → ℝ) (o W α β x : ℝ) : ℝ :=
  if x < o+W*α then α*(below f x/below f (o+W*α)) else if x < o+W*β then (x-o)/W else
    β + (1-β)*((below f x - below f (o+W*β))/(1 - below f (o+W*β)))

/-- A bound for the new density. -/
def embBound (f : ℝ → ℝ) (M o W α β : ℝ) : ℝ :=
  below f (o+W*α)/α + W*M + (1 - below f (o+W*β))/(1-β)

/-- A monotone function for the new density, with a jump at each end of the window. -/
def embVar (f v : ℝ → ℝ) (M o W α β y : ℝ) : ℝ :=
  W*v (o+W*y) + (if α ≤ y then embBound f M o W α β else 0) +
    if β < y then embBound f M o W α β else 0

theorem emb_mid (hy : y ∈ Icc α β) : emb f o W α β y = W*f (o+W*y) := by
  rw [emb, ite_eq_right hy.1.not_gt, ite_eq_left hy.2]

namespace Win
variable (w : Win f o W α β) (h : LineV f M v V)
include w h

theorem parts_nonneg : 0 ≤ below f (o+W*α)/α ∧ 0 ≤ W*M ∧ 0 ≤ (1 - below f (o+W*β))/(1-β) :=
  ⟨div_nonneg (h.below_mem _).1 w.hα, mul_nonneg w.hW.le h.M_nonneg,
    div_nonneg (sub_nonneg.mpr (h.below_mem _).2) (by linarith [w.hβ])⟩

theorem emb_mem (y : ℝ) : emb f o W α β y ∈ Icc 0 (embBound f M o W α β) := by
  obtain ⟨h1, h2, h3⟩ := w.parts_nonneg h
  have h4 : 0 ≤ W*f (o+W*y) := mul_nonneg w.hW.le (h.nonneg _)
  have h5 : W*f (o+W*y) ≤ W*M := mul_le_mul_of_nonneg_left (h.le _) w.hW.le
  unfold emb embBound
  split_ifs <;> constructor <;> linarith

omit w in
theorem emb_meas : Measurable (emb f o W α β) :=
  Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iic
    ((h.meas.comp (by fun_prop : Measurable fun y : ℝ => o+W*y)).const_mul _) measurable_const)

theorem emb_iint (a b : ℝ) : IntervalIntegrable (emb f o W α β) volume a b :=
  (intervalIntegrable_const (c := embBound f M o W α β)).mono_fun
    (emb_meas h).aestronglyMeasurable (ae_of_all _ fun y => by
      have h1 := w.emb_mem h y
      simp only [Real.norm_of_nonneg h1.1, Real.norm_of_nonneg (h1.1.trans h1.2)]
      exact h1.2)

/-- The distribution function of the new density. -/
theorem prim_emb : (∀ y, y ≤ α → prim (emb f o W α β) y = below f (o+W*α)/α*y) ∧
    (∀ y ∈ Icc α β, prim (emb f o W α β) y = below f (o+W*y)) ∧
    ∀ y, β ≤ y → prim (emb f o W α β) y =
      below f (o+W*β) + (1 - below f (o+W*β))/(1-β)*(y-β) := by
  have hi := w.emb_iint h
  have h1 (y : ℝ) (hy : y ≤ α) : prim (emb f o W α β) y = below f (o+W*α)/α*y := by
    have : ∫ t in (0:ℝ)..y, emb f o W α β t = ∫ _t in (0:ℝ)..y, below f (o+W*α)/α := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume α] with t ht hty
      have : t < α := by
        rcases le_total 0 y with h0 | h0
        · rw [uIoc_of_le h0] at hty; exact (hty.2.trans hy).lt_of_ne ht
        · rw [uIoc_of_ge h0] at hty; exact (hty.2.trans w.hα).lt_of_ne ht
      rw [emb, ite_eq_left this]
    rw [prim, this, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hα : prim (emb f o W α β) α = below f (o+W*α) := by
    rw [h1 α le_rfl]
    rcases eq_or_ne α 0 with h0 | h0
    · rw [w.left h0, h0]; simp
    · exact div_mul_cancel₀ _ h0
  have h2 (y : ℝ) (hy : y ∈ Icc α β) : prim (emb f o W α β) y = below f (o+W*y) := by
    have h3 : prim (emb f o W α β) y - prim (emb f o W α β) α =
        ∫ t in α..y, emb f o W α β t :=
      intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
    have h4 : ∫ t in α..y, emb f o W α β t = ∫ t in α..y, W*f (o+W*t) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hy.1] at ht
        exact emb_mid ⟨ht.1, ht.2.trans hy.2⟩
    rw [h4, intervalIntegral.integral_const_mul, copy_integral, ← h.below_sub, hα] at h3
    linarith
  refine ⟨h1, h2, fun y hy => ?_⟩
  have h3 : prim (emb f o W α β) y - prim (emb f o W α β) β =
      ∫ t in β..y, emb f o W α β t :=
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have h4 : ∫ t in β..y, emb f o W α β t = ∫ _t in β..y, (1 - below f (o+W*β))/(1-β) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le hy] at ht
    rw [emb, ite_eq_right (w.hαβ.trans ht.1).not_gt, ite_eq_right ht.1.not_ge]
  rw [h4, intervalIntegral.integral_const, smul_eq_mul, h2 β ⟨w.hαβ.le, le_rfl⟩] at h3
  linarith

theorem emb_bdens : BDens (emb f o W α β) (embBound f M o W α β) where
  meas := emb_meas h
  nonneg y := (w.emb_mem h y).1
  le y := (w.emb_mem h y).2
  mass := by
    have h1 := (w.prim_emb h).2.2 1 w.hβ.le
    rw [div_mul_cancel₀ _ (sub_pos.mpr w.hβ).ne'] at h1
    change prim _ 1 = 1
    linarith

theorem embVar_bound {x y : ℝ} (hxy : x ≤ y) :
    |emb f o W α β y - emb f o W α β x| ≤ embVar f v M o W α β y - embVar f v M o W α β x := by
  have hx := w.emb_mem h x
  have hy := w.emb_mem h y
  have hB : 0 ≤ embBound f M o W α β := hx.1.trans hx.2
  have hxy' : o+W*x ≤ o+W*y := by have := w.hW; gcongr
  have h1 : 0 ≤ W*v (o+W*y) - W*v (o+W*x) :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.mono hxy') w.hW.le)
  have h2 : |emb f o W α β y - emb f o W α β x| ≤ embBound f M o W α β := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  unfold embVar
  rcases lt_or_ge x α with hxα | hxα
  · rw [ite_eq_right hxα.not_ge, ite_eq_right (hxα.trans w.hαβ).not_gt]
    rcases lt_or_ge y α with hyα | hyα
    · rw [ite_eq_right hyα.not_ge, ite_eq_right (hyα.trans w.hαβ).not_gt, emb, emb,
        ite_eq_left hxα, ite_eq_left hyα, sub_self, abs_zero]
      linarith
    · rw [ite_eq_left hyα]
      split_ifs <;> linarith
  · rw [ite_eq_left hxα, ite_eq_left (hxα.trans hxy)]
    rcases lt_or_ge β x with hxβ | hxβ
    · rw [ite_eq_left hxβ, ite_eq_left (hxβ.trans_le hxy), emb, emb, ite_eq_right hxα.not_gt,
        ite_eq_right (hxα.trans hxy).not_gt, ite_eq_right hxβ.not_ge,
        ite_eq_right (hxβ.trans_le hxy).not_ge, sub_self, abs_zero]
      linarith
    · rw [ite_eq_right hxβ.not_gt]
      rcases lt_or_ge β y with hyβ | hyβ
      · rw [ite_eq_left hyβ]; linarith
      · rw [ite_eq_right hyβ.not_gt, emb_mid ⟨hxα, hxβ⟩, emb_mid ⟨hxα.trans hxy, hyβ⟩, ← mul_sub,
          abs_mul, abs_of_pos w.hW]
        have := mul_le_mul_of_nonneg_left (h.var _ _ hxy') w.hW.le
        linarith

/-- **The new density has bounded variation.** -/
theorem emb_vdens : VDens (emb f o W α β) (embBound f M o W α β) (embVar f v M o W α β) := by
  have hv : Monotone (embVar f v M o W α β) := fun x y hxy =>
    sub_nonneg.mp ((abs_nonneg _).trans (w.embVar_bound h hxy))
  have h1 : MonotoneOn (embVar f v M o W α β) (uIcc 0 1) := hv.monotoneOn _
  have h2 : BoundedVariationOn (emb f o W α β) (uIcc 0 1) := by
    refine ne_top_of_le_ne_top (h1.boundedVariationOn (C := |embVar f v M o W α β 0| +
      |embVar f v M o W α β 1|) fun x hx => ?_) (iSup_mono fun p => Finset.sum_le_sum fun i _ => ?_)
    · rw [uIcc_of_le zero_le_one] at hx
      have a1 := hv hx.1
      have a2 := hv hx.2
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (embVar f v M o W α β 0), abs_nonneg
        (embVar f v M o W α β 1), le_abs_self (embVar f v M o W α β 1),
        abs_nonneg (embVar f v M o W α β 0)]
    · rw [edist_dist, edist_dist]
      have := w.embVar_bound h (p.2.2.1 (Nat.le_succ i))
      exact ENNReal.ofReal_le_ofReal (this.trans (le_abs_self _))
  refine ⟨w.emb_bdens h, ?_, h2.intervalIntegrable_deriv.1, hv.monotoneOn _,
    fun x _ y _ hxy => w.embVar_bound h hxy⟩
  filter_upwards [ae_Ioo, ae_restrict_of_ae h2.ae_differentiableAt_of_mem_uIcc] with x hx hd
  exact (hd (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx)).hasDerivAt

end Win
end OracleCount.JumpRisk.OnLine
