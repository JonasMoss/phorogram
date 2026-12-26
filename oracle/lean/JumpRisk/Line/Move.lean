module

public import JumpRisk.Line.Embed

/-! # Moving the sample

`move` carries the law of an observation of f to that of an observation of the density `emb`. The
reason is that both distribution functions agree along the map. In the window the counts of the two
samples are the same, so losses of bins agree up to the scale W. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open LineRisk

variable {f v : ℝ → ℝ} {M V o W α β x y l r : ℝ} {n : ℕ}

/-- The two samples have the same counts in the window. -/
def Same (o W α β : ℝ) (X Y : Fin n → ℝ) : Prop :=
  ∀ l r, α ≤ l → l ≤ r → r ≤ β → sampleMass Y l r = sampleMass X (o+W*l) (o+W*r)

/-- The moved sample. -/
def moveAll (f : ℝ → ℝ) (o W α β : ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ := move f o W α β (X i)

namespace Win
variable (w : Win f o W α β) (h : LineV f M v V)
include w h

omit h in
theorem move_mid (h1 : o+W*α ≤ x) (h2 : x < o+W*β) :
    move f o W α β x = (x-o)/W ∧ (x-o)/W ∈ Ico α β := by
  have hW := w.hW
  refine ⟨by rw [move, ite_eq_right h1.not_gt, ite_eq_left h2], ?_, ?_⟩
  · rw [le_div_iff₀ hW]; linarith
  · rw [div_lt_iff₀ hW]; linarith

theorem move_left (h1 : x < o+W*α) : move f o W α β x ≤ α ∧
    (below f x ≠ below f (o+W*α) → move f o W α β x < α ∨ α = 0) := by
  have h2 := h.below_mono h1.le
  have h3 := (h.below_mem x).1
  rw [move, ite_eq_left h1]
  constructor
  · exact mul_le_of_le_one_right w.hα (div_le_one_of_le₀ h2 (h3.trans h2))
  · intro hne
    rcases eq_or_ne α 0 with h0 | h0
    · exact Or.inr h0
    · have h4 := h2.lt_of_ne hne
      exact Or.inl (mul_lt_of_lt_one_right (w.hα.lt_of_ne' h0)
        ((div_lt_one (h3.trans_lt h4)).mpr h4))

theorem move_right (h2 : o+W*β ≤ x) : β ≤ move f o W α β x := by
  have h1 : o+W*α < o+W*β := by have := w.hW; have := w.hαβ; gcongr
  rw [move, ite_eq_right (h1.trans_le h2).not_gt, ite_eq_right h2.not_gt]
  refine le_add_of_nonneg_right (mul_nonneg (by linarith [w.hβ]) (div_nonneg ?_ ?_))
  · exact sub_nonneg.mpr (h.below_mono h2)
  · exact sub_nonneg.mpr (h.below_mem _).2

/-- **The distribution functions agree along the map.** -/
theorem prim_move (x : ℝ) : prim (emb f o W α β) (move f o W α β x) = below f x := by
  obtain ⟨e1, e2, e3⟩ := w.prim_emb h
  have hW := w.hW
  rcases lt_or_ge x (o+W*α) with h1 | h1
  · rw [e1 _ (w.move_left h h1).1, move, ite_eq_left h1]
    have h2 := h.below_mono h1.le
    have h3 := (h.below_mem x).1
    rcases eq_or_ne (below f (o+W*α)) 0 with h0 | h0
    · rw [h0]; simp only [zero_div, zero_mul]; linarith
    · have hα : α ≠ 0 := fun h4 => h0 (w.left h4)
      field_simp
  rcases lt_or_ge x (o+W*β) with h2 | h2
  · obtain ⟨a1, a2⟩ := w.move_mid h1 h2
    rw [a1, e2 _ (Ico_subset_Icc_self a2)]
    congr 1; field_simp; ring
  · rw [e3 _ (w.move_right h h2), move, ite_eq_right h1.not_gt, ite_eq_right h2.not_gt]
    have h3 := h.below_mono h2
    have h4 := (h.below_mem x).2
    have h5 : 1-β ≠ 0 := (sub_pos.mpr w.hβ).ne'
    rcases eq_or_ne (1 - below f (o+W*β)) 0 with h0 | h0
    · rw [h0]; simp only [zero_div, zero_mul]; linarith
    · field_simp; ring

omit w in
theorem move_meas : Measurable (move f o W α β) := by
  have := h.below_cont.measurable
  unfold move
  exact Measurable.ite measurableSet_Iio (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop))

/-- **The law of a moved observation.** -/
theorem move_law : MeasurePreserving (move f o W α β) (tailLaw f) (densLaw (emb f o W α β)) := by
  have := h.density.prob
  have := (w.emb_bdens h).prob
  have hm : Measurable (move f o W α β) := move_meas h
  have : IsProbabilityMeasure ((tailLaw f).map (move f o W α β)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨hm, law_unique (w.emb_bdens h).mono ?_ (w.emb_bdens h).map⟩
  rw [Measure.map_map (w.emb_bdens h).cont.measurable hm]
  exact (congrArg (fun F => Measure.map F (tailLaw f)) (funext (w.prim_move h))).trans h.below_law

theorem moveAll_law (n : ℕ) : MeasurePreserving (moveAll f o W α β)
    (sampleLaw n (tailLaw f)) (iidLaw (densLaw (emb f o W α β)) n) := by
  have := h.density.prob
  have := (w.emb_bdens h).prob
  exact measurePreserving_pi (fun _ : Fin n => tailLaw f) (fun _ => densLaw (emb f o W α β))
    fun _ => w.move_law h

/-- **The counts agree in the window.** -/
theorem ae_same (n : ℕ) : ∀ᵐ X ∂sampleLaw n (tailLaw f), Same o W α β X (moveAll f o W α β X) := by
  have := h.density.prob
  have hW := w.hW
  have h1 : ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ i, below f (X i) ≠ below f (o+W*α) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => tailLaw f) i
      ).quasiMeasurePreserving.ae (h.ae_ne _)
  filter_upwards [h1] with X hX l r hl hlr hr
  have key (i : Fin n) : (l ≤ moveAll f o W α β X i ∧ moveAll f o W α β X i < r) ↔
      (o+W*l ≤ X i ∧ X i < o+W*r) := by
    have a1 : o+W*α ≤ o+W*l := by gcongr
    have a2 : o+W*r ≤ o+W*β := by gcongr
    unfold moveAll
    rcases lt_or_ge (X i) (o+W*α) with h2 | h2
    · refine ⟨fun h3 => ?_, fun h3 => absurd (a1.trans h3.1) h2.not_ge⟩
      rcases (w.move_left h h2).2 (hX i) with h4 | h4
      · exact absurd (hl.trans h3.1) h4.not_ge
      · have h5 := hX i
        have h6 := h.below_mono h2.le
        rw [w.left h4] at h5 h6
        exact absurd (le_antisymm h6 (h.below_mem _).1) h5
    rcases lt_or_ge (X i) (o+W*β) with h3 | h3
    · rw [(w.move_mid h2 h3).1, le_div_iff₀ hW, div_lt_iff₀ hW]
      constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
    · exact ⟨fun h4 => absurd (hr.trans (w.move_right h h3)) h4.2.not_ge,
        fun h4 => absurd (a2.trans h3) h4.2.not_ge⟩
  simp only [sampleMass, key]

end Win

/-- The mean of a function of the moved sample. -/
theorem preserve_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {ν : Measure B} {g : A → B} (hg : MeasurePreserving g μ ν) {G : B → ℝ} (hG : Integrable G ν) :
    ∫ x, G (g x) ∂μ = ∫ y, G y ∂ν := by
  rw [← hg.map_eq, integral_map hg.measurable.aemeasurable]
  rw [hg.map_eq]; exact hG.aestronglyMeasurable

/-- Losses of bins agree up to the scale. -/
theorem Same.bin {X Y : Fin n → ℝ} (h : Same o W α β X Y) (hW : 0 < W) (hl : α ≤ l) (hlr : l < r)
    (hr : r ≤ β) :
    binLossOf (emb f o W α β) Y l r = W*binLossOf f X (o+W*l) (o+W*r) := by
  rw [binLossOf, binLossOf, ← copy_integral o (fun x => (f x - sampleHeight X (o+W*l) (o+W*r))^2),
    ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hlr.le] at hy
  have h2 : sampleHeight Y l r = W*sampleHeight X (o+W*l) (o+W*r) := by
    have := (sub_pos.mpr hlr).ne'
    rw [sampleHeight, sampleHeight, h l r hl hlr.le hr, show o+W*r-(o+W*l) = W*(r-l) by ring]
    field_simp
  rw [emb_mid ⟨hl.trans hy.1, hy.2.trans hr⟩, h2]; ring

/-- The slope of the new density in the window. -/
theorem deriv_emb (hy : y ∈ Ioo α β) : deriv (emb f o W α β) y = W^2*deriv f (o+W*y) := by
  rw [← deriv_copy]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx using emb_mid (Ioo_subset_Icc_self hx)

/-- The integral in the limit scales with W. -/
theorem rate_emb (h : LineV f M v V) (hW : 0 < W) (hl : α ≤ l) (hlr : l ≤ r) (hr : r ≤ β) :
    ∫ y in l..r, rate (emb f o W α β) y = W * ∫ x in o+W*l..o+W*r, rate f x := by
  rw [← copy_integral, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume r] with y hy1 hy
  rw [uIoc_of_le hlr] at hy
  have hy2 : y ∈ Ioo α β := ⟨hl.trans_lt hy.1, (hy.2.lt_of_ne hy1).trans_le hr⟩
  have h0 := mul_nonneg (h.nonneg (o+W*y)) (abs_nonneg (deriv f (o+W*y)))
  rw [rate, rate, emb_mid (Ioo_subset_Icc_self hy2), deriv_emb hy2, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ W^2),
    show W*f (o+W*y)*(W^2*|deriv f (o+W*y)|) = W^3*(f (o+W*y)*|deriv f (o+W*y)|) by ring,
    Real.mul_rpow (by positivity) h0]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le]
  norm_num
  ring

end OracleCount.JumpRisk.OnLine
