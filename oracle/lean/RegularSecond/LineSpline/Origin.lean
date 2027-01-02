module

public import RegularSecond.LineSpline.Dom

/-! # Bin oscillation with a movable origin on the full line -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

/-- A nonzero shift is allowed only on the full line. -/
def Aligned (U : Set ℝ) (b : ℝ) : Prop := b = 0 ∨ U = univ

namespace Shift
variable {U : Set ℝ} {e w : ℝ → ℝ} {h x y b : ℝ} {j : ℤ}

theorem side (hU : IsDom U) (hb : Aligned U b) (hh : 0 < h)
    (hx : x ∈ cell h b j) (hy : y ∈ cell h b j) (hu : x ∈ U) : y ∈ U := by
  rcases hb with rfl | rfl
  · exact hU.side hh hx hy hu
  · exact mem_univ _

theorem cell_sub (hx : x ∈ cell h b j) (hy : y ∈ cell h b j) : Ioc x y ⊆ cell h b j :=
  fun _ ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩

def dev (b : ℝ) (e : ℝ → ℝ) (h x : ℝ) : ℝ := e x - avg e h b x

theorem mem_bin (hh : 0 < h) (x : ℝ) : x ∈ cell h b (bin h b x) := (bin_eq_iff hh).mp rfl

theorem dev_memLp (b : ℝ) (hh : 0 < h) (he : MemLp e 2 volume) : MemLp (dev b e h) 2 volume :=
  he.sub (memLp_avg hh he)

theorem avg_meas (b : ℝ) (e : ℝ → ℝ) (h : ℝ) : Measurable (avg e h b) :=
  measurable_step h b fun j => mass e h b j / h

theorem dev_meas (b : ℝ) (he : Measurable e) (h : ℝ) : Measurable (dev b e h) := he.sub (avg_meas b e h)

theorem memLp_cell (b : ℝ) (he : MemLp e 2 volume) (h : ℝ) (j : ℤ) : IntegrableOn e (cell h b j) := by
  have : IsFiniteMeasure (volume.restrict (cell h b j)) :=
    ⟨by simpa using (volume_cell_ne_top j).lt_top⟩
  exact (he.restrict _).integrable one_le_two

/-- A deviation is an average of differences. -/
theorem dev_eq (b : ℝ) (hh : 0 < h) (he : MemLp e 2 volume) (x : ℝ) :
    dev b e h x = (∫ y in cell h b (bin h b x), (e x - e y)) / h := by
  rw [integral_sub (integrableOn_const (volume_cell_ne_top _)) (memLp_cell b he _ _),
    setIntegral_const_cell hh, dev, avg, mass]
  field_simp

/-- If differences in the bin are at most B, so is the deviation. -/
theorem dev_le (b : ℝ) (hh : 0 < h) (he : MemLp e 2 volume) {B : ℝ}
    (hB : ∀ y ∈ cell h b (bin h b x), |e x - e y| ≤ B) : |dev b e h x| ≤ B := by
  rw [dev_eq b hh he, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := b)
    (bin h b x)).lt_top (f := fun y => e x - e y) (C := B) fun y hy => by
      rw [Real.norm_eq_abs]; exact hB y hy
  rwa [volume_cell hh, Real.norm_eq_abs] at this

variable (hU : IsDom U) (H : H1 U e w) (hh : 0 < h)
variable (hb : Aligned U b)
include hU H hh hb

/-- Differences within a cell. -/
theorem pair (hx : x ∈ cell h b j) (hy : y ∈ cell h b j) :
    (e x - e y) ^ 2 ≤ h * ∫ t in cell h b j, w t ^ 2 := by
  have key : ∀ {x y : ℝ}, x ∈ cell h b j → y ∈ cell h b j → x ≤ y →
      (e x - e y) ^ 2 ≤ h * ∫ t in cell h b j, w t ^ 2 := by
    intro x y hx hy hxy
    rw [← neg_sq, neg_sub, show e y - e x = ∫ t in x..y, w t by
      rcases hb with rfl | rfl
      · exact H.incell hU hh hx hy
      · exact H.ftc _ (mem_univ _) _ (mem_univ _), intervalIntegral.integral_of_le hxy]
    refine (sq_setInt_le measure_Ioc_lt_top.ne (H.slope.restrict _)).trans (mul_le_mul ?_ ?_
      (integral_nonneg fun _ => sq_nonneg _) hh.le)
    · rw [← volume_cell (a := b) hh j]
      exact measureReal_mono (cell_sub hx hy) (volume_cell_ne_top j)
    · exact setIntegral_mono_set H.slope.integrable_sq.integrableOn
        (.of_forall fun _ => sq_nonneg _) (cell_sub hx hy).eventuallySubset
  rcases le_total x y with h' | h'
  · exact key hx hy h'
  · rw [← neg_sq, neg_sub]; exact key hy hx h'

/-- **Oscillation in one bin.** -/
theorem osc (x : ℝ) : dev b e h x ^ 2 ≤ h ^ 2 * avg (fun t => w t ^ 2) h b x := by
  have e1 : h ^ 2 * avg (fun t => w t ^ 2) h b x = h * ∫ t in cell h b (bin h b x), w t ^ 2 := by
    rw [avg, mass]; field_simp
  rw [e1]
  have h0 : 0 ≤ h * ∫ t in cell h b (bin h b x), w t ^ 2 :=
    mul_nonneg hh.le (integral_nonneg fun _ => sq_nonneg _)
  rw [← sq_abs, ← sq_sqrt h0]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (dev_le b hh H.sq fun y hy => abs_le_sqrt (pair hU H hh hb (mem_bin hh x) hy)) 2

theorem osc_sup (x : ℝ) : dev b e h x ^ 2 ≤ h * ∫ t, w t ^ 2 := by
  refine (osc hU H hh hb x).trans ?_
  have : avg (fun t => w t ^ 2) h b x ≤ (∫ t, w t ^ 2) / h := by
    rw [avg]; gcongr
    exact setIntegral_le_integral H.slope.integrable_sq (.of_forall fun _ => sq_nonneg _)
  calc _ ≤ h ^ 2 * ((∫ t, w t ^ 2) / h) := by gcongr
    _ = _ := by field_simp

/-- Poincaré on the bins. -/
theorem osc_sq : ∫ x, dev b e h x ^ 2 ≤ h ^ 2 * ∫ t, w t ^ 2 := by
  have hi := H.slope.integrable_sq
  rw [← integral_avg (a := b) hh hi, ← integral_const_mul]
  exact integral_mono (dev_memLp b hh H.sq).integrable_sq ((integrable_avg hh hi).const_mul _)
    (osc hU H hh hb)

end Shift
end OracleCount.RegularSecond.LineSpline
