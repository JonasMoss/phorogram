module

public import RegularSecond.Shared.Cells
public import RegularSecond.GoalsLineExact

/-! # Functions with a slope in L² on ℝ or (0,∞)

Everything is 0 outside U, which is ℝ or (0,∞), so a cell of a grid with origin 0 lies in U or
outside it. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {e e₁ v w u : ℝ → ℝ} {h x y : ℝ} {j : ℤ}

/-- The two open domains. -/
def IsDom (U : Set ℝ) : Prop := U = univ ∨ U = Ioi 0

theorem IsDom.meas (hU : IsDom U) : MeasurableSet U := by
  rcases hU with rfl | rfl
  exacts [.univ, measurableSet_Ioi]

theorem IsDom.up (hU : IsDom U) (hx : x ∈ U) (h : x ≤ y) : y ∈ U := by
  rcases hU with rfl | rfl
  exacts [mem_univ _, lt_of_lt_of_le hx h]

/-- Cells do not cross the boundary. -/
theorem IsDom.side (hU : IsDom U) (hh : 0 < h) (hx : x ∈ cell h 0 j) (hy : y ∈ cell h 0 j)
    (h' : x ∈ U) : y ∈ U := by
  rcases hU with rfl | rfl
  · exact mem_univ _
  · obtain ⟨a1, a2⟩ := hx
    obtain ⟨b1, b2⟩ := hy
    have h' : 0 < x := h'
    have h2 : (0:ℝ) < ((j + 1 : ℤ) : ℝ) := by
      push_cast
      by_contra hc
      nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hc)) hh.le]
    have h3 : 0 < j + 1 := by exact_mod_cast h2
    have h4 : (0:ℝ) ≤ j := by exact_mod_cast (by omega : 0 ≤ j)
    exact lt_of_le_of_lt (by positivity) b1

/-- e has slope w on U, both are in L² and vanish outside U. -/
structure H1 (U : Set ℝ) (e w : ℝ → ℝ) : Prop where
  sq : MemLp e 2 volume
  slope : MemLp w 2 volume
  off : ∀ x ∉ U, e x = 0
  offs : ∀ x ∉ U, w x = 0
  ftc : ∀ x ∈ U, ∀ y ∈ U, e y - e x = ∫ t in x..y, w t

theorem ii_of (hw : MemLp w 2 volume) (a b : ℝ) : IntervalIntegrable w volume a b :=
  ((hw.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem cell_sub (hx : x ∈ cell h 0 j) (hy : y ∈ cell h 0 j) : Ioc x y ⊆ cell h 0 j :=
  fun _ ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩

/-- Inside every cell e is a primitive of w. -/
theorem H1.incell (H : H1 U e w) (hU : IsDom U) (hh : 0 < h) (hx : x ∈ cell h 0 j)
    (hy : y ∈ cell h 0 j) : e y - e x = ∫ t in x..y, w t := by
  by_cases h' : x ∈ U
  · exact H.ftc x h' y (hU.side hh hx hy h')
  · have hy' : y ∉ U := fun hc => h' (hU.side hh hy hx hc)
    rw [H.off x h', H.off y hy', sub_zero, intervalIntegral.integral_zero_ae]
    refine .of_forall fun t ht => H.offs t fun hc => h' (hU.side hh (j := j) ?_ hx hc)
    rcases le_total x y with h1 | h1
    · rw [uIoc_of_le h1] at ht; exact cell_sub hx hy ht
    · rw [uIoc_of_ge h1] at ht; exact cell_sub hy hx ht

theorem H1.sub (H : H1 U e w) (H' : H1 U e₁ v) : H1 U (fun x => e x - e₁ x) fun x => w x - v x where
  sq := H.sq.sub H'.sq
  slope := H.slope.sub H'.slope
  off x hx := by rw [H.off x hx, H'.off x hx, sub_zero]
  offs x hx := by rw [H.offs x hx, H'.offs x hx, sub_zero]
  ftc x hx y hy := by
    rw [intervalIntegral.integral_sub (ii_of H.slope _ _) (ii_of H'.slope _ _), ← H.ftc x hx y hy,
      ← H'.ftc x hx y hy]; ring

theorem H1.add (H : H1 U e w) (H' : H1 U e₁ v) : H1 U (fun x => e x + e₁ x) fun x => w x + v x where
  sq := H.sq.add H'.sq
  slope := H.slope.add H'.slope
  off x hx := by rw [H.off x hx, H'.off x hx, add_zero]
  offs x hx := by rw [H.offs x hx, H'.offs x hx, add_zero]
  ftc x hx y hy := by
    rw [intervalIntegral.integral_add (ii_of H.slope _ _) (ii_of H'.slope _ _), ← H.ftc x hx y hy,
      ← H'.ftc x hx y hy]; ring

theorem H1.smul (H : H1 U e w) (c : ℝ) : H1 U (fun x => c * e x) fun x => c * w x where
  sq := H.sq.const_mul c
  slope := H.slope.const_mul c
  off x hx := by rw [H.off x hx, mul_zero]
  offs x hx := by rw [H.offs x hx, mul_zero]
  ftc x hx y hy := by rw [intervalIntegral.integral_const_mul, ← H.ftc x hx y hy]; ring

theorem H1.contOn (H : H1 U e w) : ContinuousOn e U := by
  rcases U.eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · rw [h0]; exact continuousOn_empty _
  have h1 : Continuous fun y => e z + ∫ t in z..y, w t :=
    continuous_const.add (intervalIntegral.continuous_primitive (ii_of H.slope) z)
  refine h1.continuousOn.congr fun y hy => ?_
  change e y = e z + ∫ t in z..y, w t
  rw [← H.ftc z hz y hy]; ring

theorem H1.meas (H : H1 U e w) (hU : IsDom U) : Measurable e := by
  classical
  have h1 : e = U.piecewise e fun _ => 0 := by
    ext x; by_cases hx : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx, H.off x hx]
  rw [h1]
  exact H.contOn.measurable_piecewise continuousOn_const hU.meas

/-! ### Deviations from the bin average -/

/-- $e-e_h$ -/
def dev (e : ℝ → ℝ) (h x : ℝ) : ℝ := e x - avg e h 0 x

theorem mem_bin (hh : 0 < h) (x : ℝ) : x ∈ cell h 0 (bin h 0 x) := (bin_eq_iff hh).mp rfl

theorem dev_memLp (hh : 0 < h) (he : MemLp e 2 volume) : MemLp (dev e h) 2 volume :=
  he.sub (memLp_avg hh he)

theorem avg_meas (e : ℝ → ℝ) (h : ℝ) : Measurable (avg e h 0) :=
  measurable_step h 0 fun j => mass e h 0 j / h

theorem dev_meas (he : Measurable e) (h : ℝ) : Measurable (dev e h) := he.sub (avg_meas e h)

theorem memLp_cell (he : MemLp e 2 volume) (h : ℝ) (j : ℤ) : IntegrableOn e (cell h 0 j) := by
  have : IsFiniteMeasure (volume.restrict (cell h 0 j)) :=
    ⟨by simpa using (volume_cell_ne_top j).lt_top⟩
  exact (he.restrict _).integrable one_le_two

/-- A deviation is an average of differences. -/
theorem dev_eq (hh : 0 < h) (he : MemLp e 2 volume) (x : ℝ) :
    dev e h x = (∫ y in cell h 0 (bin h 0 x), (e x - e y)) / h := by
  rw [integral_sub (integrableOn_const (volume_cell_ne_top _)) (memLp_cell he _ _),
    setIntegral_const_cell hh, dev, avg, mass]
  field_simp

/-- If differences in the bin are at most B, so is the deviation. -/
theorem dev_le (hh : 0 < h) (he : MemLp e 2 volume) {B : ℝ}
    (hB : ∀ y ∈ cell h 0 (bin h 0 x), |e x - e y| ≤ B) : |dev e h x| ≤ B := by
  rw [dev_eq hh he, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := 0)
    (bin h 0 x)).lt_top (f := fun y => e x - e y) (C := B) fun y hy => by
      rw [Real.norm_eq_abs]; exact hB y hy
  rwa [volume_cell hh, Real.norm_eq_abs] at this

theorem sq_setInt_le {S : Set ℝ} (hS : volume S ≠ ⊤) (hc : MemLp w 2 (volume.restrict S)) :
    (∫ x in S, w x) ^ 2 ≤ volume.real S * ∫ x in S, w x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.lt_top⟩
  have i1 : Integrable w (volume.restrict S) := hc.integrable one_le_two
  set V := volume.real S
  have hV : 0 ≤ V := measureReal_nonneg
  have key (c : ℝ) : 0 ≤ (∫ x in S, w x ^ 2) - 2 * c * (∫ x in S, w x) + V * c ^ 2 := by
    have h0 : 0 ≤ ∫ x in S, (w x - c) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have i2 : Integrable (fun x => w x ^ 2 - 2 * c * w x) (volume.restrict S) :=
      hc.integrable_sq.sub (i1.const_mul _)
    have e : ∫ x in S, (w x - c) ^ 2 =
        (∫ x in S, w x ^ 2) - 2 * c * (∫ x in S, w x) + V * c ^ 2 := by
      calc _ = ∫ x in S, (w x ^ 2 - 2 * c * w x + c ^ 2) := by congr 1; ext; ring
        _ = _ := by
          rw [integral_add i2 (integrable_const _), integral_sub hc.integrable_sq (i1.const_mul _),
            integral_const_mul, setIntegral_const, smul_eq_mul]
    rwa [e] at h0
  rcases hV.eq_or_lt with h0 | h0
  · have : volume S = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp h0.symm with h | h
      exacts [h, absurd h hS]
    rw [Measure.restrict_eq_zero.mpr this]; simp
  · have := key ((∫ x in S, w x) / V)
    have e : (∫ x in S, w x ^ 2) - 2 * ((∫ x in S, w x) / V) * (∫ x in S, w x) +
        V * ((∫ x in S, w x) / V) ^ 2 = (∫ x in S, w x ^ 2) - (∫ x in S, w x) ^ 2 / V := by
      field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ h0] at this
    linarith

variable (hU : IsDom U) (H : H1 U e w) (hh : 0 < h)
include hU H hh

/-- Differences within a cell. -/
theorem H1.pair (hx : x ∈ cell h 0 j) (hy : y ∈ cell h 0 j) :
    (e x - e y) ^ 2 ≤ h * ∫ t in cell h 0 j, w t ^ 2 := by
  have key : ∀ {x y : ℝ}, x ∈ cell h 0 j → y ∈ cell h 0 j → x ≤ y →
      (e x - e y) ^ 2 ≤ h * ∫ t in cell h 0 j, w t ^ 2 := by
    intro x y hx hy hxy
    rw [← neg_sq, neg_sub, H.incell hU hh hx hy, intervalIntegral.integral_of_le hxy]
    refine (sq_setInt_le measure_Ioc_lt_top.ne (H.slope.restrict _)).trans (mul_le_mul ?_ ?_
      (integral_nonneg fun _ => sq_nonneg _) hh.le)
    · rw [← volume_cell (a := 0) hh j]
      exact measureReal_mono (cell_sub hx hy) (volume_cell_ne_top j)
    · exact setIntegral_mono_set H.slope.integrable_sq.integrableOn
        (.of_forall fun _ => sq_nonneg _) (cell_sub hx hy).eventuallySubset
  rcases le_total x y with h' | h'
  · exact key hx hy h'
  · rw [← neg_sq, neg_sub]; exact key hy hx h'

/-- **Oscillation in one bin.** -/
theorem H1.osc (x : ℝ) : dev e h x ^ 2 ≤ h ^ 2 * avg (fun t => w t ^ 2) h 0 x := by
  have e1 : h ^ 2 * avg (fun t => w t ^ 2) h 0 x = h * ∫ t in cell h 0 (bin h 0 x), w t ^ 2 := by
    rw [avg, mass]; field_simp
  rw [e1]
  have h0 : 0 ≤ h * ∫ t in cell h 0 (bin h 0 x), w t ^ 2 :=
    mul_nonneg hh.le (integral_nonneg fun _ => sq_nonneg _)
  rw [← sq_abs, ← sq_sqrt h0]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (dev_le hh H.sq fun y hy => abs_le_sqrt (H.pair hU hh (mem_bin hh x) hy)) 2

theorem H1.osc_sup (x : ℝ) : dev e h x ^ 2 ≤ h * ∫ t, w t ^ 2 := by
  refine (H.osc hU hh x).trans ?_
  have : avg (fun t => w t ^ 2) h 0 x ≤ (∫ t, w t ^ 2) / h := by
    rw [avg]; gcongr
    exact setIntegral_le_integral H.slope.integrable_sq (.of_forall fun _ => sq_nonneg _)
  calc _ ≤ h ^ 2 * ((∫ t, w t ^ 2) / h) := by gcongr
    _ = _ := by field_simp

/-- Poincaré on the bins. -/
theorem H1.osc_sq : ∫ x, dev e h x ^ 2 ≤ h ^ 2 * ∫ t, w t ^ 2 := by
  have hi := H.slope.integrable_sq
  rw [← integral_avg (a := 0) hh hi, ← integral_const_mul]
  exact integral_mono (dev_memLp hh H.sq).integrable_sq ((integrable_avg hh hi).const_mul _)
    (H.osc hU hh)

end OracleCount.RegularSecond.LineSpline
