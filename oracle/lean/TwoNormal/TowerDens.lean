module

public import TwoNormal.JoinFirst
public import CantorBins.SmoothStage
import Mathlib.Tactic

/-!
# Smooth densities on [0,1]

`dens U` is the density `1 + U` on [0,1]. Here `U` is smooth and small, and its mean is 0 (`Mild`).
Such a density is in the class if it has finitely many pieces (`Mild.shape`). Its flat intervals are
the intervals in (0,1) where `U` is constant.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open CantorBins.Bumps (dens dens_eq dens_zero dens_integral)

variable {U V : ℝ → ℝ} {S : Set ℝ} {x y a b c : ℝ}

/-- A smooth function with mean 0 and size at most 1/2. -/
structure Mild (U : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  mean : ∫ t in (0 : ℝ)..1, U t = 0
  size : ∀ x, |U x| ≤ 1 / 2

theorem Mild.pos (h : Mild U) (x : ℝ) : 0 < 1 + U x := by linarith [(abs_le.1 (h.size x)).1]

theorem Mild.density (h : Mild U) : Density (dens U) := by
  have hc : Continuous fun x => 1 + U x := continuous_const.add h.smooth.continuous
  refine ⟨hc.measurable.indicator measurableSet_Icc, fun x =>
    indicator_nonneg (fun x _ => (h.pos x).le) x, (integrable_indicator_iff measurableSet_Icc).2
      (hc.continuousOn.integrableOn_compact isCompact_Icc), ?_⟩
  have k := dens_integral h.smooth.continuous zero_le_one le_rfl
  rw [h.mean, add_zero, Bumps.prim, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at k
  rw [← k, setIntegral_eq_integral_of_forall_compl_eq_zero fun x => dens_zero]

theorem isDomain_dens (U : ℝ → ℝ) : IsDomain (dens U) (Icc 0 1) :=
  ⟨isClosed_Icc, ordConnected_Icc, fun _ => dens_zero⟩

/-- **Finitely many pieces are enough for the class.** -/
theorem Mild.shape (h : Mild U) {Z : Finset ℝ} (h0 : 0 ∈ Z) (h1 : 1 ∈ Z)
    (hZ : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ z ∈ Z, z ∉ Ioo a b) →
      (∃ c, ∀ x ∈ Ioo a b, U x = c) ∨ Curved (dens U) a b) : Shape (dens U) := by
  have hs : ContDiff ℝ ∞ fun x => 1 + U x := contDiff_const.add h.smooth
  refine ⟨h.density, ⟨Z, fun a b hab hz => ?_⟩, ?_⟩
  · by_cases hI : 0 ≤ a ∧ b ≤ 1
    · rcases hZ a b hI.1 hab hI.2 hz with ⟨c, hc⟩ | hc
      · refine .inr (.inl ⟨1 + c, ?_, fun x hx => ?_⟩)
        · rw [← hc ((a + b) / 2) ⟨by linarith, by linarith⟩]; exact h.pos _
        · rw [dens_eq ⟨hI.1.trans hx.1.le, hx.2.le.trans hI.2⟩, hc x hx]
      · exact .inr (.inr hc)
    · refine .inl fun x hx => dens_zero fun hx' => ?_
      by_cases ha : 0 ≤ a
      · exact hz 1 h1 ⟨hx.1.trans_le hx'.2, not_le.1 fun hb => hI ⟨ha, hb⟩⟩
      · exact hz 0 h0 ⟨not_le.1 ha, hx'.1.trans_lt hx.2⟩
  · have far {l : Filter ℝ} {S : Set ℝ} (hS : S ∈ l) (ho : IsOpen S)
        (h1 : ∀ x ∈ S, x ∉ Icc (0 : ℝ) 1) :
        ∃ L : EReal, Tendsto (fun x => (order (dens U) (fun x => |x|) x : EReal)) l (𝓝 L) := by
      have hd : ∀ x ∈ S, deriv (dens U) x = 0 := fun x hx => by
        have : dens U =ᶠ[𝓝 x] fun _ => 0 := Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy =>
          dens_zero (h1 y hy)
        rw [this.deriv_eq, deriv_const]
      exact ⟨0, tendsto_const_nhds.congr' (Filter.eventually_of_mem hS fun x hx => by
        simp [order, hd x hx])⟩
    have out {l : Filter ℝ} (hl : ∀ᶠ x in l, x ∉ Icc (0 : ℝ) 1) : ∀ᶠ x in l, dens U x = 0 :=
      hl.mono fun x hx => dens_zero hx
    rintro l t (⟨rfl | rfl, rfl⟩ | ⟨z, rfl | rfl, rfl⟩)
    · exact far (Ioi_mem_atTop 1) isOpen_Ioi fun x hx hx' => hx'.2.not_gt hx
    · exact far (Iio_mem_atBot 0) isOpen_Iio fun x hx hx' => hx'.1.not_gt hx
    all_goals have hz : ContDiffAt ℝ 1 (fun x => 1 + U x) z := (hs.of_le (by simp)).contDiffAt
    · refine GoodEnd.order_lim (f := dens U) ?_
      by_cases k : 0 ≤ z ∧ z < 1
      · refine .of_eq (.inl rfl) ?_ hz (h.pos z)
        filter_upwards [Ioo_mem_nhdsGT k.2] with x hx
        exact dens_eq ⟨k.1.trans hx.1.le, hx.2.le⟩
      · refine .of_const (c := 0) (.inl rfl) (out ?_)
        rcases lt_or_ge z 0 with k1 | k1
        · filter_upwards [Ioo_mem_nhdsGT k1] with x hx hx' using hx.2.not_ge hx'.1
        · filter_upwards [self_mem_nhdsWithin] with x hx hx'
          exact ((not_lt.1 fun k2 => k ⟨k1, k2⟩).trans_lt hx).not_ge hx'.2
    · refine GoodEnd.order_lim (f := dens U) ?_
      by_cases k : 0 < z ∧ z ≤ 1
      · refine .of_eq (.inr rfl) ?_ hz (h.pos z)
        filter_upwards [Ioo_mem_nhdsLT k.1] with x hx
        exact dens_eq ⟨hx.1.le, hx.2.le.trans k.2⟩
      · refine .of_const (c := 0) (.inr rfl) (out ?_)
        rcases le_or_gt z 0 with k1 | k1
        · filter_upwards [self_mem_nhdsWithin] with x hx hx'
          exact (lt_of_lt_of_le hx k1).not_ge hx'.1
        · filter_upwards [Ioo_mem_nhdsLT (not_le.1 fun k2 => k ⟨k1, k2⟩)] with x hx hx'
            using hx.1.not_ge hx'.2

theorem Mild.level (h : Mild U) (hs : Shape (dens U)) : Level (dens U) := by
  have key (x) (hx : x ∈ Icc (0 : ℝ) 1) := abs_le.1 (h.size x)
  refine ⟨hs, isDomain_dens U, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (continuous_const.add h.smooth.continuous).continuousOn.congr fun x hx => dens_eq hx
  · rw [dens_eq hx]; linarith [(key x hx).1]
  · rw [dens_eq hx]; linarith [(key x hx).2]

/-! ## Flat intervals -/

/-- On a flat interval `U` is constant, and the interval lies in (0,1). -/
theorem Mild.flat_const (h : Mild U) (hS : IsFlat (dens U) S) :
    S ⊆ Ioo 0 1 ∧ ∃ c, ∀ x ∈ S, U x = c := by
  obtain ⟨c, hc, hs⟩ := hS.sides
  have mem {y : ℝ} (hy : dens U y = c) : y ∈ Icc (0 : ℝ) 1 := by
    by_contra h1; rw [dens_zero h1] at hy; exact hc.ne hy
  refine ⟨fun x hx => ?_, c - 1, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hs x hx
    obtain ⟨y, y1, y2⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨z, z1, z2⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨(mem y1).1.trans_lt y2, lt_of_lt_of_le z2 (mem z1).2⟩
  · have h1 : ∀ᶠ y in 𝓝[<] x, U y = c - 1 := (hs x hx).1.mono fun y hy => by
      rw [dens_eq (mem hy)] at hy; linarith
    exact tendsto_nhds_unique (h.smooth.continuous.continuousWithinAt (s := Iio x)).tendsto
      (tendsto_const_nhds.congr' (h1.mono fun y hy => hy.symm))

theorem Mild.flat_of_const (h : Mild U) (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1)
    (hc : ∀ x ∈ Ioo a b, U x = c) : IsFlat (dens U) (Ioo a b) := by
  refine ⟨isOpen_Ioo, nonempty_Ioo.2 hab, ordConnected_Ioo, 1 + c, ?_, ?_⟩
  · rw [← hc ((a + b) / 2) ⟨by linarith, by linarith⟩]; exact h.pos _
  · rw [show {x ∈ Ioo a b | dens U x ≠ 1 + c} = ∅ from eq_empty_of_forall_notMem fun x hx =>
      hx.2 (by rw [dens_eq ⟨h0.trans hx.1.1.le, hx.1.2.le.trans h1⟩, hc x hx.1])]
    exact finite_empty

/-- The interval meets no flat interval. -/
def Free (U : ℝ → ℝ) (a b : ℝ) : Prop := ∀ S, IsFlat (dens U) S → Disjoint S (Ioo a b)

/-- If the difference of two functions is constant on a free interval of the one, the interval is
free for the other one. -/
theorem Mild.free (h : Mild U) (hV : Mild V) (hf : Free U a b) (hc : ∀ x ∈ Ioo a b, V x = U x + c) :
    Free V a b := by
  intro S hS
  by_contra hd
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hd
  obtain ⟨h1, d, h2⟩ := hV.flat_const hS
  obtain ⟨p, q, hpq, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((hS.isOpen.inter isOpen_Ioo).mem_nhds ⟨hx, hx'⟩)
  have h3 : p < q := hpq.1.trans hpq.2
  have h4 := (closure_mono fun y hy => h1 (hs hy).1 : closure (Ioo p q) ⊆ closure (Ioo 0 1))
  rw [closure_Ioo h3.ne, closure_Ioo zero_ne_one] at h4
  refine disjoint_left.1 (hf _ (h.flat_of_const (h4 (left_mem_Icc.2 h3.le)).1 h3
    (h4 (right_mem_Icc.2 h3.le)).2 (c := d - c) fun y hy => ?_)) hpq hx'
  linarith [hc y (hs hy).2, h2 y (hs hy).1]

/-! ## Probabilities and slopes -/

theorem Mild.law_le (h : Mild U) (hS : MeasurableSet S) (h1 : S ⊆ Icc 0 1) :
    (law (dens U)).real S ≤ 2 * volume.real S := by
  have hfin : volume S < ⊤ := (measure_mono h1).trans_lt (by simp)
  rw [show (law (dens U)).real S = ∫ x in S, dens U x from h.density.real_eq hS]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hfin fun x hx => ?_
  rw [Real.norm_eq_abs, dens_eq (h1 hx), abs_of_pos (h.pos x)]
  linarith [(abs_le.1 (h.size x)).2]

/-- The places in (0,1) where the slope is not 0. -/
def active (U : ℝ → ℝ) : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | deriv U x ≠ 0}

theorem measurable_active (U : ℝ → ℝ) : MeasurableSet (active U) :=
  measurableSet_Ioo.inter ((measurable_deriv U) (measurableSet_singleton 0)).compl

theorem deriv_dens (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (dens U) x = deriv U x := by
  have : dens U =ᶠ[𝓝 x] fun x => 1 + U x := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using dens_eq (Ioo_subset_Icc_self hy)
  rw [this.deriv_eq, deriv_const_add]

theorem slopeMass_eq (U : ℝ → ℝ) : slopeMass (dens U) = (law (dens U)).real (active U) := by
  refine congrArg ENNReal.toReal (measure_congr ?_)
  have hac : law (dens U) ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (Measure.ae_ne volume (0 : ℝ)),
    hac.ae_le (Measure.ae_ne volume (1 : ℝ))] with x h0 h1
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp [active, hx.1, hx.2, deriv_dens hx]
  · have h2 : x ∉ Icc (0 : ℝ) 1 := fun h => hx
      ⟨lt_of_le_of_ne h.1 (Ne.symm h0), lt_of_le_of_ne h.2 h1⟩
    have h3 : dens U =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h2] with y hy using dens_zero hy
    have h4 : ¬ (0 < x ∧ x < 1) := hx
    simp [active, h4, h3.deriv_eq]

theorem Mild.slopeMass_le (h : Mild U) : slopeMass (dens U) ≤ 2 * volume.real (active U) :=
  (slopeMass_eq U).trans_le (h.law_le (measurable_active U) fun _ hx => Ioo_subset_Icc_self hx.1)

/-- Close functions with the same slope at most places have close slope masses. -/
theorem Mild.slopeMass_close (h : Mild U) (hV : Mild V) {e : ℝ} (hc : ∀ x, |U x - V x| ≤ e) :
    slopeMass (dens U) ≤ slopeMass (dens V) + e +
      2 * volume.real {x ∈ Ioo (0 : ℝ) 1 | deriv U x ≠ deriv V x} := by
  have := h.density.prob
  have := hV.density.prob
  have m1 := measurable_active U
  have m2 := measurable_active V
  have hD : MeasurableSet {x ∈ Ioo (0 : ℝ) 1 | deriv U x ≠ deriv V x} :=
    measurableSet_Ioo.inter (measurableSet_eq_fun (measurable_deriv U) (measurable_deriv V)).compl
  have h1 : (law (dens U)).real (active U) ≤ (law (dens U)).real (active V) +
      (law (dens U)).real {x ∈ Ioo (0 : ℝ) 1 | deriv U x ≠ deriv V x} := by
    refine le_trans (measureReal_mono fun x hx => ?_) (measureReal_union_le _ _)
    by_cases h2 : deriv V x = 0
    exacts [.inr ⟨hx.1, fun h3 => hx.2 (h3.trans h2)⟩, .inl ⟨hx.1, h2⟩]
  have h2 := mean_close h.density hV.density (isDomain_dens U) (isDomain_dens V)
    (δ := e) (fun x hx => by rw [dens_eq hx, dens_eq hx, add_sub_add_left_eq_sub]; exact hc x)
    (u := (active V).indicator 1) (measurable_one.indicator m2)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => indicator_le_self' (f := 1) (fun _ _ => zero_le_one) x)
  rw [integral_indicator_one m2, integral_indicator_one m2] at h2
  have h3 := h.law_le hD fun x hx => Ioo_subset_Icc_self hx.1
  rw [slopeMass_eq, slopeMass_eq]
  linarith [(abs_le.1 h2).2]

end TwoNormal
