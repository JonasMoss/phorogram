import Greedy.WindowSite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable majorants

The best cut of a bin need not be unique, and a choice of best cuts may depend on the sample in a way
that is not measurable. So each bounded function of the sample is replaced by a least measurable
majorant. It satisfies every almost sure measurable bound that the function satisfies.
-/

open MeasureTheory GreedyRounding GreedyRisk Set Filter
noncomputable section
namespace GreedyPool

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A least measurable majorant of a bounded function. -/
theorem exists_majorant {g : Ω → ℝ} {B : ℝ} (h0 : ∀ x, 0 ≤ g x) (hB : ∀ᵐ x ∂μ, g x ≤ B) :
    ∃ G : Ω → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧ (∀ x, G x ≤ |B|) ∧ (∀ᵐ x ∂μ, g x ≤ G x) ∧
      ∀ (h : Ω → ℝ) (s : Set Ω), AEMeasurable h μ → MeasurableSet s →
        (∀ᵐ x ∂μ, x ∈ s → g x ≤ h x) → ∀ᵐ x ∂μ, x ∈ s → G x ≤ h x := by
  classical
  let A (q : ℚ) : Set Ω := toMeasurable μ {x | (q:ℝ) < g x}
  have hA (q : ℚ) : MeasurableSet (A q) := measurableSet_toMeasurable _ _
  let v (q : ℚ) (x : Ω) : ℝ := if x ∈ A q then |B| else min |(q:ℝ)| |B|
  have hv0 (q x) : 0 ≤ v q x := by unfold v; split <;> positivity
  have hbdd (x) : BddBelow (range fun q => v q x) := ⟨0, by rintro _ ⟨q, rfl⟩; exact hv0 q x⟩
  have hle (q x) : (⨅ q, v q x) ≤ v q x := ciInf_le (hbdd x) q
  have hvB (q x) : v q x ≤ |B| := by
    unfold v; split
    · exact le_rfl
    · exact min_le_right _ _
  refine ⟨fun x => ⨅ q, v q x, Measurable.iInf fun q => Measurable.ite (hA q) measurable_const
    measurable_const, fun x => le_ciInf fun q => hv0 q x, fun x => (hle 0 x).trans (hvB 0 x), ?_, ?_⟩
  · filter_upwards [hB] with x hx
    refine le_ciInf fun q => ?_
    have hx' := hx.trans (le_abs_self B)
    unfold v; split
    · exact hx'
    · next h => exact le_min ((not_lt.mp fun h' => h (subset_toMeasurable μ _ h')).trans (le_abs_self _)) hx'
  · intro h s hh hs hgh
    have key (q : ℚ) : ∀ᵐ x ∂μ, x ∈ s → hh.mk h x < q → x ∉ A q := by
      have hm : MeasurableSet (s ∩ {x | hh.mk h x < q}) :=
        hs.inter (measurableSet_lt hh.measurable_mk measurable_const)
      have hz : μ (A q ∩ (s ∩ {x | hh.mk h x < q})) = 0 := by
        rw [Measure.measure_toMeasurable_inter hm (measure_ne_top μ _)]
        refine measure_mono_null (t := {x | ¬ (x ∈ s → g x ≤ h x)} ∪ {x | h x ≠ hh.mk h x}) ?_
          (measure_union_null hgh hh.ae_eq_mk)
        rintro x ⟨h1, h2, h3⟩
        by_cases h4 : h x = hh.mk h x
        · refine .inl fun h5 => ?_
          have h1' : (q:ℝ) < g x := h1
          have h3' : hh.mk h x < q := h3
          linarith [h5 h2]
        · exact .inr h4
      refine measure_mono_null ?_ hz
      intro x hx
      simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, not_not] at hx
      exact ⟨hx.2.2, hx.1, hx.2.1⟩
    have hnn : ∀ᵐ x ∂μ, x ∈ s → 0 ≤ h x := hgh.mono fun x hx hs => (h0 x).trans (hx hs)
    filter_upwards [ae_all_iff.mpr key, hh.ae_eq_mk, hnn] with x hx he hn hxs
    by_contra! hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have h1 := hx q hxs (he ▸ hq1)
    have h2 := hle q x
    simp only [v, ite_eq_right h1] at h2
    have h3 := h2.trans (min_le_left _ _)
    rw [abs_of_nonneg ((hn hxs).trans hq1.le)] at h3
    exact absurd h3 hq2.not_ge

theorem charge_mono (p : Params) {s t : Site} (h1 : s.e ≤ t.e) (h2 : |s.err| ≤ |t.err|)
    (h3 : |s.osc| ≤ |t.osc|) : charge p s ≤ charge p t := by
  have hs : 0 ≤ s.e := abs_nonneg _
  refine add_le_add (mul_le_mul_of_nonneg_left (sq_le_sq.mpr h2) (coeff_nonneg p)) ?_
  by_cases h : 2*p.r < s.e
  · have hη := p.hη
    have hr := p.hr
    have hc := p.hc
    rw [bad, bad, ite_eq_left h, ite_eq_left (h.trans_le h1)]
    have h4 : radius p s ≤ radius p t := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : 0 ≤ radius p s := mul_nonneg (by positivity) hs
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h4 3) hc)
      (div_le_div_of_nonneg_right (sq_le_sq.mpr h3) hr.le)
  · rw [bad, ite_eq_right h]
    exact bad_nonneg p t

/-- A site with measurable displacement and errors that dominates a given one and has the same
bounds and the same tail. -/
theorem exists_site {p : Params} {s : Ω → Site} {K W B : ℝ} (hl : LocalBound μ p s K)
    (hL : LargeBound μ s W) (hB : ∀ᵐ x ∂μ, (s x).e ≤ B ∧ |(s x).err| ≤ B ∧ |(s x).osc| ≤ B) :
    ∃ t : Ω → Site, SiteWindows μ p t K W ∧ (∀ᵐ x ∂μ, charge p (s x) ≤ charge p (t x)) ∧
      ∀ u : ℝ, 0 ≤ u → μ.real {x | u < (t x).e} ≤ μ.real {x | u < (s x).e} := by
  obtain ⟨E, mE, nE, -, dE, lE⟩ := exists_majorant (μ := μ) (g := fun x => (s x).e)
    (fun x => abs_nonneg _) (hB.mono fun _ h => h.1)
  obtain ⟨R, mR, nR, -, dR, lR⟩ := exists_majorant (μ := μ) (g := fun x => |(s x).err|)
    (fun x => abs_nonneg _) (hB.mono fun _ h => h.2.1)
  obtain ⟨O, mO, nO, -, dO, lO⟩ := exists_majorant (μ := μ) (g := fun x => |(s x).osc|)
    (fun x => abs_nonneg _) (hB.mono fun _ h => h.2.2)
  let t (x : Ω) : Site := ⟨0, E x, 0, R x, O x⟩
  have te (x) : (t x).e = E x := by simp [t, Site.e, abs_of_nonneg (nE x)]
  have tr (x) : (t x).err = R x := by simp [t, Site.err]
  have root {Z : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (he : Even k) (hZ : Integrable (fun x => Z x ^ k) μ) :
      AEMeasurable (fun x => |Z x|) μ := by
    have h := hZ.aemeasurable.pow_const ((k:ℝ)⁻¹)
    refine h.congr (ae_of_all _ fun x => ?_)
    change (Z x ^ k) ^ ((k:ℝ)⁻¹) = |Z x|
    rw [← he.pow_abs, Real.pow_rpow_inv_natCast (abs_nonneg _) hk]
  refine ⟨t, ⟨by simpa only [te] using mE, by simpa only [tr] using mR, mO, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨Y, hi, hb, hm⟩ := hl
    refine ⟨fun x => |Y x|, by simpa only [sq_abs] using hi, ?_, by simpa only [sq_abs] using hm⟩
    have h1 := lR (fun x => |Y x|) {x | E x ≤ 2*p.r} (root (by decide) (by decide) hi)
      (measurableSet_le mE measurable_const)
      (by filter_upwards [hb, dE] with x h1 h2 h3 using (h1 (h2.trans h3)).trans (le_abs_self _))
    filter_upwards [h1] with x hx h
    rw [tr, abs_of_nonneg (nR x)]
    exact hx (te x ▸ h)
  · intro u hu
    obtain ⟨Z, hi, hb, hm⟩ := hL u hu
    have he : Even 16 := by decide
    refine ⟨fun x => |Z x|, by simpa only [he.pow_abs] using hi, ?_,
      by simpa only [he.pow_abs] using hm⟩
    have hz := root (by decide) he hi
    have hs : MeasurableSet {x | E x ≤ u} := measurableSet_le mE measurable_const
    have h1 := lR (fun x => |Z x|) _ hz hs
      (by filter_upwards [hb, dE] with x h1 h2 h3 using (h1 (h2.trans h3)).1.trans (le_abs_self _))
    have h2 := lO (fun x => |Z x|) _ hz hs
      (by filter_upwards [hb, dE] with x h1 h2 h3 using (h1 (h2.trans h3)).2.trans (le_abs_self _))
    filter_upwards [h1, h2] with x hx hx' h
    rw [te] at h
    rw [tr, abs_of_nonneg (nR x)]
    exact ⟨hx h, (abs_of_nonneg (nO x)).trans_le (hx' h)⟩
  · filter_upwards [dE, dR, dO] with x h1 h2 h3
    exact charge_mono p (h1.trans_eq (te x).symm) (by rwa [tr, abs_of_nonneg (nR x)])
      (h3.trans (le_abs_self _))
  · intro u _
    have h1 := lE (fun _ => u) (toMeasurable μ {x | u < (s x).e})ᶜ aemeasurable_const
      (measurableSet_toMeasurable _ _).compl
      (ae_of_all _ fun x hx => not_lt.mp fun h => hx (subset_toMeasurable μ _ h))
    have h2 : {x | u < (t x).e} ≤ᵐ[μ] toMeasurable μ {x | u < (s x).e} := by
      filter_upwards [h1] with x hx h
      by_contra h3
      exact absurd (hx h3) (not_le.mpr ((te x).symm ▸ h))
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h2)
    rwa [measure_toMeasurable] at h3

end GreedyPool
