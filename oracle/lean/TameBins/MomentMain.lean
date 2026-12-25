module

public import TameBins.MomentEnds
public import TameBins.TameGap
public import TameBins.ExhaustMain
public import TameBins.CountMain
import Mathlib.Tactic

/-!
# The moment condition

`rate_integrable_of_moment`: if `ell f` has a finite moment of order more than 1/2, then
`∫ (f |f'|)^(1/3)` is finite. So the count law holds for every density in the class whose index is
greater than 3/2 (`count_law_of_index`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f t : ℝ → ℝ} {l : Filter ℝ} {q : ℝ}

/-- Each end has a neighbourhood that is an interval without points of a given finite set. -/
theorem IsEnd.exists_seg (hl : IsEnd l t) (Z : Finset ℝ) :
    ∃ a b : EReal, Exhaust.seg a b ∈ l ∧ ∀ z ∈ Z, z ∉ Exhaust.seg a b := by
  have h := hl.side.eventually_notMem Z.finite_toSet
  rcases hl with ⟨rfl | rfl, -⟩ | ⟨z, rfl | rfl, -⟩
  · obtain ⟨m, hm⟩ := eventually_atTop.1 h
    refine ⟨m, ⊤, ?_, fun z hz h1 => hm z (EReal.coe_lt_coe_iff.1 h1.1).le hz⟩
    filter_upwards [eventually_gt_atTop m] with x hx
    exact ⟨EReal.coe_lt_coe_iff.2 hx, EReal.coe_lt_top x⟩
  · obtain ⟨m, hm⟩ := eventually_atBot.1 h
    refine ⟨⊥, m, ?_, fun z hz h1 => hm z (EReal.coe_lt_coe_iff.1 h1.2).le hz⟩
    filter_upwards [eventually_lt_atBot m] with x hx
    exact ⟨EReal.bot_lt_coe x, EReal.coe_lt_coe_iff.2 hx⟩
  · obtain ⟨b, hb, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    refine ⟨z, b, ?_, fun y hy h2 =>
      h1 ⟨EReal.coe_lt_coe_iff.1 h2.1, EReal.coe_lt_coe_iff.1 h2.2⟩ hy⟩
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    exact ⟨EReal.coe_lt_coe_iff.2 hx.1, EReal.coe_lt_coe_iff.2 hx.2⟩
  · obtain ⟨b, hb, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    refine ⟨b, z, ?_, fun y hy h2 =>
      h1 ⟨EReal.coe_lt_coe_iff.1 h2.1, EReal.coe_lt_coe_iff.1 h2.2⟩ hy⟩
    filter_upwards [Ioo_mem_nhdsLT hb] with x hx
    exact ⟨EReal.coe_lt_coe_iff.2 hx.1, EReal.coe_lt_coe_iff.2 hx.2⟩

/-- Near an end the slope is zero, or `f` is positive and C¹ with a slope of constant sign. -/
theorem Shape.near_end (hf : Shape f) (hl : IsEnd l t) : (∀ᶠ x in l, deriv f x = 0) ∨
    ((∀ᶠ x in l, 0 < f x ∧ DifferentiableAt ℝ f x) ∧
      ((∀ᶠ x in l, 0 < deriv f x) ∨ ∀ᶠ x in l, deriv f x < 0)) := by
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨a, b, hT, hfree⟩ := hl.exists_seg Z
  by_cases h : ∀ x ∈ Exhaust.seg a b, deriv f x = 0
  · exact Or.inl (eventually_of_mem hT h)
  push Not at h
  obtain ⟨y, hy, h0⟩ := h
  have key : ∀ x ∈ Exhaust.seg a b, 0 < f x ∧ ContDiffAt ℝ 1 f x ∧ deriv f x ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, r, hr, hpr, h1, h2⟩ := Exhaust.seg_wide hx hy
    have flat : ∀ c, (∀ x ∈ Ioo p r, f x = c) → False := fun c hc =>
      h0 (deriv_eq_zero_of_flat h2.2 fun x hx => hc x ⟨h2.1.trans hx.1, hx.2⟩)
    rcases hZ p r hpr fun z hz hz' => hfree z hz
      ((Exhaust.ordConnected_seg a b).out hp hr ⟨hz'.1.le, hz'.2.le⟩) with h3 | ⟨c, -, h3⟩ | h3
    · exact (flat 0 h3).elim
    · exact (flat c h3).elim
    · exact ⟨h3.pos x h1, (h3.smooth.contDiffAt (isOpen_Ioo.mem_nhds h1)).of_le
        (by norm_num), h3.slope x h1⟩
  have hn : Exhaust.Nice f (Exhaust.seg a b) := ⟨fun x hx => (key x hx).1,
    fun x hx => (key x hx).2.1.contDiffWithinAt, fun x hx => (key x hx).2.2⟩
  refine Or.inr ⟨eventually_of_mem hT fun x hx =>
    ⟨(key x hx).1, (key x hx).2.1.differentiableAt one_ne_zero⟩, ?_⟩
  exact (hn.sign (Exhaust.isOpen_seg a b) (Exhaust.ordConnected_seg a b)).imp
    (eventually_of_mem hT) (eventually_of_mem hT)

theorem posLog_sum_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ ∑ᶠ z ∈ poles f, Real.posLog (x - z)⁻¹ :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.posLog_nonneg

theorem ell_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ ell f x :=
  add_nonneg Real.posLog_nonneg (posLog_sum_nonneg f x)

theorem ell_eq_sum (hf : Shape f) : ell f = fun x =>
    Real.posLog x + ∑ z ∈ (poles_finite hf).toFinset, Real.posLog (x - z)⁻¹ := by
  ext x
  rw [ell, finsum_mem_eq_finite_toFinset_sum _ (poles_finite hf)]

theorem measurable_ell (hf : Shape f) : Measurable (ell f) := by
  rw [ell_eq_sum hf]
  have h := Real.continuous_posLog.measurable
  exact h.add (Finset.measurable_sum _ fun z _ => h.comp (measurable_id.sub_const z).inv)

/-- At the ends of the line `ell f` is at least `|log t|`. -/
theorem log_le_ell_line (f : ℝ → ℝ) (hl : l = atTop ∨ l = atBot) :
    ∀ᶠ x in l, |Real.log (|x|)| ≤ ell f x := by
  filter_upwards [(tendsto_abs_line hl).eventually_ge_atTop 1] with x hx
  rw [abs_of_nonneg (Real.log_nonneg hx), Real.log_abs, ← Real.posLog_eq_log hx]
  exact le_add_of_nonneg_right (posLog_sum_nonneg f x)

/-- At a pole `ell f` is at least `|log t|`. -/
theorem log_le_ell_pole (hf : Shape f) {z : ℝ} (hz : z ∈ poles f) :
    ∀ᶠ x in 𝓝 z, x ≠ z → |Real.log (|x - z|)| ≤ ell f x := by
  have h : ∀ᶠ x in 𝓝 z, |x - z| < 1 := by
    have : ContinuousAt (fun x => |x - z|) z := by fun_prop
    exact this.eventually_lt_const (by simp)
  filter_upwards [h] with x hx hxz
  have h0 : 0 < |x - z| := abs_pos.2 (sub_ne_zero.2 hxz)
  have h1 : |Real.log (|x - z|)| = Real.posLog (x - z)⁻¹ := by
    rw [Real.posLog_eq_log (by rw [abs_inv]; exact (one_le_inv₀ h0).2 hx.le), Real.log_inv,
      ← Real.log_abs (x - z), abs_of_nonpos (Real.log_nonpos h0.le hx.le)]
  rw [h1, ell_eq_sum hf]
  refine le_trans ?_ (le_add_of_nonneg_left Real.posLog_nonneg)
  exact Finset.single_le_sum (f := fun z => Real.posLog (x - z)⁻¹)
    (fun _ _ => Real.posLog_nonneg) ((poles_finite hf).mem_toFinset.2 hz)

/-- The sign of the slope is constant near an end where it is not zero. -/
theorem sign_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : (∀ᶠ x in l, 0 < deriv f x) ∨ ∀ᶠ x in l, deriv f x < 0) :
    (∀ᶠ x in l, 0 ≤ σ * deriv f x) ∨ ∀ᶠ x in l, σ * deriv f x ≤ 0 := by
  rcases hs with hs | hs <;> rcases hσ with rfl | rfl
  · exact Or.inl (hs.mono fun x hx => by linarith)
  · exact Or.inr (hs.mono fun x hx => by linarith)
  · exact Or.inr (hs.mono fun x hx => by linarith)
  · exact Or.inl (hs.mono fun x hx => by linarith)

theorem rate_measurable (hf : Shape f) : Measurable (rate f) :=
  (hf.density.meas.mul (measurable_deriv f).abs).pow_const _

theorem rate_of_flat (hf : Shape f) (hl : Side l) (h : ∀ᶠ x in l, deriv f x = 0) :
    IntegrableAtFilter (rate f) l := by
  refine hl.integrable_of_le (rate_measurable hf) (g := 0) ?_
    ((integrable_zero ℝ ℝ volume).integrableAtFilter l)
  filter_upwards [h] with x hx
  simp [rate, hx]

/-- The rate is integrable on a side of a point where `f` is bounded. -/
theorem rate_at_bounded {z B : ℝ} (hf : Shape f) (hz : l = 𝓝[>] z ∨ l = 𝓝[<] z)
    (hB : ∀ᶠ x in l, f x ≤ B) : IntegrableAtFilter (rate f) l := by
  have hl : IsEnd l fun x => |x - z| := Or.inr ⟨z, hz, rfl⟩
  rcases hf.near_end hl with h | ⟨hD, hs⟩
  · exact rate_of_flat hf hl.side h
  obtain ⟨σ, τ, hdir, -⟩ := hl.dir
  refine rate_of_bounded (B := B) hz hdir hf.density.integrable hf.density.meas ?_
    (sign_mul (hdir.imp And.left And.left) hs)
  filter_upwards [hB, hD] with x a b using ⟨b.1.le, a, b.2⟩

/-- If the rate is integrable at both ends of the line and at both sides of each pole, then it is
integrable. -/
theorem rate_integrable_of_ends (hf : Shape f) (top : IntegrableAtFilter (rate f) atTop)
    (bot : IntegrableAtFilter (rate f) atBot) (h : ∀ z ∈ poles f,
      IntegrableAtFilter (rate f) (𝓝[>] z) ∧ IntegrableAtFilter (rate f) (𝓝[<] z)) :
    Integrable (rate f) := by
  refine integrable_iff_integrableAtFilter_atBot_atTop.2 ⟨⟨bot, top⟩, fun z => ?_⟩
  obtain ⟨h1, h2⟩ : IntegrableAtFilter (rate f) (𝓝[>] z) ∧
      IntegrableAtFilter (rate f) (𝓝[<] z) := by
    by_cases hz : z ∈ poles f
    · exact h z hz
    obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ x in 𝓝 z, f x ≤ B := not_not.1 hz
    exact ⟨rate_at_bounded hf (Or.inl rfl) (hB.filter_mono nhdsWithin_le_nhds),
      rate_at_bounded hf (Or.inr rfl) (hB.filter_mono nhdsWithin_le_nhds)⟩
  have h3 : IntegrableAtFilter (rate f) (𝓝[{z}] z) :=
    ⟨{z}, self_mem_nhdsWithin, integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)⟩
  rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, ← nhdsWithin_singleton]
  exact IntegrableAtFilter.sup_iff.2 ⟨IntegrableAtFilter.sup_iff.2 ⟨h2, h1⟩, h3⟩

/-- The rate is integrable at each end where `ell f` is at least `|log t|`. -/
theorem rate_at_end (hf : Shape f) (hq : 1 / 2 < q)
    (hi : Integrable fun x => ell f x ^ q * f x) (hl : IsEnd l t)
    (h2 : ∀ᶠ x in l, |Real.log (t x)| ≤ ell f x) : IntegrableAtFilter (rate f) l := by
  have hd := hf.density
  have hm := hd.meas
  have hmt := hl.measurable
  rcases hf.near_end hl with h | ⟨hD, hs⟩
  · exact rate_of_flat hf hl.side h
  obtain ⟨σ, τ, hdir, hσ, hτ, ht⟩ := hl.dir
  rcases sign_mul hσ hs with h | h
  · rcases hτ with ⟨hline, rfl⟩ | ⟨⟨z, hz⟩, rfl⟩
    · -- `f` falls towards the ends of the line, since it is integrable
      refine (not_increasing hl hdir ht (hD.mono fun x hx => ⟨hx.2, hx.1⟩) hd.integrable ?_).elim
      have hσ2 : τ * τ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      filter_upwards [h, hD, ht] with x a b c
      have := mul_nonneg c.1.le a
      nlinarith [b.1]
    · -- `f` falls towards a point, so it is bounded there
      have := hl.side.neBot
      obtain ⟨x₀, h1⟩ := (hdir.lower (g := fun x => -f x) (by
        filter_upwards [h, hD] with x a b
        refine ⟨b.2.neg, ?_⟩
        rw [deriv.fun_neg]
        linarith)).exists
      exact rate_at_bounded (B := f x₀) hf hz (h1.mono fun x hx => by linarith)
  · refine hl.rate_of_falls hq hm (hD.mono fun x hx => ⟨hx.1.le, hx.2⟩) ?_ ?_
    · filter_upwards [h, ht] with x a b
      rwa [b.2.deriv]
    · refine hl.side.integrable_of_le (by fun_prop) ?_ (hi.integrableAtFilter l)
      filter_upwards [h2] with x hx
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hd.nonneg x))]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith))
        (hd.nonneg x)

/-- **The moment condition.** If `E ell(X)^q` is finite for some `q > 1/2`, then the integral of
`(f |f'|)^(1/3)` is finite. -/
theorem rate_integrable_of_moment (hf : Shape f) (hq : 1 / 2 < q)
    (hi : Integrable fun x => ell f x ^ q * f x) : Integrable (rate f) := by
  refine rate_integrable_of_ends hf
    (rate_at_end hf hq hi (Or.inl ⟨Or.inl rfl, rfl⟩) (log_le_ell_line f (Or.inl rfl)))
    (rate_at_end hf hq hi (Or.inl ⟨Or.inr rfl, rfl⟩) (log_le_ell_line f (Or.inr rfl)))
    fun z hz => ⟨rate_at_end hf hq hi (Or.inr ⟨z, Or.inl rfl, rfl⟩) ?_,
      rate_at_end hf hq hi (Or.inr ⟨z, Or.inr rfl, rfl⟩) ?_⟩
  · filter_upwards [(log_le_ell_pole hf hz).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with x a b using a (ne_of_gt b)
  · filter_upwards [(log_le_ell_pole hf hz).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with x a b using a (ne_of_lt b)

/-- **The index decides.** If the index of `f` is greater than 3/2, then the integral of
`(f |f'|)^(1/3)` is finite. -/
theorem rate_integrable_of_index (hf : Shape f) (h : 3 / 2 < index f) : Integrable (rate f) := by
  have h1 : (1 : ℝ≥0∞) + (1 / 2 : ℝ≥0) = 3 / 2 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by norm_num)]
    norm_num [ENNReal.toReal_add]
  rw [index, ← h1, ENNReal.add_lt_add_iff_left ENNReal.one_ne_top] at h
  obtain ⟨q, h2⟩ := lt_iSup_iff.1 h
  obtain ⟨h3, h4⟩ := lt_iSup_iff.1 h2
  have hm : Measurable fun x => ell f x ^ (q : ℝ) * f x :=
    ((measurable_ell hf).pow_const _).mul hf.density.meas
  refine rate_integrable_of_moment hf (q := q) (by exact_mod_cast h4)
    ((lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ fun x =>
      mul_nonneg (Real.rpow_nonneg (ell_nonneg f x) _) (hf.density.nonneg x))).1 h3)

/-- **The count law from the index.** For a density in the class with a slope somewhere and an index
greater than 3/2, the number of bins is about `κ n^(2/3) ∫ rate f`, and the contents follow the
Borel law. -/
theorem count_law_of_index : ∃ κ : ℝ, 0 < κ ∧ ∀ f D, Shape f → IsDomain f D →
    (∃ x, deriv f x ≠ 0) → 3 / 2 < index f → 0 < ∫ x, rate f x ∧
      ∀ ε : ℝ, 0 < ε → Likely f D fun n c =>
        |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - κ * ∫ x, rate f x| ≤ ε ∧
        ∑' k, |share c (k + 1) - OracleCount.borelMass (k + 1)| ≤ ε := by
  obtain ⟨κ, hκ, h⟩ := count_law
  exact ⟨κ, hκ, fun f D hf hD hs hi => h f D hf hD hs (rate_integrable_of_index hf hi)⟩

end TameBins
