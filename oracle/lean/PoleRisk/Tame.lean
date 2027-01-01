import PoleRisk.Main
import TameRisk.Shape.Main

/-! # Equal bins for tame densities

`tame_equal`: let f be a definable density with steepest poles of order β, 0 < β < 1/2, and f ~ a|x-p|^(-β) on each side of
that order. Then the least mean loss of equal bins is of order n^(-(1-2β)/(2(1-β))). The order of a pole is the limit of
|x-p||f'|/f, as in the entry. Where it is smaller than β, f is O(|x-p|^(-β)) (`side_bound`). -/

open MeasureTheory Set Filter Asymptotics FirstOrder
open scoped Topology
noncomputable section
namespace OracleCount.PoleRisk
open GeneralPilot hiding bias
open TameRisk Shape FrequencyRule FixedPlaces

variable {f : ℝ → ℝ} {p q β : ℝ}

/-- The limit of |x-p||f'|/f at p is smaller than β. -/
def WeakerAt (f : ℝ → ℝ) (β p : ℝ) (F : Filter ℝ) : Prop :=
  ∃ γ < β, Tendsto (fun x => |x-p| * |deriv f x| / f x) F (𝓝 γ)

/-- **The steepest poles have order β.** On each side of each point of [0,1] where f → ∞, either f ~ a|x-p|^(-β) for some
a > 0, or the order of the pole is smaller than β. The first is true on at least one side of one point. -/
structure Steepest (f : ℝ → ℝ) (β : ℝ) : Prop where
  right : ∀ p ∈ Ico (0:ℝ) 1, Tendsto f (𝓝[>] p) atTop → PowerAt f β p (𝓝[>] p) ∨ WeakerAt f β p (𝓝[>] p)
  left : ∀ p ∈ Ioc (0:ℝ) 1, Tendsto f (𝓝[<] p) atTop → PowerAt f β p (𝓝[<] p) ∨ WeakerAt f β p (𝓝[<] p)
  pole : HasPole f β

/-- A pole of smaller order is bounded by the power, since f(x)(x-p)^β increases near p. -/
theorem weaker_bound (hd : ∀ᶠ x in 𝓝[>] p, DifferentiableAt ℝ f x) (hT : Tendsto f (𝓝[>] p) atTop)
    (h : WeakerAt f β p (𝓝[>] p)) : ∃ C : ℝ, ∀ᶠ x in 𝓝[>] p, f x ≤ C * |x-p|^(-β) := by
  obtain ⟨γ, hγ, h⟩ := h
  obtain ⟨ρ, hρ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hd.and (hT.eventually_gt_atTop 0)).and (h.eventually_lt_const hγ))
  have hρ : p < ρ := hρ
  have hD (x : ℝ) (hx : x ∈ Ioo p ρ) : HasDerivAt (fun x => f x * (x-p)^β)
      (deriv f x * (x-p)^β + f x * (1*β*(x-p)^(β-1))) x :=
    (hs hx).1.1.hasDerivAt.mul (((hasDerivAt_id x).sub_const p).rpow_const (Or.inl (sub_pos.mpr hx.1).ne'))
  have hm : MonotoneOn (fun x => f x * (x-p)^β) (Ioo p ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo p ρ) (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx := interior_subset hx
    have h0 : 0 < x-p := sub_pos.mpr hx.1
    have h1 : 0 < f x := (hs hx).1.2
    have h2 : |x-p| * |deriv f x| / f x < β := (hs hx).2
    rw [div_lt_iff₀ h1, abs_of_pos h0] at h2
    have h3 := neg_abs_le (deriv f x)
    have e : (x-p)^β = (x-p)^(β-1) * (x-p) := by
      rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
    rw [(hD x hx).deriv, e, show deriv f x * ((x-p)^(β-1) * (x-p)) + f x * (1*β*(x-p)^(β-1)) =
      (x-p)^(β-1) * ((x-p) * deriv f x + β * f x) by ring]
    exact mul_nonneg (by positivity) (by nlinarith)
  refine ⟨f ((p+ρ)/2) * ((p+ρ)/2-p)^β, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show p < (p+ρ)/2 by linarith)] with x hx
  have h0 : 0 < x-p := sub_pos.mpr hx.1
  have h1 := hm ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2.le
  rw [abs_of_pos h0, Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h1

/-- **The right side of a point.** -/
theorem side_bound (h0 : ∀ x, 0 ≤ f x) (hβ : 0 < β) (hpq : p < q) (hd : DifferentiableOn ℝ f (Ioo p q))
    (hm : Mono f (Ioo p q))
    (h : Tendsto f (𝓝[>] p) atTop → PowerAt f β p (𝓝[>] p) ∨ WeakerAt f β p (𝓝[>] p)) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝[>] p, f x ≤ C * |x-p|^(-β) := by
  by_cases hT : Tendsto f (𝓝[>] p) atTop
  · rcases h hT with ⟨a, ha, h1⟩ | h1
    · exact ⟨a+a, (pole_bounds ha ha h1).mono fun x hx => hx.2⟩
    · refine weaker_bound ?_ hT h1
      filter_upwards [Ioo_mem_nhdsGT hpq] with x hx using hd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ x in 𝓝[>] p, f x ≤ M := by
    rcases hm with hm | hm
    · refine ⟨f ((p+q)/2), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show p < (p+q)/2 by linarith)] with x hx
      exact hm ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2.le
    · by_contra! hc
      refine hT (tendsto_atTop.mpr fun M => ?_)
      obtain ⟨y, hy, hyI⟩ := ((hc M).and_eventually (Ioo_mem_nhdsGT hpq)).exists
      filter_upwards [Ioo_mem_nhdsGT hyI.1] with x hx
      exact hy.le.trans (hm ⟨hx.1, hx.2.trans hyI.2⟩ hyI hx.2.le)
  refine ⟨M, ?_⟩
  filter_upwards [hM, Ioo_mem_nhdsGT (show p < p+1 by linarith)] with x hx hxI
  have h1 : 0 < x-p := sub_pos.mpr hxI.1
  have h2 : 1 ≤ (x-p)^(-β) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1 (by linarith [hxI.2]) (by linarith)
  rw [abs_of_pos h1]
  exact hx.trans (le_mul_of_one_le_right ((h0 x).trans hx) h2)

/-- **The left side of a point**, by reflection. -/
theorem side_bound_left (h0 : ∀ x, 0 ≤ f x) (hβ : 0 < β) (hpq : q < p) (hd : DifferentiableOn ℝ f (Ioo q p))
    (hm : Mono f (Ioo q p))
    (h : Tendsto f (𝓝[<] p) atTop → PowerAt f β p (𝓝[<] p) ∨ WeakerAt f β p (𝓝[<] p)) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝[<] p, f x ≤ C * |x-p|^(-β) := by
  have t1 : Tendsto (fun x : ℝ => -x) (𝓝[>] (-p)) (𝓝[<] p) := tendsto_neg_nhdsGT_neg
  have t2 : Tendsto (fun x : ℝ => -x) (𝓝[<] p) (𝓝[>] (-p)) := tendsto_neg_nhdsLT
  have hs : MapsTo (fun x : ℝ => -x) (Ioo (-p) (-q)) (Ioo q p) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have ea (x : ℝ) : |-x-p| = |x - -p| := by rw [← abs_neg]; congr 1; ring
  obtain ⟨C, hC⟩ := side_bound (f := fun x => f (-x)) (p := -p) (q := -q) (β := β) (fun x => h0 _) hβ
    (by linarith) (hd.comp differentiable_neg.differentiableOn hs)
    (hm.symm.imp (fun hm a ha b hb hab => hm (hs hb) (hs ha) (neg_le_neg hab))
      fun hm a ha b hb hab => hm (hs hb) (hs ha) (neg_le_neg hab)) fun hT => by
    have hT' : Tendsto f (𝓝[<] p) atTop := by simpa [Function.comp_def] using hT.comp t2
    rcases h hT' with ⟨a, ha, h1⟩ | ⟨γ, hγ, h1⟩
    · refine Or.inl ⟨a, ha, ?_⟩
      have := h1.comp_tendsto t1
      simpa only [Function.comp_def, ea] using this
    · refine Or.inr ⟨γ, hγ, ?_⟩
      have := h1.comp t1
      simpa only [Function.comp_def, ea, deriv_comp_neg, abs_neg] using this
  refine ⟨C, ?_⟩
  filter_upwards [t2.eventually hC] with x hx
  have e : |-x - -p| = |x-p| := by rw [← abs_neg]; congr 1; ring
  simpa only [neg_neg, e] using hx

/-- No side is steeper than |x-p|^(-β). -/
theorem Steepest.noSteeper (h : Steepest f β) (h0 : ∀ x, 0 ≤ f x) (hβ : 0 < β) {Z : Finset ℝ}
    (hZ : ∀ a b, Disjoint (Ioo a b) (Z : Set ℝ) → DifferentiableOn ℝ f (Ioo a b) ∧ Mono f (Ioo a b)) :
    NoSteeper f β := by
  intro p hp
  obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((Z.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp : p ∈ ((Z.erase p : Finset ℝ) : Set ℝ)ᶜ))
  have hdis : ∀ x ∈ Ioo l u, x ≠ p → x ∉ (Z : Set ℝ) := fun x hx hxp hxZ =>
    hs hx (by simpa [hxp] using hxZ)
  have hR : ∃ C : ℝ, ∀ᶠ x in 𝓝 p, x ∈ Ioo p 1 → f x ≤ C * |x-p|^(-β) := by
    rcases hp.2.eq_or_lt with h1 | h1
    · exact ⟨0, Eventually.of_forall fun x hx => by linarith [hx.1, hx.2]⟩
    obtain ⟨h2, h3⟩ := hZ p u (disjoint_left.mpr fun x hx => hdis x ⟨hl.trans hx.1, hx.2⟩ hx.1.ne')
    obtain ⟨C, hC⟩ := side_bound h0 hβ hu h2 h3 (h.right p ⟨hp.1, h1⟩)
    exact ⟨C, (eventually_nhdsWithin_iff.mp hC).mono fun x hx hx' => hx hx'.1⟩
  have hL : ∃ C : ℝ, ∀ᶠ x in 𝓝 p, x ∈ Ioo 0 p → f x ≤ C * |x-p|^(-β) := by
    rcases hp.1.eq_or_lt with h1 | h1
    · exact ⟨0, Eventually.of_forall fun x hx => by linarith [hx.1, hx.2]⟩
    obtain ⟨h2, h3⟩ := hZ l p (disjoint_left.mpr fun x hx => hdis x ⟨hx.1, hx.2.trans hu⟩ hx.2.ne)
    obtain ⟨C, hC⟩ := side_bound_left h0 hβ hl h2 h3 (h.left p ⟨h1, hp.2⟩)
    exact ⟨C, (eventually_nhdsWithin_iff.mp hC).mono fun x hx hx' => hx hx'.2⟩
  obtain ⟨C, hC⟩ := hR
  obtain ⟨D, hD⟩ := hL
  refine IsBigO.of_bound (max C D) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hC, mem_nhdsWithin_of_mem_nhds hD]
    with x hx h1 h2
  have h3 : 0 ≤ |x-p|^(-β) := by positivity
  rw [Real.norm_of_nonneg (h0 x), Real.norm_of_nonneg h3]
  rcases lt_or_gt_of_ne hx.2 with h4 | h4
  · exact (h2 ⟨hx.1.1, h4⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h3)
  · exact (h1 ⟨h4, hx.1.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3)

/-- With β < 1/2 such a function is square integrable. -/
theorem PowerBound.square {E : Finset ℝ} {D : ℝ} (h : PowerBound f E β D) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hβ1 : β < 1/2) : MemLp f 2 unitVol := by
  have hp (p : ℝ) : MemLp (fun x => |x-p|^(-β)) 2 unitVol := by
    refine (memLp_two_iff_integrable_sq
      ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.pow_const _).aestronglyMeasurable).mpr ?_
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (shift_pow_int (s := 2*β) (by linarith) p 0 1)
    refine h1.congr (ae_of_all _ fun x => ?_)
    change |x-p|^(-(2*β)) = (|x-p|^(-β))^2
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]; congr 1; push_cast; ring
  refine ((memLp_finsetSum E fun p _ => hp p).const_mul D).mono' hf.aestronglyMeasurable ?_
  have hE : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (insert 1 E : Finset ℝ) :=
    (Finset.finite_toSet _).countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hE] with x hx hxE
  simp only [Finset.mem_insert, not_or] at hxE
  rw [Real.norm_of_nonneg (h0 x)]
  exact h x ⟨hx.1, hx.2.lt_of_ne hxE.1⟩ hxE.2

/-- **Equal bins for tame densities.** Let f be a density on [0,1], definable in an o-minimal structure on the reals,
whose steepest poles have order β with 0 < β < 1/2. Then the least mean loss of k equal bins, over all k ≥ 1, is of order
n^(-(1-2β)/(2(1-β))). -/
theorem tame_equal.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (hL : TameBins.OMinimal L)
    (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hβ : 0 < β)
    (hβ1 : β < 1/2) (hp : Steepest f β) : OfOrder (equalRisk f) (equalRate β) := by
  obtain ⟨Z, hZ⟩ := mono_pieces hL hf.dfun
  have hO := hp.noSteeper h0 hβ hZ
  obtain ⟨T, D, -, hT⟩ := hO.bound
  have hm := measurable_dfun hL hf.dfun
  exact equal_rate ⟨hm, h0, (hT T subset_rfl).square hm h0 hβ1, h1⟩
    ⟨Z, fun a b _ _ _ h => (hZ a b h).2⟩ hβ hβ1 hO hp.pole

end OracleCount.PoleRisk
