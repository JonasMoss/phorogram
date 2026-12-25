module

public import OneCount.Main
public import TameBins.GapPlain

/-!
# One number of bins for named densities

`SameNumber f D`: the probability that the least and the greatest number of occupied bins are equal
tends to one. By `oneNumber` it holds for each plain density. The bins and the samples depend on `f`
only almost everywhere, so it is enough that `f` is almost everywhere equal to a plain density
(`sameNumber_of_ae`). For a density in the class it is enough to look at `f` inside of `D`: there
`f` is positive and equal to a function that is continuous on `D` (`sameNumber`). The values of `f`
at the ends of `D` do not matter. This is needed for the beta densities of mathlib, which are zero
at 0 and 1.

Named densities: normal, Cauchy, exponential, gamma with shape at least 1, and beta with both
parameters at least 1, but not both equal to 1.
-/

open MeasureTheory ProbabilityTheory Set Filter TameBins
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (loss binLoss)

variable {n : ℕ} {f g : ℝ → ℝ} {D : Set ℝ}

/-- With a probability that tends to one, all best histograms have the same number of bins. -/
def SameNumber (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  Tendsto (fun n : ℕ => (samples f n).real {X | least f D X = greatest f D X}) atTop (𝓝 1)

/-! ## Plain densities -/

theorem Plain.sameNumber (h : Plain f D) : SameNumber f D := by
  have := h.shape.density.prob
  have (n : ℕ) : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  have h1 := (oneNumber f D h).const_sub 1
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    fun n => measureReal_le_one
  have h2 := measureReal_union_le (μ := samples f n) {X | least f D X ≠ greatest f D X}
    {X | least f D X = greatest f D X}
  have h3 : {X : Fin n → ℝ | least f D X ≠ greatest f D X} ∪
      {X | least f D X = greatest f D X} = univ := by
    ext X; simp [ne_or_eq]
  rw [h3, probReal_univ] at h2
  dsimp only
  linarith

/-! ## Equal almost everywhere -/

theorem loss_ae (h : f =ᵐ[volume] g) (n : ℕ) : ∀ s, loss f n s = loss g n s
  | [] => rfl
  | [_] => rfl
  | p :: q :: s => by
    have : ∫ x in p.1..q.1, f x = ∫ x in p.1..q.1, g x :=
      intervalIntegral.integral_congr_ae (h.mono fun x hx _ => hx)
    rw [loss, loss, loss_ae h n (q :: s), binLoss, binLoss, this]

theorem best_ae (h : f =ᵐ[volume] g) (D : Set ℝ) (X : Fin n → ℝ) : best f D X = best g D X := by
  simp only [best, Near, loss_ae h]

theorem samples_ae (h : f =ᵐ[volume] g) (n : ℕ) : samples f n = samples g n := by
  have : law f = law g := withDensity_congr_ae (h.mono fun x hx => by simp only [hx])
  rw [samples, samples, this]

/-- **One number of bins** for a density that is almost everywhere equal to a plain density. -/
theorem sameNumber_of_ae (hg : Plain g D) (h : f =ᵐ[volume] g) : SameNumber f D := by
  simpa only [SameNumber, least, greatest, samples_ae h, best_ae h] using hg.sameNumber

/-! ## Densities in the class -/

/-- A function that is equal to `f` outside of a finite set. -/
theorem shape_congr {S : Set ℝ} (hS : S.Finite) (hf : Shape f) (hm : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h : ∀ x ∉ S, f x = g x) : Shape g := by
  have ae : f =ᵐ[volume] g := by
    filter_upwards [hS.measure_zero volume |> compl_mem_ae_iff.2] with x hx using h x hx
  have near {x : ℝ} (hx : x ∉ S) : f =ᶠ[𝓝 x] g := by
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy using h y hy
  refine ⟨⟨hm, h0, hf.density.integrable.congr ae, ?_⟩, ?_, fun l t hl => ?_⟩
  · rw [← integral_congr_ae ae]; exact hf.density.total
  · classical
    obtain ⟨Z, hZ⟩ := hf.pieces
    refine ⟨Z ∪ hS.toFinset, fun a b hab hz => ?_⟩
    have out {x : ℝ} (hx : x ∈ Ioo a b) : x ∉ S := fun hs =>
      hz x (Finset.mem_union_right _ (hS.mem_toFinset.2 hs)) hx
    rcases hZ a b hab fun z h1 => hz z (Finset.mem_union_left _ h1) with k | ⟨c, hc, k⟩ | k
    · exact .inl fun x hx => (h x (out hx)).symm.trans (k x hx)
    · exact .inr (.inl ⟨c, hc, fun x hx => (h x (out hx)).symm.trans (k x hx)⟩)
    · have e : EqOn g f (Ioo a b) := fun x hx => (h x (out hx)).symm
      exact .inr (.inr ⟨fun x hx => e hx ▸ k.pos x hx, k.smooth.congr e,
        fun x hx => (near (out hx)).deriv_eq ▸ k.slope x hx,
        k.convex.imp (·.congr e.symm) (·.congr e.symm)⟩)
  · obtain ⟨L, hL⟩ := hf.order_lim l t hl
    refine ⟨L, hL.congr' ?_⟩
    have hl : l ≤ cofinite := by
      rcases hl with ⟨rfl | rfl, -⟩ | ⟨z, rfl | rfl, -⟩
      · exact atTop_le_cofinite
      · exact atBot_le_cofinite
      · exact (nhdsWithin_mono z (t := {z}ᶜ) fun y hy => (mem_Ioi.1 hy).ne').trans
          (nhdsNE_le_cofinite z)
      · exact (nhdsWithin_mono z (t := {z}ᶜ) fun y hy => (mem_Iio.1 hy).ne).trans
          (nhdsNE_le_cofinite z)
    filter_upwards [hl hS.compl_mem_cofinite] with x hx
    rw [order, order, (near hx).deriv_eq, h x hx]

/-- An interval has at most two points that are not inside of it. -/
theorem finite_ends (hD : D.OrdConnected) : (D \ interior D).Finite := by
  refine (Set.toFinite {sInf D, sSup D}).subset fun x ⟨hx, hi⟩ => ?_
  by_contra hne
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  have h1 : ∃ a ∈ D, a < x := by
    by_contra! h; exact hne.1 (IsLeast.csInf_eq ⟨hx, h⟩).symm
  have h2 : ∃ b ∈ D, x < b := by
    by_contra! h; exact hne.2 (IsGreatest.csSup_eq ⟨hx, h⟩).symm
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  exact hi (interior_maximal (Ioo_subset_Icc_self.trans (hD.out ha hb)) isOpen_Ioo ⟨h1, h2⟩)

/-- **One number of bins** for a density in the class without flat intervals. Inside of `D` the
density is positive and equal to a function that is continuous on `D`. -/
theorem sameNumber (hf : Shape f) (hD : IsDomain f D) (h0 : Flats f fun k : Fin 0 => k.elim0)
    (hpos : ∀ x ∈ interior D, 0 < f x) (hg : ContinuousOn g D) (e : EqOn f g (interior D)) :
    SameNumber f D := by
  classical
  have fin := finite_ends hD.interval
  have hx : ∀ x ∉ D \ interior D, f x = D.indicator g x := fun x hx => by
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]; exact e (by_contra fun k => hx ⟨h, k⟩)
    · rw [indicator_of_notMem h, hD.support x h]
  have nonneg : ∀ x ∈ D, 0 ≤ g x := by
    intro x hxD
    -- `D` has an inner point, as `f` is not zero almost everywhere
    have ne : (interior D).Nonempty := by
      by_contra! h
      rw [h, sdiff_empty] at fin
      have : f =ᵐ[volume] 0 := by
        filter_upwards [compl_mem_ae_iff.2 (fin.measure_zero volume)] with y hy
        exact hD.support y hy
      have := integral_congr_ae this
      simp [hf.density.total] at this
    have cl : x ∈ closure (interior D) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ) hD.interval.convex ne]
      exact subset_closure hxD
    have : (𝓝[interior D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 cl
    refine ge_of_tendsto ((hg x hxD).mono interior_subset).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (e hy ▸ hpos y hy).le
  have hm : Measurable (D.indicator g) := by
    have := hg.measurable_piecewise (g := 0) continuousOn_const hD.closed.measurableSet
    rwa [piecewise_eq_indicator] at this
  have hS := shape_congr fin hf hm (indicator_nonneg nonneg) hx
  refine sameNumber_of_ae (g := D.indicator g) ⟨hS, ⟨hD.closed, hD.interval, fun x hx =>
    indicator_of_notMem hx _⟩, hg.congr fun x hx => indicator_of_mem hx _, fun x hx' => ?_,
    fun J hJ => ?_⟩ ?_
  · rw [← hx x fun h => h.2 hx']; exact hpos x hx'
  · obtain ⟨c, hc, h⟩ := hJ.const
    obtain ⟨k, -⟩ := h0.all J ⟨hJ.isOpen, hJ.nonempty, hJ.interval, c, hc,
      (h.union fin).subset fun x ⟨h1, h2⟩ => by
        by_cases k : x ∈ D \ interior D
        · exact .inr k
        · exact .inl ⟨h1, hx x k ▸ h2⟩⟩
    exact k.elim0
  · filter_upwards [compl_mem_ae_iff.2 (fin.measure_zero volume)] with x h using hx x h

/-- The case that `f` itself is continuous on `D`. -/
theorem sameNumber_of_continuousOn (hf : Shape f) (hD : IsDomain f D)
    (h0 : Flats f fun k : Fin 0 => k.elim0) (hpos : ∀ x ∈ interior D, 0 < f x)
    (hc : ContinuousOn f D) : SameNumber f D := sameNumber hf hD h0 hpos hc fun _ _ => rfl

/-! ## Named densities -/

/-- **The normal densities.** -/
theorem normal_sameNumber (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    SameNumber (gaussianPDFReal μ v) univ :=
  sameNumber_of_continuousOn (normal_inClass μ hv).1 (isDomain_univ _) (normal_plain μ hv).2
    (fun x _ => gaussianPDFReal_pos μ v x hv) (by rw [gaussianPDFReal_def]; fun_prop)

/-- **The Cauchy densities.** -/
theorem cauchy_sameNumber (a : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    SameNumber (cauchyPDFReal a γ) univ :=
  sameNumber_of_continuousOn (cauchy_inClass a hγ).1 (isDomain_univ _) (cauchy_plain a hγ).2
    (fun x _ => cauchyPDF_pos a hγ x)
    fun x _ => (cauchy_deriv hγ x).continuousAt.continuousWithinAt

/-- **The gamma densities** with shape `a ≥ 1`. -/
theorem gamma_sameNumber {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) :
    SameNumber (gammaPDFReal a r) (Ici 0) := by
  have a0 : 0 < a := one_pos.trans_le ha
  refine sameNumber (g := fun x => r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)))
    (gamma_inClass a0 hr).1 (gamma_inClass a0 hr).2.2.2 (gamma_plain a0 hr).2 ?_ ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => gammaPDFReal_pos a0 hr hx
  · have := Real.continuous_rpow_const (q := a - 1) (by linarith)
    fun_prop
  · rw [interior_Ici]
    exact fun x hx => by rw [gammaPDFReal, ite_eq_left (le_of_lt hx)]

/-- **The exponential densities.** -/
theorem exponential_sameNumber {r : ℝ} (hr : 0 < r) :
    SameNumber (exponentialPDFReal r) (Ici 0) := gamma_sameNumber le_rfl hr

/-- **The beta densities** with parameters `α, β ≥ 1`, except the uniform density. -/
theorem beta_sameNumber {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (h : α ≠ 1 ∨ β ≠ 1) :
    SameNumber (betaPDFReal α β) (Icc 0 1) := by
  have a0 : 0 < α := one_pos.trans_le hα
  have b0 : 0 < β := one_pos.trans_le hβ
  refine sameNumber (g := betaBody α β) (beta_inClass a0 b0).1 (beta_inClass a0 b0).2.2.2
    (beta_plain a0 b0 h).2 ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => betaPDFReal_pos hx.1 hx.2 a0 b0
  · have h1 := Real.continuous_rpow_const (q := α - 1) (by linarith)
    have h2 := (Real.continuous_rpow_const (q := β - 1) (by linarith)).comp
      (continuous_const.sub continuous_id : Continuous fun x : ℝ => 1 - x)
    exact ((continuous_const.mul h1).mul h2).continuousOn
  · rw [interior_Icc]; exact beta_eqOn α β

/-- **One number of bins for named densities**, in one statement. -/
theorem named_sameNumber :
    (∀ (μ : ℝ) (v : ℝ≥0), v ≠ 0 → SameNumber (gaussianPDFReal μ v) univ) ∧
    (∀ (a : ℝ) (γ : ℝ≥0), γ ≠ 0 → SameNumber (cauchyPDFReal a γ) univ) ∧
    (∀ r : ℝ, 0 < r → SameNumber (exponentialPDFReal r) (Ici 0)) ∧
    (∀ a r : ℝ, 1 ≤ a → 0 < r → SameNumber (gammaPDFReal a r) (Ici 0)) ∧
    (∀ α β : ℝ, 1 ≤ α → 1 ≤ β → (α ≠ 1 ∨ β ≠ 1) → SameNumber (betaPDFReal α β) (Icc 0 1)) :=
  ⟨fun μ _ hv => normal_sameNumber μ hv, fun a _ hγ => cauchy_sameNumber a hγ,
    fun _ hr => exponential_sameNumber hr, fun _ _ ha hr => gamma_sameNumber ha hr,
    fun _ _ hα hβ h => beta_sameNumber hα hβ h⟩

end OneCount
