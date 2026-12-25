module

public import TameBins.TameShape
public import TameBins.ExampleCriteria
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Monotone functions near an end

`Dir l τ` says that one moves to the right (`τ = 1`) or to the left (`τ = -1`) towards the end `l`.
All lemmas treat the four kinds of ends at once:

* `Dir.lower`: a function that increases towards the end is bounded below there.
* `Dir.integrable`: a bounded monotone function has an integrable derivative.
* `IsEnd.not_integrable`: if `t h ≥ c > 0` near the end, then `h` is not integrable.
* `IsEnd.integrable_rpow`: when `t ^ (-γ)` is integrable.
-/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins

variable {f g h t : ℝ → ℝ} {l l' : Filter ℝ} {σ τ B c γ : ℝ}

/-- The direction in which one moves towards the end `l`. -/
def Dir (l : Filter ℝ) (τ : ℝ) : Prop :=
  (τ = 1 ∧ (l = atTop ∨ ∃ z, l = 𝓝[<] z)) ∨ (τ = -1 ∧ (l = atBot ∨ ∃ z, l = 𝓝[>] z))

theorem Dir.side (h : Dir l τ) : Side l := by
  rcases h with ⟨-, h | ⟨z, h⟩⟩ | ⟨-, h | ⟨z, h⟩⟩
  exacts [Or.inl (Or.inl h), Or.inr ⟨z, Or.inr h⟩, Or.inl (Or.inr h), Or.inr ⟨z, Or.inl h⟩]

/-- Reflection of an end. -/
theorem Dir.reflect (h : Dir l (-1)) : ∃ l', Dir l' 1 ∧ Tendsto Neg.neg l l' ∧
    Tendsto Neg.neg l' l := by
  rcases h with ⟨h, -⟩ | ⟨-, rfl | ⟨z, rfl⟩⟩
  · norm_num at h
  · exact ⟨atTop, Or.inl ⟨rfl, Or.inl rfl⟩, tendsto_neg_atBot_atTop, tendsto_neg_atTop_atBot⟩
  · refine ⟨𝓝[<] (-z), Or.inl ⟨rfl, Or.inr ⟨_, rfl⟩⟩, tendsto_neg_nhdsGT, ?_⟩
    simpa using tendsto_neg_nhdsLT (a := -z)

theorem integrableAtFilter_of_neg (hl : Tendsto Neg.neg l l')
    (h : IntegrableAtFilter (fun x => f (-x)) l') : IntegrableAtFilter f l := by
  obtain ⟨s, hs, h1⟩ := h
  refine ⟨Neg.neg ⁻¹' s, hl hs, ?_⟩
  have := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := fun x => f (-x)) (s := s)).2 h1
  simpa [Function.comp_def] using this

theorem reflect_deriv (hl : Tendsto Neg.neg l' l)
    (hg : ∀ᶠ x in l, DifferentiableAt ℝ g x ∧ 0 ≤ -1 * deriv g x) :
    ∀ᶠ x in l', DifferentiableAt ℝ (fun x => g (-x)) x ∧ 0 ≤ 1 * deriv (fun x => g (-x)) x := by
  filter_upwards [hl.eventually hg] with x hx
  exact ⟨(differentiableAt_comp_neg (f := g)).2 hx.1, by rw [deriv_comp_neg]; linarith [hx.2]⟩

/-- A function that increases towards an end is bounded below there by any of its late values. -/
theorem Dir.lower (hl : Dir l τ) (hg : ∀ᶠ x in l, DifferentiableAt ℝ g x ∧ 0 ≤ τ * deriv g x) :
    ∀ᶠ x₀ in l, ∀ᶠ x in l, g x₀ ≤ g x := by
  have key : ∀ (l : Filter ℝ) (g : ℝ → ℝ), Dir l 1 →
      (∀ᶠ x in l, DifferentiableAt ℝ g x ∧ 0 ≤ 1 * deriv g x) →
      ∀ᶠ x₀ in l, ∀ᶠ x in l, g x₀ ≤ g x := by
    intro l g hl hg
    have mono : ∀ K : Set ℝ, Convex ℝ K →
        (∀ x ∈ K, DifferentiableAt ℝ g x ∧ 0 ≤ 1 * deriv g x) → MonotoneOn g K := fun K hK h =>
      monotoneOn_of_deriv_nonneg hK (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
        (fun x hx => (h x (interior_subset hx)).1.differentiableWithinAt)
        fun x hx => by simpa using (h x (interior_subset hx)).2
    rcases hl with ⟨-, rfl | ⟨z, rfl⟩⟩ | ⟨h, -⟩
    · obtain ⟨m, hm⟩ := eventually_atTop.1 hg
      filter_upwards [eventually_ge_atTop m] with x₀ h0
      filter_upwards [eventually_ge_atTop x₀] with x hx
      exact mono (Ici m) (convex_Ici m) hm h0 (h0.trans hx) hx
    · obtain ⟨u, hu, hm⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hg
      filter_upwards [Ioo_mem_nhdsLT hu] with x₀ h0
      filter_upwards [Ioo_mem_nhdsLT h0.2] with x hx
      exact mono (Ioo u z) (convex_Ioo u z) hm h0 ⟨h0.1.trans hx.1, hx.2⟩ hx.1.le
    · norm_num at h
  rcases hl with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact key l g (Or.inl ⟨rfl, h⟩) hg
  · obtain ⟨l', h1, h2, h3⟩ := Dir.reflect (Or.inr ⟨rfl, h⟩)
    filter_upwards [h2.eventually (key l' _ h1 (reflect_deriv h3 hg))] with x₀ h0
    filter_upwards [h2.eventually h0] with x hx
    simpa using hx

/-- A function that increases towards an end and is bounded above has an integrable derivative. -/
theorem Dir.integrable_of_upper (hl : Dir l τ)
    (hg : ∀ᶠ x in l, DifferentiableAt ℝ g x ∧ 0 ≤ τ * deriv g x) (hB : ∀ᶠ x in l, g x ≤ B) :
    IntegrableAtFilter (deriv g) l := by
  have key : ∀ (l : Filter ℝ) (g : ℝ → ℝ), Dir l 1 →
      (∀ᶠ x in l, DifferentiableAt ℝ g x ∧ 0 ≤ 1 * deriv g x) → (∀ᶠ x in l, g x ≤ B) →
      IntegrableAtFilter (deriv g) l := by
    intro l g hl hg hB
    have ftc : ∀ a b, a ≤ b → (∀ x ∈ Icc a b, (DifferentiableAt ℝ g x ∧ 0 ≤ 1 * deriv g x) ∧
        g x ≤ B) → IntegrableOn (deriv g) (Ioc a b) ∧ (∫ x in a..b, ‖deriv g x‖) ≤ B - g a := by
      intro a b hab h
      have h1 : IntegrableOn (deriv g) (Ioc a b) :=
        intervalIntegral.integrableOn_deriv_of_nonneg
          (fun x hx => (h x hx).1.1.continuousAt.continuousWithinAt)
          (fun x hx => (h x (Ioo_subset_Icc_self hx)).1.1.hasDerivAt)
          fun x hx => by simpa using (h x (Ioo_subset_Icc_self hx)).1.2
      refine ⟨h1, ?_⟩
      have h2 : (∫ x in a..b, ‖deriv g x‖) = ∫ x in a..b, deriv g x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hab] at hx
        exact Real.norm_of_nonneg (by simpa using (h x hx).1.2)
      rw [h2, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => (h x (by rwa [uIcc_of_le hab] at hx)).1.1.hasDerivAt)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h1)]
      linarith [(h b ⟨hab, le_rfl⟩).2]
    rcases hl with ⟨-, rfl | ⟨z, rfl⟩⟩ | ⟨h, -⟩
    · obtain ⟨m, hm⟩ := eventually_atTop.1 (hg.and hB)
      have h1 := fun n : ℕ => ftc m (m + n) (by simp) fun x hx => hm x hx.1
      exact ⟨Ioi m, Ioi_mem_atTop m, integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop)
        (B - g m) m (fun n => (h1 n).1)
        (tendsto_atTop_add_const_left _ m tendsto_natCast_atTop_atTop)
        (Eventually.of_forall fun n => (h1 n).2)⟩
    · obtain ⟨u, hu, hm⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.and hB)
      obtain ⟨m, hm1, hm2⟩ := exists_between (show u < z from hu)
      obtain ⟨b, -, hb, hb'⟩ := exists_seq_strictMono_tendsto' hm2
      have h1 := fun n : ℕ => ftc m (b n) (hb n).1.le
        fun x hx => hm ⟨hm1.trans_le hx.1, hx.2.trans_lt (hb n).2⟩
      refine ⟨Ioc m z, Ioc_mem_nhdsLT hm2, integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
        (l := atTop) (I := B - g m) (fun n => (h1 n).1) hb' (Eventually.of_forall fun n => ?_)⟩
      rw [← intervalIntegral.integral_of_le (hb n).1.le]
      exact (h1 n).2
    · norm_num at h
  rcases hl with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact key l g (Or.inl ⟨rfl, h⟩) hg hB
  · obtain ⟨l', h1, h2, h3⟩ := Dir.reflect (Or.inr ⟨rfl, h⟩)
    have h4 := key l' _ h1 (reflect_deriv h3 hg) (h3.eventually hB)
    refine integrableAtFilter_of_neg h2 ?_
    have h5 : deriv (fun x => g (-x)) = -fun x => deriv g (-x) :=
      funext fun x => deriv_comp_neg g x
    rw [h5] at h4
    simpa using h4.neg

/-- A function that decreases towards an end and is bounded below has an integrable derivative. -/
theorem Dir.integrable_of_lower (hl : Dir l τ)
    (hg : ∀ᶠ x in l, DifferentiableAt ℝ g x ∧ τ * deriv g x ≤ 0) (hB : ∀ᶠ x in l, B ≤ g x) :
    IntegrableAtFilter (deriv g) l := by
  have h1 : deriv (-g) = -deriv g := funext fun x => deriv.neg
  have := hl.integrable_of_upper (g := -g) (B := -B)
    (hg.mono fun x hx => ⟨hx.1.neg, by rw [h1, Pi.neg_apply]; linarith [hx.2]⟩)
    (hB.mono fun x hx => neg_le_neg hx)
  rw [h1] at this
  simpa using this.neg

/-- A measurable function that is dominated near an end by an integrable one. -/
theorem Side.integrable_of_le (hl : Side l) (hf : Measurable f) (h : ∀ᶠ x in l, |f x| ≤ g x)
    (hg : IntegrableAtFilter g l) : IntegrableAtFilter f l := by
  have h1 : f =O[l] g := Asymptotics.IsBigO.of_bound 1 <| h.mono fun x hx => by
    rw [one_mul]; exact hx.trans (le_abs_self _)
  have h2 : StronglyMeasurableAtFilter f l := hf.stronglyMeasurable.stronglyMeasurableAtFilter
  rcases hl with (rfl | rfl) | ⟨z, rfl | rfl⟩ <;> exact h1.integrableAtFilter h2 hg

/-! ## The distance to an end -/

theorem IsEnd.measurable (h : IsEnd l t) : Measurable t := by
  rcases h with ⟨-, rfl⟩ | ⟨z, -, rfl⟩ <;> fun_prop

/-- The distance `t` is affine near the end. It grows towards the ends of the line, and it falls to
zero towards a point. -/
theorem IsEnd.dir (h : IsEnd l t) : ∃ σ τ : ℝ, Dir l τ ∧ (σ = 1 ∨ σ = -1) ∧
    (((l = atTop ∨ l = atBot) ∧ τ = σ) ∨ ((∃ z, l = 𝓝[>] z ∨ l = 𝓝[<] z) ∧ τ = -σ)) ∧
    ∀ᶠ x in l, 0 < t x ∧ HasDerivAt t σ x := by
  rcases h with ⟨rfl | rfl, rfl⟩ | ⟨z, rfl | rfl, rfl⟩
  · refine ⟨1, 1, Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl rfl, Or.inl ⟨Or.inl rfl, rfl⟩, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact ⟨abs_pos.2 hx.ne', hasDerivAt_abs_pos hx⟩
  · refine ⟨-1, -1, Or.inr ⟨rfl, Or.inl rfl⟩, Or.inr rfl, Or.inl ⟨Or.inr rfl, rfl⟩, ?_⟩
    filter_upwards [eventually_lt_atBot 0] with x hx
    exact ⟨abs_pos.2 hx.ne, hasDerivAt_abs_neg hx⟩
  · refine ⟨1, -1, Or.inr ⟨rfl, Or.inr ⟨z, rfl⟩⟩, Or.inl rfl, Or.inr ⟨⟨z, Or.inl rfl⟩, rfl⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : z < x)
    exact ⟨abs_pos.2 (sub_pos.2 hx).ne', 
      (hasDerivAt_abs_pos (sub_pos.2 hx)).comp_sub_const x z⟩
  · refine ⟨-1, 1, Or.inl ⟨rfl, Or.inr ⟨z, rfl⟩⟩, Or.inr rfl, Or.inr ⟨⟨z, Or.inr rfl⟩, by simp⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < z)
    exact ⟨abs_pos.2 (sub_neg.2 hx).ne, 
      (hasDerivAt_abs_neg (sub_neg.2 hx)).comp_sub_const x z⟩

/-- If `t |h| ≥ c > 0` near an end, then `h` is not integrable there. -/
theorem IsEnd.not_integrable (hl : IsEnd l t) (hc : 0 < c) (h1 : ∀ᶠ x in l, c ≤ t x * |h x|) :
    ¬IntegrableAtFilter h l := by
  rintro ⟨s, hs, h2⟩
  obtain ⟨σ, τ, -, hσ, -, ht⟩ := hl.dir
  have hd : ∀ᶠ x in l, HasDerivAt (fun x => Real.log (t x)) (σ / t x) x :=
    ht.mono fun x hx => hx.2.log hx.1.ne'
  have hO : deriv (fun x => Real.log (t x)) =O[l] h := by
    refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [hd, ht, h1] with x h3 h4 h5
    have h6 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [h3.deriv, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, h6, abs_of_pos h4.1,
      div_le_iff₀ h4.1, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hT := tendsto_abs_log hl
  have hD : ∀ᶠ x in l, DifferentiableAt ℝ (fun x => Real.log (t x)) x :=
    hd.mono fun x hx => hx.differentiableAt
  rcases hl.side with (rfl | rfl) | ⟨z, rfl | rfl⟩ <;>
    exact not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter _ hs hD hT hO h2

/-- `t ^ (-γ)` is integrable at the ends of the line if `γ > 1`, and at a point if `γ < 1`. -/
theorem IsEnd.integrable_rpow (hl : IsEnd l t)
    (hγ : ((l = atTop ∨ l = atBot) ∧ 1 < γ) ∨ (∃ z, l = 𝓝[>] z ∨ l = 𝓝[<] z) ∧ γ < 1) :
    IntegrableAtFilter (fun x => t x ^ (-γ)) l := by
  obtain ⟨σ, τ, hd, hσ, hτ, ht⟩ := hl.dir
  have hne := hl.side.neBot
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : 1 - γ ≠ 0 := by
    rcases hγ with ⟨-, h⟩ | ⟨-, h⟩ <;> [exact (by linarith : 1 - γ < 0).ne; exact (sub_pos.2 h).ne']
  have key : ∀ᶠ x in l, HasDerivAt (fun x => t x ^ (1 - γ) / (1 - γ)) (σ * t x ^ (-γ)) x := by
    filter_upwards [ht] with x hx
    refine ((hx.2.rpow_const (p := 1 - γ) (Or.inl hx.1.ne')).div_const (1 - γ)).congr_deriv ?_
    rw [show 1 - γ - 1 = -γ by ring]
    field_simp
  have excl : ∀ z, ((l = atTop ∨ l = atBot) → (l = 𝓝[>] z ∨ l = 𝓝[<] z) → False) := by
    intro z h h'
    have h2 : Disjoint l l := by
      have h3 : l ≤ 𝓝 z := by rcases h' with rfl | rfl <;> exact nhdsWithin_le_nhds
      rcases h with rfl | rfl
      · exact (disjoint_nhds_atTop z).mono_left h3
      · exact (disjoint_nhds_atBot z).mono_left h3
    exact hne.ne (disjoint_self.1 h2)
  have hint : IntegrableAtFilter (deriv fun x => t x ^ (1 - γ) / (1 - γ)) l := by
    rcases hγ with ⟨hi, h⟩ | ⟨⟨z, hi⟩, h⟩
    · have hτ : τ = σ := by
        rcases hτ with h | ⟨⟨z, h⟩, -⟩
        exacts [h.2, (excl z hi h).elim]
      refine hd.integrable_of_upper (B := 0) ?_ ?_
      · filter_upwards [key, ht] with x h2 h3
        refine ⟨h2.differentiableAt, ?_⟩
        rw [h2.deriv, hτ, ← mul_assoc, hs, one_mul]
        exact Real.rpow_nonneg h3.1.le _
      · filter_upwards [ht] with x h3
        exact div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg h3.1.le _) (by linarith)
    · have hτ : τ = -σ := by
        rcases hτ with h | h
        exacts [(excl z h.1 hi).elim, h.2]
      refine hd.integrable_of_lower (B := 0) ?_ ?_
      · filter_upwards [key, ht] with x h2 h3
        refine ⟨h2.differentiableAt, ?_⟩
        rw [h2.deriv, hτ, ← mul_assoc, neg_mul, hs, neg_one_mul]
        exact neg_nonpos.2 (Real.rpow_nonneg h3.1.le _)
      · filter_upwards [ht] with x h3
        exact div_nonneg (Real.rpow_nonneg h3.1.le _) (by linarith)
  have h4 : IntegrableAtFilter (fun x => σ * deriv (fun x => t x ^ (1 - γ) / (1 - γ)) x) l := by
    obtain ⟨s, hs, h5⟩ := hint
    exact ⟨s, hs, h5.const_mul σ⟩
  refine hl.side.integrable_of_le (hl.measurable.pow_const _) ?_ h4
  filter_upwards [key, ht] with x h2 h3
  rw [h2.deriv, ← mul_assoc, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg h3.1.le _)]

end TameBins
