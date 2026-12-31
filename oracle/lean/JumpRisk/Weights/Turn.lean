module

public import JumpRisk.Weights.MixtureRisk

/-! # Shifting the dyadic grid around the circle

`turn σ` moves (0,1] by σ, and the part beyond 1 comes back at 0. A sample from f that is moved in
this way is a sample from `spin f σ`, which again has bounded variation. So an estimate for the
moved sample, moved back, has the risk of the estimate at the density `spin f σ`. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
open GeneralPilot

/-- **The shift by σ around the circle.** -/
def turn (σ x : ℝ) : ℝ := if x + σ ≤ 1 then x + σ else x + σ - 1

/-- The density of the shifted observations, for a function f that is zero outside of (0,1]. -/
def spin (f : ℝ → ℝ) (σ x : ℝ) : ℝ := f (x - σ) + f (x - σ + 1)

variable {f : ℝ → ℝ} {σ θ c M x : ℝ} {n : ℕ}

theorem turn_meas (σ : ℝ) : Measurable (turn σ) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

theorem turn_mem (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hx : x ∈ Ioc (0:ℝ) 1) : turn σ x ∈ Ioc (0:ℝ) 1 := by
  unfold turn
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨by linarith, by linarith [hx.2]⟩

theorem spin_turn (hf : ∀ x, x ∉ Ioc (0:ℝ) 1 → f x = 0) (hx : x ∈ Ioc (0:ℝ) 1) :
    spin f σ (turn σ x) = f x := by
  unfold spin turn
  split_ifs with h
  · rw [add_sub_cancel_right, hf (x + 1) fun h2 => by linarith [h2.2, hx.1], add_zero]
  · rw [show x + σ - 1 - σ = x - 1 by ring, sub_add_cancel,
      hf (x - 1) fun h2 => by linarith [h2.1, hx.2], zero_add]

/-- Lebesgue measure on (0,1] is invariant. -/
theorem turn_mp (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : MeasurePreserving (turn σ) unitVol unitVol := by
  refine ⟨turn_meas σ, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (turn_meas σ) hs, unitVol, Measure.restrict_apply (turn_meas σ hs),
    Measure.restrict_apply hs, ← measure_inter_add_sdiff _ (measurableSet_Iic (a := 1 - σ)),
    ← measure_inter_add_sdiff (s ∩ Ioc 0 1) (measurableSet_Ioi (a := σ))]
  congr 1
  · rw [← measure_preimage_add_right volume σ (s ∩ Ioc 0 1 ∩ Ioi σ)]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Iic, mem_Ioi, turn]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      rw [ite_eq_left (by linarith)] at h2
      exact ⟨⟨h2, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩
      rw [ite_eq_left h3.2]
      exact ⟨⟨h2, by linarith, by linarith⟩, by linarith⟩
  · rw [← measure_preimage_add_right volume (σ - 1) ((s ∩ Ioc 0 1) \ Ioi σ)]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Iic, mem_Ioi, mem_sdiff, turn, not_le,
      not_lt]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      rw [ite_eq_right (by linarith), show x + σ - 1 = x + (σ - 1) by ring] at h2
      exact ⟨⟨h2, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩
      rw [ite_eq_right (by linarith), show x + σ - 1 = x + (σ - 1) by ring]
      exact ⟨⟨h2, by linarith, by linarith⟩, by linarith⟩

theorem add_bv {p q : ℝ → ℝ} {s : Set ℝ} (hp : BoundedVariationOn p s)
    (hq : BoundedVariationOn q s) : BoundedVariationOn (fun x => p x + q x) s := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp, hq⟩) (iSup_le fun ⟨n, u, hu, us⟩ => ?_)
  calc _ ≤ ∑ i ∈ Finset.range n, (edist (p (u (i+1))) (p (u i)) + edist (q (u (i+1))) (q (u i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (eVariationOn.sum_le (f := p) (n := n) hu us)
          (eVariationOn.sum_le (f := q) (n := n) hu us)

theorem spin_bv (h : BoundedVariationOn f univ) (σ : ℝ) : BoundedVariationOn (spin f σ) univ := by
  have h1 (b : ℝ) : BoundedVariationOn (fun x => f (x + b)) univ :=
    ne_top_of_le_ne_top h (eVariationOn.comp_le_of_monotoneOn f (fun x => x + b)
      (fun x _ y _ hxy => by simp only; linarith) fun x _ => mem_univ _)
  have h2 := add_bv (h1 (-σ)) (h1 (-σ + 1))
  convert h2 using 2 with x
  rw [spin, sub_eq_add_neg, add_assoc]

/-- On (0,1] the function `spin f σ` takes values of f there. -/
theorem spin_val (hf : ∀ x, x ∉ Ioc (0:ℝ) 1 → f x = 0) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (hx : x ∈ Ioc (0:ℝ) 1) : ∃ y ∈ Ioc (0:ℝ) 1, spin f σ x = f y := by
  rcases lt_or_ge σ x with h | h
  · exact ⟨x - σ, ⟨by linarith, by linarith [hx.2]⟩, by
      rw [spin, hf (x - σ + 1) fun h2 => by linarith [h2.2], add_zero]⟩
  · exact ⟨x - σ + 1, ⟨by linarith [hx.1], by linarith⟩, by
      rw [spin, hf (x - σ) fun h2 => by linarith [h2.1], zero_add]⟩

theorem spin_setup (s : Setup f θ c M) (hf : ∀ x, x ∉ Ioc (0:ℝ) 1 → f x = 0) (h0 : 0 ≤ σ)
    (h1 : σ ≤ 1) : Setup (spin f σ) θ c M where
  meas := (s.meas.comp (by fun_prop)).add (s.meas.comp (by fun_prop))
  nonneg x := add_nonneg (s.nonneg _) (s.nonneg _)
  le x := by
    unfold spin
    by_cases h : x - σ ∈ Ioc (0:ℝ) 1
    · rw [hf (x - σ + 1) fun h2 => by linarith [h2.2, h.1], add_zero]; exact s.le _
    · rw [hf _ h, zero_add]; exact s.le _
  mass := by
    have hm : Measurable (spin f σ) :=
      (s.meas.comp (by fun_prop)).add (s.meas.comp (by fun_prop))
    rw [← (turn_mp h0 h1).map_eq, integral_map (turn_meas σ).aemeasurable
      hm.aestronglyMeasurable, ← s.mass]
    exact integral_congr_ae (unit_ae.mono fun x hx => spin_turn hf hx)
  θ0 := s.θ0
  θ1 := s.θ1
  c0 := s.c0
  low x hx := by
    obtain ⟨y, hy, e⟩ := spin_val hf h0 h1 hx
    have := s.low y hy
    unfold mixed at this ⊢
    rwa [e]

/-- The law of a shifted observation. -/
theorem turn_law (s : Setup f θ c M) (hf : ∀ x, x ∉ Ioc (0:ℝ) 1 → f x = 0) (h0 : 0 ≤ σ)
    (h1 : σ ≤ 1) : MeasurePreserving (turn σ) (densLaw f) (densLaw (spin f σ)) := by
  refine ⟨turn_meas σ, Measure.ext fun A hA => ?_⟩
  have hm : Measurable fun x => ENNReal.ofReal (spin f σ x) :=
    (spin_setup s hf h0 h1).meas.ennreal_ofReal
  rw [Measure.map_apply (turn_meas σ) hA, densLaw, densLaw, withDensity_apply _ (turn_meas σ hA),
    withDensity_apply _ hA, ← unitVol, ← lintegral_indicator (turn_meas σ hA),
    ← lintegral_indicator hA, ← (turn_mp h0 h1).lintegral_comp (hm.indicator hA)]
  refine lintegral_congr_ae (unit_ae.mono fun x hx => ?_)
  by_cases h : turn σ x ∈ A
  · simp only [indicator, mem_preimage, h, ↓reduceIte, spin_turn hf hx]
  · simp only [indicator, mem_preimage, h, ↓reduceIte]

theorem turn_sample (s : Setup f θ c M) (hf : ∀ x, x ∉ Ioc (0:ℝ) 1 → f x = 0) (h0 : 0 ≤ σ)
    (h1 : σ ≤ 1) (n : ℕ) : MeasurePreserving (fun (X : Fin n → ℝ) i => turn σ (X i))
      (sampleLaw f n) (sampleLaw (spin f σ) n) := by
  have := (spin_setup s hf h0 h1).law_prob
  exact measurePreserving_pi _ _ fun _ => turn_law s hf h0 h1

/-- The distance of a shifted estimate. -/
theorem turn_hell (hf : ∀ x, x ∉ Ioc (0:ℝ) 1 → f x = 0) (hm : Measurable f) (h0 : 0 ≤ σ)
    (h1 : σ ≤ 1) {g : ℝ → ℝ} (hg : Measurable g) :
    hell (fun x => g (turn σ x)) (mixed θ f) = hell g (mixed θ (spin f σ)) := by
  have hs : Measurable (spin f σ) := (hm.comp (by fun_prop)).add (hm.comp (by fun_prop))
  have h2 : Measurable fun x => (√(g x) - √(mixed θ (spin f σ) x)) ^ 2 :=
    (hg.sqrt.sub ((hs.const_mul _).add_const _).sqrt).pow_const 2
  rw [hell, hell, interval_eq, interval_eq]
  conv_rhs => rw [← (turn_mp h0 h1).map_eq]
  rw [integral_map (turn_meas σ).aemeasurable h2.aestronglyMeasurable]
  exact integral_congr_ae (unit_ae.mono fun x hx => by simp only [mixed, spin_turn hf hx])

end OracleCount.JumpRisk.Weights
