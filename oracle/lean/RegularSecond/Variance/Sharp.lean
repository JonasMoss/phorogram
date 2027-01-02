module

public import RegularSecond.Variance.Line
public import RegularSecond.Sharp.ListRate
public import RegularSecond.Sharp.Half

/-! # Sharpness in probability

The tail examples with a polynomially large expected gain also have
diverging realized gain in probability. The formula value stays bounded.
The same density works for both origins on ℝ and for fixed origin on
the half-line. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f v : ℝ → ℝ} {Ω : Set ℝ} {𝒢 : Set (ℝ × ℝ)} {c θ : ℝ}

/-- The realized gain divided by γ tends to infinity in probability,
while the log-count prediction has limsup at most 2/√3. -/
def DivergingGain (f v : ℝ → ℝ) (𝒢 : Set (ℝ × ℝ)) : Prop :=
  (∀ M : ℝ, Tendsto (fun n : ℕ => sampleLaw f n
      {X | lineGain 𝒢 f v X ≤ M}) atTop (𝓝 0)) ∧
  ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, lineValue 𝒢 f v n ≤ 2/√3 + ε

theorem diverging_of_gain (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hg : 𝒢 ∈ lineFamilies Ω) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (-(5/6) + c) ≤ gain 𝒢 f n) :
    DivergingGain f v 𝒢 := by
  refine ⟨fun M => ?_,fun ε he => (hf.value_facts hΩ hg he).mono fun _ he => he.2.2.2⟩
  have hh := hf.affordable hΩ hg
  have ht := Influence.variance_ratio (L := fun n => bestLoss 𝒢 f)
    (γ := lineScale f v) hf.sq_pos (hf.count_tendsto hΩ) (fun _ => rfl)
    (hf.variance_search hΩ hh)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => ENNReal.ofReal
      (Var[bestLoss 𝒢 f; sampleLaw f n] / lineScale f v n ^ 2)) atTop (𝓝 0) from
      by simpa using ENNReal.tendsto_ofReal ht) (.of_forall fun _ => bot_le) ?_
  filter_upwards [hf.best_mem hΩ hh,hf.scale_facts hΩ 1,h,
    list_rate (f := f) (f' := v) hc (M+1) 0] with n hm ⟨hn,_,_,_,hγ⟩ hpow hr
  have := (hf.weak hΩ).isProbability_sample n
  refine le_trans (measure_mono ?_) (meas_ge_le_variance_div_sq hm hγ)
  intro X hX
  change (bestRisk 𝒢 f n - bestLoss 𝒢 f X) / lineScale f v n ≤ M at hX
  rw [div_le_iff₀ hγ] at hX
  unfold gain at hpow
  simp only [zero_div,add_zero] at hr
  change lineScale f v n ≤ |bestLoss 𝒢 f X - ∫ Y, bestLoss 𝒢 f Y ∂sampleLaw f n|
  refine le_trans ?_ (le_abs_self _)
  have hp : 0 ≤ (n:ℝ) ^ (-(5/6) + c/2) := by positivity
  linarith only [hX,hpow,hr,hp]

private theorem Layout.both (L : Layout) : ∀ Ω ∈ lineDomains, LineH1 Ω L.f L.f' := by
  intro Ω hΩ
  refine ⟨?_,L.density.nonneg,L.density.integrable,L.density.mass,L.density.sq,
    L.density.slope,fun x _ y _ => L.density.ftc x y⟩
  rintro x hx
  rcases hΩ with rfl | rfl
  · exact (hx trivial).elim
  have h : x < 0 := lt_of_not_ge hx
  refine ⟨L.f_zero h.le,?_⟩
  by_contra hc
  obtain ⟨j,hj⟩ := L.supp' x hc
  linarith [hj.1,L.two_le_x j]

private theorem Layout.diverges (L : Layout) (hc : 0 < c)
    (h : ∀ 𝒢 ∈ ({freeGrids,fixedGrids} : Set (Set (ℝ × ℝ))),
      ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(5/6)+c) ≤ gain 𝒢 L.f n) :
    ∀ 𝒢 ∈ ({freeGrids,fixedGrids} : Set (Set (ℝ × ℝ))), DivergingGain L.f L.f' 𝒢 := by
  intro G hG
  have hg : G ∈ lineFamilies univ := by
    rcases hG with h|h
    · exact .inl ⟨h,rfl⟩
    · exact .inr (.inl h)
  exact diverging_of_gain (.inl rfl) (L.both _ (.inl rfl)) hg hc (h G hG)

/-- The logarithmic moment exponent 1/4 is sharp even in probability. -/
theorem sharp_probability (ht : θ < 1/4) (hp : 0 < θ) :
    ∃ f v : ℝ → ℝ, (∀ Ω ∈ lineDomains, LineH1 Ω f v) ∧ LogMoment f θ ∧
      ∀ 𝒢 ∈ ({freeGrids,fixedGrids} : Set (Set (ℝ × ℝ))), DivergingGain f v 𝒢 := by
  have hd : 0 < 1/4 - θ := by linarith
  have hdt : 1/4 - θ < 1/4 := by linarith
  let L := exampleLayout hd hdt le_rfl
  exact ⟨L.f,L.f',L.both,example_moment hd hdt le_rfl (by ring),
    L.diverges (show 0 < (1/4 - θ)/4/24 by positivity)
      (L.gain_eventually (example_growth hd hdt le_rfl))⟩

/-- With the extra half derivative the exponent 1/6 is sharp even in probability. -/
theorem sharp_probability_half (ht : θ < 1/6) (hp : 0 < θ) :
    ∃ f v : ℝ → ℝ, (∀ Ω ∈ lineDomains, LineH1 Ω f v) ∧ DensityHalf f v ∧ LogMoment f θ ∧
      ∀ 𝒢 ∈ ({freeGrids,fixedGrids} : Set (Set (ℝ × ℝ))), DivergingGain f v 𝒢 := by
  have hd : 0 < 1/6 - θ := by linarith
  have hdt : 1/6 - θ < 1/6 := by linarith
  have hup : (1/6:ℝ) ≤ 1/4 := by norm_num
  let L := exampleLayout hd hdt hup
  exact ⟨L.f,L.f',L.both,⟨L.density,example_half hd hdt le_rfl⟩,
    example_moment hd hdt hup (by ring),
    L.diverges (show 0 < (1/6 - θ)/4/24 by positivity)
      (L.gain_eventually (example_growth hd hdt hup))⟩

end OracleCount.RegularSecond
