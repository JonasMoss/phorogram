module

public import SharpCount.KappaPoint
public import SharpCount.TwoBlocks

/-! # The limit of the mean gain along the density

For small tilts, long blocks and fine meshes the mean gain per unit of length is close to the tube
rate, in L¹ over the points where f is positive and f' is not zero. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g ω : ℝ → ℝ} {a θ : ℝ} {T k : ℕ}

/-- The mean gain is measurable in the slope and the density. -/
theorem gainRisk_measurable (a δ η : ℝ) (m : ℕ) :
    Measurable fun p : ℝ × ℝ => gainRisk a p.1 p.2 δ η m := by
  have h1 : Continuous fun q : (ℝ × ℝ) × (ℕ → ℝ) =>
      opt (fun i j => modelCost q.1.1 q.1.2 δ q.2 i j +
        η * tubeStep a q.1.1 q.1.2 δ q.2 i j) m := by
    have := tri_cts a
    refine opt_continuous (fun i j => ?_) m
    unfold modelCost tubeStep; fun_prop
  have h2 : Measurable fun p : ℝ × ℝ => tiltRisk a p.1 p.2 δ η m :=
    (h1.stronglyMeasurable.integral_prod_right (ν := gaussLaw)).measurable
  have h3 : Measurable fun p : ℝ × ℝ => modelRisk p.1 p.2 δ m :=
    modelRisk_measurable measurable_fst measurable_snd δ m
  exact (h2.sub h3).div_const η

/-- The mean gain per unit of length at the point x, for blocks of length T with mesh 1/k. -/
def gainAt (a : ℝ) (f g : ℝ → ℝ) (θ : ℝ) (T k : ℕ) (x : ℝ) : ℝ :=
  gainRate a θ T k (g x) (f x)

theorem length_eq (T : ℕ) (hk : 0 < k) : ((T*k:ℕ):ℝ)*(1/k) = T := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  push_cast; field_simp

theorem gainAt_nonneg (hD : Dens f g) (ha : 0 < a) (hθ : θ ≠ 0) (T k : ℕ) (x : ℝ) :
    0 ≤ gainAt a f g θ T k x :=
  div_nonneg (gainRisk_nonneg ha (hD.nonneg x) (by positivity) hθ _ _) T.cast_nonneg

theorem gainAt_le (hD : Dens f g) (ha : 0 < a) (hθ : θ ≠ 0) (hT : 0 < T) (hk : 0 < k) (x : ℝ) :
    gainAt a f g θ T k x ≤ f x/a := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [gainAt, gainRate, div_le_iff₀ hT']
  refine (gainRisk_le ha (hD.nonneg x) (by positivity) hθ _ _).trans_eq ?_
  rw [length_eq T hk]; ring

theorem gainAt_aemeas (hD : Dens f g) (a θ : ℝ) (T k : ℕ) :
    AEMeasurable (gainAt a f g θ T k) (volume.restrict (Ioc (0:ℝ) 1)) := by
  have h1 : AEMeasurable g (volume.restrict (Ioc (0:ℝ) 1)) :=
    (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  exact ((gainRisk_measurable a (1/k) θ (T*k)).comp_aemeasurable
    ((continuous_abs.measurable.comp_aemeasurable h1).prodMk
      hD.cont.measurable.aemeasurable)).div_const _

/-- The rate along the density. -/
def rateAt (ω : ℝ → ℝ) (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := tubeRate ω a |g x| (f x)

/-- The filter of small tilts, long blocks and fine meshes. -/
def gainFilter : Filter (ℝ × ℕ × ℕ) := 𝓝[≠] 0 ×ˢ (atTop ×ˢ atTop)

instance : gainFilter.NeBot := by unfold gainFilter; infer_instance
instance : gainFilter.IsCountablyGenerated := by unfold gainFilter; infer_instance

theorem gainFilter_eventually {P : ℝ × ℕ × ℕ → Prop} (h : ∀ᶠ p in gainFilter, P p) :
    ∃ (η : ℝ) (T₀ : ℕ), 0 < η ∧ 0 < T₀ ∧ ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ η → ∀ T k : ℕ, T₀ ≤ T → T₀ ≤ k →
      P (θ, T, k) := by
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.mp h
  obtain ⟨u, hu, v, hv, h'⟩ := eventually_prod_iff.mp hq
  obtain ⟨T₀, h1⟩ := eventually_atTop.mp (hu.and hv)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hp
  obtain ⟨ε, hε, hp⟩ := hp
  refine ⟨ε/2, T₀+1, by positivity, by omega, fun θ h0 h2 T k hT hk => h ?_ (h' ?_ ?_)⟩
  · refine hp ?_ h0
    rw [Real.dist_eq, sub_zero]; linarith
  · exact (h1 T (by omega)).1
  · exact (h1 k (by omega)).2

theorem gainFilter_pos : ∀ᶠ p in gainFilter, p.1 ≠ 0 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
  refine eventually_prod_iff.mpr ⟨fun θ => θ ≠ 0, eventually_mem_nhdsWithin,
    fun q => 0 < q.1 ∧ 0 < q.2, ?_, fun h1 _ h2 => ⟨h1, h2⟩⟩
  exact (eventually_gt_atTop 0).prod_mk (eventually_gt_atTop 0)

/-- The pointwise limit. -/
theorem gainAt_tendsto (hω : IsTubeDensity ω) (hs : TiltScale) (ha : 0 < a) {x : ℝ}
    (hf : 0 < f x) (hg : g x ≠ 0) :
    Tendsto (fun p : ℝ × ℕ × ℕ => gainAt a f g p.1 p.2.1 p.2.2 x) gainFilter
      (𝓝 (rateAt ω a f g x)) := by
  rw [Metric.tendsto_nhds]
  intro ϑ hϑ
  obtain ⟨η, L, δ₀, hη, hL, hδ₀, h⟩ := rate_point hω hs ha (abs_pos.mpr hg) hf (half_pos hϑ)
  have h1 : ∀ᶠ θ : ℝ in 𝓝[≠] 0, θ ≠ 0 ∧ |θ| ≤ η := by
    refine eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hη] with θ hθ
    simpa using hθ
  have h2 : ∀ᶠ T : ℕ in atTop, 0 < T ∧ L ≤ T :=
    (eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop L)
  have h3 : ∀ᶠ k : ℕ in atTop, 0 < k ∧ 1/(k:ℝ) ≤ δ₀ := by
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/δ₀)]
      with k hk hk2
    exact ⟨hk, (one_div_le (by exact_mod_cast hk) hδ₀).mpr hk2⟩
  refine eventually_prod_iff.mpr ⟨_, h1, _, h2.prod_mk h3, fun {θ} hθ {q} hq => ?_⟩
  obtain ⟨⟨hT, hLT⟩, hk, hkδ⟩ := hq
  have hT' : (0:ℝ) < q.1 := by exact_mod_cast hT
  have hk' : (0:ℝ) < q.2 := by exact_mod_cast hk
  have h4 := h (1/q.2) (q.1*q.2) (by positivity) hkδ (by rwa [length_eq _ hk]) θ hθ.1 hθ.2
  rw [length_eq _ hk] at h4
  rw [Real.dist_eq, gainAt, gainRate, rateAt]
  have e : gainRisk a |g x| (f x) (1/q.2) θ (q.1*q.2) / q.1 - tubeRate ω a |g x| (f x) =
      (gainRisk a |g x| (f x) (1/q.2) θ (q.1*q.2) - tubeRate ω a |g x| (f x) * q.1)/q.1 := by
    field_simp
  rw [e, abs_div, abs_of_pos hT', div_lt_iff₀ hT']
  nlinarith

theorem rateAt_nonneg (hω : IsTubeDensity ω) (ha : 0 < a) {x : ℝ} (hf : 0 < f x) :
    0 ≤ rateAt ω a f g x := tubeRate_nonneg hω ha (abs_nonneg _) hf

theorem rateAt_le (hω : IsTubeDensity ω) (ha : 0 < a) {x : ℝ} (hf : 0 < f x) :
    rateAt ω a f g x ≤ f x/a := tubeRate_le hω ha (abs_nonneg _) hf

theorem rateAt_zero (ω : ℝ → ℝ) (a : ℝ) {x : ℝ} (hg : g x = 0) : rateAt ω a f g x = 0 := by
  rw [rateAt, hg, abs_zero, tubeRate_zero]

/-- The rate is measurable, as a limit of measurable functions. -/
theorem rateAt_aemeas (hD : Dens f g) (hω : IsTubeDensity ω) (hs : TiltScale) (ha : 0 < a)
    {S : Set ℝ} (hS : MeasurableSet S) (hS1 : S ⊆ Ioc 0 1) (hf : ∀ x ∈ S, 0 < f x) :
    AEMeasurable (rateAt ω a f g) (volume.restrict S) := by
  have hle : volume.restrict S ≤ volume.restrict (Ioc 0 1) := Measure.restrict_mono hS1 le_rfl
  have hgm : AEMeasurable g (volume.restrict S) :=
    (hD.int 0 1).1.aestronglyMeasurable.aemeasurable.mono_measure hle
  have hz : NullMeasurableSet {x | g x ≠ 0} (volume.restrict S) :=
    hgm.nullMeasurable (measurableSet_singleton (0:ℝ)).compl
  refine aemeasurable_of_tendsto_metrizable_ae gainFilter
    (f := fun (p : ℝ × ℕ × ℕ) x => {x | g x ≠ 0}.indicator (gainAt a f g p.1 p.2.1 p.2.2) x)
    (fun p => ((gainAt_aemeas hD a p.1 p.2.1 p.2.2).mono_measure hle).indicator₀ hz) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  by_cases hg : g x = 0
  · rw [rateAt_zero ω a hg]
    simp [hg]
  · simp only [indicator_of_mem (show x ∈ {x | g x ≠ 0} from hg)]
    exact gainAt_tendsto hω hs ha (hf x hx) hg

/-- **The mean gain is close to the rate in L¹ where f' does not vanish.** -/
theorem gain_mean_near (hD : Dens f g) (hω : IsTubeDensity ω) (hs : TiltScale) (ha : 0 < a)
    {S : Set ℝ} (hS : MeasurableSet S) (hS1 : S ⊆ Ioc 0 1) (hf : ∀ x ∈ S, 0 < f x)
    {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ (η : ℝ) (T₀ : ℕ), 0 < η ∧ 0 < T₀ ∧ ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ η → ∀ T k : ℕ, T₀ ≤ T → T₀ ≤ k →
      ∫ x in S, {x | g x ≠ 0}.indicator
        (fun x => |gainAt a f g θ T k x - rateAt ω a f g x|) x ≤ ϑ := by
  have hle : volume.restrict S ≤ volume.restrict (Ioc 0 1) := Measure.restrict_mono hS1 le_rfl
  have hgm : AEMeasurable g (volume.restrict S) :=
    (hD.int 0 1).1.aestronglyMeasurable.aemeasurable.mono_measure hle
  have hz : NullMeasurableSet {x | g x ≠ 0} (volume.restrict S) :=
    hgm.nullMeasurable (measurableSet_singleton (0:ℝ)).compl
  have hr := rateAt_aemeas hD hω hs ha hS hS1 hf
  have hfi : Integrable (fun x => f x/a) (volume.restrict S) :=
    (((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1)).mono_set hS1).div_const a
  have h := tendsto_integral_filter_of_dominated_convergence (l := gainFilter)
    (μ := volume.restrict S) (F := fun (p : ℝ × ℕ × ℕ) x => {x | g x ≠ 0}.indicator
      (fun x => |gainAt a f g p.1 p.2.1 p.2.2 x - rateAt ω a f g x|) x) (f := fun _ => 0)
    (fun x => f x/a) (Eventually.of_forall fun p => ?_) ?_ hfi ?_
  · rw [integral_zero] at h
    exact gainFilter_eventually (h.eventually_le_const hϑ)
  · exact ((continuous_abs.measurable.comp_aemeasurable
      (((gainAt_aemeas hD a p.1 p.2.1 p.2.2).mono_measure hle).sub hr)).indicator₀
        hz).aestronglyMeasurable
  · filter_upwards [gainFilter_pos] with p ⟨p1, p2, p3⟩
    filter_upwards [ae_restrict_mem hS] with x hx
    have h1 := gainAt_nonneg hD ha p1 p.2.1 p.2.2 x
    have h2 := gainAt_le hD ha p1 p2 p3 x
    have h3 := rateAt_nonneg (g := g) hω ha (hf x hx)
    have h4 := rateAt_le (g := g) hω ha (hf x hx)
    by_cases hg : g x = 0
    · simp only [indicator_of_notMem (show x ∉ {x | g x ≠ 0} from fun h => h hg), norm_zero]
      linarith
    · simp only [indicator_of_mem (show x ∈ {x | g x ≠ 0} from hg), Real.norm_eq_abs, abs_abs]
      rw [abs_le]; constructor <;> linarith
  · filter_upwards [ae_restrict_mem hS] with x hx
    by_cases hg : g x = 0
    · simp [hg]
    · simp only [indicator_of_mem (show x ∈ {x | g x ≠ 0} from hg)]
      have h1 := ((gainAt_tendsto hω hs ha (hf x hx) hg).sub_const (rateAt ω a f g x)).abs
      simpa using h1

end OracleCount.SharpCount
