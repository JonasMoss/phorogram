module
public import Penalised.FastKmtInterval
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! Transport the empirical KMT approximation onto an already specified
Gaussian bridge. Only the sample and envelope need disintegration. In
particular the Gaussian path may be computed from a Wiener motion that
will subsequently undergo other measurable transformations. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanTransport
open MeasureTheory ProbabilityTheory Filter Topology Set Real HaarRisk GeneralPilot

variable {Ω Ξ I Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}

theorem extend [MeasurableSpace I] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → I} {U : Ω → Y} {B : Ξ → I}
    (hx : Measurable X) (hu : Measurable U) (hb : Measurable B)
    (hl : ν.map B = μ.map X) :
    ∃ P : Measure (Ξ × Y), IsProbabilityMeasure P ∧ MeasurePreserving Prod.fst P ν ∧
      MeasurePreserving (fun p => (B p.1,p.2)) P (μ.map (fun ω => (X ω,U ω))) := by
  let K := condDistrib U X μ
  let P := ν ⊗ₘ (K.comap B hb)
  refine ⟨P,inferInstance,⟨measurable_fst,Measure.fst_compProd ..⟩,
    ⟨(hb.comp measurable_fst).prodMk measurable_snd,?_⟩⟩
  rw [← compProd_map_condDistrib hx.aemeasurable hu.aemeasurable,← hl]
  ext s hs
  have hm : Measurable (fun p : Ξ × Y => (B p.1,p.2)) :=
    (hb.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
      Measure.compProd_apply hs,lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hb]
  rfl

theorem centered_law {Z : I → Ω → ℝ} {B : I → Ξ → ℝ}
    (hz : IsGaussianProcess Z μ) (hb : IsGaussianProcess B ν)
    (hzm : ∀ i, Measurable (Z i)) (hbm : ∀ i, Measurable (B i))
    (hz0 : ∀ i, ∫ ω, Z i ω ∂μ = 0) (hb0 : ∀ i, ∫ ω, B i ω ∂ν = 0)
    (hc : ∀ i j, cov[B i,B j; ν] = cov[Z i,Z j; μ]) :
    ν.map (fun ω i => B i ω) = μ.map (fun ω i => Z i ω) := by
  have := hz.isProbabilityMeasure
  let k := fun i j => cov[Z i,Z j; μ]
  have hk (J : Finset I) : (Matrix.of fun i j : J => k i.val j.val).PosSemidef :=
    posSemidef_covariance (Z := fun i : J => Z i.val)
      (fun _ => (hz.hasGaussianLaw_eval _).memLp_two)
  exact (gaussianLaw_unique (k := k) hk hb hbm hb0 hc).trans
    (gaussianLaw_unique (k := k) hk hz hzm hz0 (fun _ _ => rfl)).symm

variable {τ : ℝ} {J : ℝ → ℝ} {n : ℕ}

theorem left_meas (t : ℝ) : Measurable (fun u : Fin n → ℝ => leftCDF u t) := by
  unfold leftCDF
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

/-- Passing to all physical times without requiring the time change
to be strictly increasing. -/
theorem all_times (hj : ContinuousOn J (Icc 0 τ)) (hm : MonotoneOn J (Icc 0 τ))
    (U : Fin n → ℝ) {B : ℝ → ℝ} (hb : ContinuousOn B (Icc 0 τ)) (a c d : ℝ)
    (hr : ∀ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) τ →
      |a*(leftCDF U (J q)-J q)-c*B q| ≤ d) (t : ℝ) (ht : t ∈ Icc 0 τ) :
    |a*(leftCDF U (J t)-J t)-c*B t| ≤ d := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simpa only [Rat.cast_zero] using hr 0 (by simpa only [Rat.cast_zero] using ht)
  have hI : ∀ᶠ s in 𝓝[<] t, s ∈ Icc (0:ℝ) τ := by
    filter_upwards [Ioo_mem_nhdsLT h] with s hs using ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hj' := (hj t ht).tendsto.mono_left (nhdsWithin_le_iff.mpr hI)
  have hb' := (hb t ht).tendsto.mono_left (nhdsWithin_le_iff.mpr hI)
  have hi (i : Fin n) : ∀ᶠ s in 𝓝[<] t, U i < J s ↔ U i < J t := by
    by_cases hi : U i < J t
    · filter_upwards [hj'.eventually (lt_mem_nhds hi)] with s hs using iff_of_true hs hi
    filter_upwards [hI,self_mem_nhdsWithin] with s hs hst
    exact iff_of_false (fun hx => hi (hx.trans_le (hm hs ht (le_of_lt hst)))) hi
  have hf : ∃ᶠ s in 𝓝[<] t, ∃ q : ℚ, (q:ℝ) = s := by
    rw [frequently_iff]
    intro V hV
    obtain ⟨l,hl,hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).mp hV
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
    exact ⟨q,hs ⟨hq,hq'⟩,q,rfl⟩
  have hlim := (((tendsto_const_nhds (x := leftCDF U (J t))).sub hj').const_mul a |>.sub
      (hb'.const_mul c)).abs
  apply le_of_tendsto_of_frequently hlim
  refine (hf.and_eventually (hI.and (eventually_all.mpr hi))).mono ?_
  rintro _ ⟨⟨q,rfl⟩,hq,he⟩
  simpa only [leftCDF,he] using hr q hq


/-- The marginal law needed before the mesh exchange. All paths are
read only at times in the given tile. -/
structure Bridge (ν : Measure Ξ) (J : ℝ → ℝ) (τ : ℝ) (B : ℝ → Ξ → ℝ) : Prop where
  gaussian : IsGaussianProcess (fun t : Icc (0:ℝ) τ => B t) ν
  measurable : ∀ t ∈ Icc 0 τ, Measurable (B t)
  centered : ∀ t ∈ Icc 0 τ, ∫ ω, B t ω ∂ν = 0
  covariance : ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ,
    cov[B t,B s; ν] = min (J t) (J s) - J t * J s

/-- Conditional sample from a prescribed time-changed bridge. The
returned probability measure retains every ambient coordinate, including
any additional variables on Ξ. The deviation is in count units. -/
theorem kmt [IsProbabilityMeasure ν] {B : ℝ → Ξ → ℝ} {C c : ℝ}
    (hk : UniformKMT C c) (hn : 0 < n)
    (hr : MapsTo J (Icc 0 τ) (Icc 0 1)) (hj : ContinuousOn J (Icc 0 τ))
    (hm : MonotoneOn J (Icc 0 τ)) {B₀ : ℝ → Ξ → ℝ} (hb : Bridge ν J τ B₀)
    (hbm : ∀ t ∈ Icc 0 τ, Measurable (B t))
    (hbc : ∀ᵐ ω ∂ν, ContinuousOn (fun t => B t ω) (Icc 0 τ))
    (hlaw : ν.map (fun ω (t : Icc (0:ℝ) τ) => B t ω) =
            ν.map (fun ω (t : Icc (0:ℝ) τ) => B₀ t ω)) :
    ∃ P : Measure (Ξ × (Fin n → ℝ) × ℝ), IsProbabilityMeasure P ∧
      MeasurePreserving Prod.fst P ν ∧
      MeasurePreserving (fun p => p.2.1) P (iidLaw uniformTime n) ∧
      (∀ᵐ p ∂P, ∀ t ∈ Icc (0:ℝ) τ,
        |(n:ℝ)*(leftCDF p.2.1 (J t)-J t) - √(n:ℝ)*B t p.1| ≤ p.2.2) ∧
      ∀ x : ℝ, 0 ≤ x →
        P.real {p | C * log n + x < p.2.2} ≤ C * exp (-c*x) := by
  obtain ⟨Ω,m,μ,hμ,U,Z,D,hU,hZ,hD,_,hd,ht⟩ := hk n hn
  let T := Icc (0:ℝ) τ
  let X := fun ω (t : T) => Z (J t) ω
  let Y := fun ω (t : T) => B t ω
  let A := fun ω => (U ω,D ω)
  have hx : Measurable X := Measurable.of_eval fun _ => hZ.measurable _
  have hy : Measurable Y := Measurable.of_eval fun t => hbm _ t.property
  have ha : Measurable A := hU.measurable.prodMk hD
  have hl : ν.map Y = μ.map X :=
    hlaw.trans (centered_law (hZ.gaussian.comp_right fun t : T => J t) hb.gaussian
      (fun _ => hZ.measurable _) (fun t => hb.measurable _ t.property)
      (fun t => hZ.centered _ (hr t.property)) (fun t => hb.centered _ t.property)
      (fun t s => (hb.covariance _ t.property _ s.property).trans
        (hZ.cov _ (hr t.property) _ (hr s.property)).symm))
  obtain ⟨P,hP,hfst,hpair⟩ := extend hx ha hy hl
  let Q := fun ω => (X ω,A ω)
  have hq : Measurable Q := hx.prodMk ha
  have hsnd : MeasurePreserving Prod.snd P (μ.map A) := by
    refine ⟨measurable_snd,?_⟩
    have he := congrArg (Measure.map Prod.snd) hpair.map_eq
    rw [Measure.map_map measurable_snd hpair.measurable,Measure.map_map measurable_snd hq] at he
    exact he
  have hs : MeasurePreserving (fun p => p.2.1) P (iidLaw uniformTime n) := by
    refine ⟨measurable_snd.fst,?_⟩
    change P.map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd,hsnd.map_eq,
        Measure.map_map measurable_fst ha]
    exact hU.map_eq
  refine ⟨P,hP,hfst,hs,?_,?_⟩
  · have hrat (q : ℚ) : ∀ᵐ p ∂P, (q:ℝ) ∈ T →
        |(n:ℝ)*(leftCDF p.2.1 (J q)-J q) - √(n:ℝ)*B q p.1| ≤ p.2.2 := by
      by_cases hu : (q:ℝ) ∈ T
      · let t : T := ⟨q,hu⟩
        let S : Set ((T → ℝ) × (Fin n → ℝ) × ℝ) :=
          {z | (|(n:ℝ)*(leftCDF z.2.1 (J q)-J q)-√(n:ℝ)*z.1 t| ≤ z.2.2)}
        have hmS : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp
          (((((left_meas _).comp measurable_snd.fst).sub_const _).const_mul _).sub
          (((measurable_pi_apply t).comp measurable_fst).const_mul _))) measurable_snd.snd
        have hh : ∀ᵐ z ∂μ.map Q, z ∈ S := (ae_map_iff hq.aemeasurable hmS).mpr
          (hd.mono fun _ hw => hw _ (hr hu))
        exact (hpair.quasiMeasurePreserving.ae hh).mono fun _ hz _ => hz
      exact ae_of_all _ fun _ h => (hu h).elim
    filter_upwards [ae_all_iff.mpr hrat,hfst.quasiMeasurePreserving.ae hbc]
      with p hp hc using all_times hj hm _ hc _ _ _ hp
  intro x hx'
  have hd' : MeasurePreserving (fun p => p.2.2) P (μ.map D) := by
    refine ⟨measurable_snd.snd,?_⟩
    change P.map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd,hsnd.map_eq,
        Measure.map_map measurable_snd ha]
    rfl
  have hD' : MeasurePreserving D μ (μ.map D) := ⟨hD,rfl⟩
  have e := (hd'.measureReal_preimage (measurableSet_Ioi (a := C*log n+x)).nullMeasurableSet).trans
    (hD'.measureReal_preimage measurableSet_Ioi.nullMeasurableSet).symm
  exact e.trans_le (ht x hx')

end OracleCount.Penalised.Extreme.Fast.ScanTransport
