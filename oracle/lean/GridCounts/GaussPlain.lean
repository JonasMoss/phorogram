module
public import GridCounts.GaussReflected
import Mathlib.Tactic

/-! # The unscaled comparison for broader bandwidths

For oracle/notes/ratio-one-general.md §5, (5.2) and Theorem 3.
Here the reference problem keeps the pilot slope. Ordinary uniform
consistency on the interior suffices, even where f' vanishes.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0}
  {G b : ℕ → ℝ} {ζ R ε : ℝ}

/-- Theorem 3 uses the ordinary slope error instead of the grid-scaled error. -/
theorem reflected_plain_tv (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hlog : Tendsto (fun n => b n * log (n:ℝ)) atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hg : SampleRegime cubeTime G) (hz : 0 < ζ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 4/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ {x : ℝ} {χ : ℝ → ℝ}, x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ →
          let T := cubeTime n
          let Λ := G n/T
          let s := cutSlope χ (b n) x X
          ∀ {k : ℕ} {l r : ℝ} {t : Fin (k+1) → Icc l r} {P : Measure (WindowPath l r)},
            IsProbabilityMeasure P → WindowGaussian f l r T P → WindowGrid T Λ x R t →
            ∀ E, MeasurableSet E →
              |P.real (driftPath f T x s t ⁻¹' E) - (latticeLaw k f x Λ).real E| ≤ ε := by
  have hp' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t := fun t ht => (hp t ht).le
  have hf' := smooth_h1_density hf hp'
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hf.continuousOn
  obtain ⟨D,hD⟩ := visit_density_slope hf
  obtain ⟨η,hη,hsmall⟩ := gauss_tolerance hg (f a) D L hR one_pos he
  obtain ⟨_,_,hs⟩ := kernel_uniform_slope hf hp' hb hnb
  have htail : Tendsto (fun n : ℕ => 1/(n:ℝ)^10) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [hsmall,hs hz (half_pos hη),reflected_cutoff_error hz hb hlog hnb,
    htail.eventually (gt_mem_nhds (half_pos hη))] with n hn hsl hcut ht
  obtain ⟨U,hm,hw,hs'⟩ := hsl
  obtain ⟨Z,hmZ,hz0,hZ⟩ := step_support f n
  refine ⟨U ∪ Z,hm.union hmZ,(measureReal_union_le _ _).trans ?_,?_⟩
  · rwa [hz0,add_zero]
  intro X hX x χ hx hc T Λ s k l r t P hP hpath hgrid E hE
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hz.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hz)⟩
  have hlow : ∀ y ∈ Icc (0:ℝ) 1, f a ≤ f y := fun _ hy => hmin hy
  refine (hpath.grid_tv hf' (hp a ha) hlow hD hl hx' hR hgrid s hE).trans (hn.1 _ ?_)
  have hu := (hs' X (fun h => hX (.inl h))).2 x hx
  have hv := hcut hx hc X (hZ X (fun h => hX (.inr h)))
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ _ _).trans ((add_le_add (hv.trans (le_of_lt ht)) hu).trans_eq
    (add_halves η))

end OracleCount.GridCone
