module
public import GridCounts.PriceWeighted
public import GridCounts.PriceWeightedFlags
public import GridCounts.LLNReflected
public import GridCounts.LongCover
import Mathlib.Tactic

/-! # Joint probability bound for the two priced comparisons

For oracle/notes/ratio-one-general.md §5, Steps 3b and 4. Add the
oracle and reflected slope tolerances before applying the price flags.
This makes one set of windows and one joint exceptional event suffice
for both targets and both signs of the price.
-/

open Real Set MeasureTheory Filter
open scoped Topology NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} {b G : ℕ → ℝ} {L : ℝ≥0} {R ζ₀ h τ ε η : ℝ}

private theorem oracle_price_slopes {n : ℕ} {Λ D ω : ℝ}
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hf : BoundedSlope 0 1 D f) (v : CountWindow (cubeTime n) Λ R)
    (hx : v.x ∈ Ioo (0:ℝ) 1) (hω : 0 ≤ ω) (hL : L*(R/cubeTime n) ≤ ω) :
    let q := stepLine f v.x (deriv f v.x)
    BoundedSlope v.l v.r D f ∧ BoundedSlope v.l v.r D q ∧ BoundedSlope v.l v.r ω (f-q) := by
  have h := hf.restrict v.grid.left v.grid.right
  refine ⟨h,step_line_slopes f h (hf.bound _ hx) hω ?_⟩
  intro y hy
  have hy' : y ∈ Ioo (0:ℝ) 1 := Ioo_subset_Ioo v.grid.left v.grid.right hy
  have he := hl.dist_le_mul y (Ioo_subset_Icc_self hy') v.x (Ioo_subset_Icc_self hx)
  rw [Real.dist_eq,Real.dist_eq,derivWithin_of_mem_nhds (Icc_mem_nhds hy'.1 hy'.2),
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),abs_sub_comm y] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (v.near y (Ioo_subset_Ico_self hy))
    L.coe_nonneg).trans hL)

variable [IsProbabilityMeasure (densLaw f)]

/-- For any positive tolerances, jointly control the scaled error of the
price comparison, the total flagged counts and the centered sums. -/
theorem price_weighted_good (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : LLNGrid G) (hR : 0 < R) (hh : 0 < h)
    (hτ : 0 < τ) (hε : 0 < ε) (hη : 0 < η) (hz₀ : 0 < ζ₀) :
    ∃ ζ ∈ Ioc 0 ζ₀, ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ n in atTop,
      ∀ {ι : Type} [Fintype ι] (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R),
      (Fintype.card ι : ℝ) ≤ cubeTime n →
      (∀ i j, i ≠ j → 1/cubeTime n ≤ |(w i).x-(w j).x|) →
      (∀ i, (w i).x ∈ Icc ζ (1-ζ)) → (∀ i, ζ ≤ (w i).l ∧ (w i).r ≤ 1-ζ) →
      Nonempty (CountExperiment f n C A w) ∧
      ∀ (a : CountExperiment f n C A w) (χ : ι → ℝ → ℝ),
        (∀ i, LocalCutoff ζ (w i).x (χ i)) →
        ∃ E : ι → Set ((Fin n → ℝ) × (∀ j, (w j).Path)),
        ∃ D ≥ (0:ℝ), ∃ H > (0:ℝ), ∃ ω ≥ (0:ℝ),
        ∃ bad, a.law.real bad ≤ η ∧ ∀ z ∉ bad,
          a.PriceGood D H ω h τ ε E (fun _ => f) (fun i _ => deriv f (w i).x) z ∧
          a.PriceGood D H ω h τ ε E (kernelPilot (b n))
            (fun i => cutSlope (χ i) (b n) (w i).x) z := by
  have hη' : 0 < η/12 := by positivity
  obtain ⟨F,hF⟩ := visit_density_slope hf
  obtain ⟨ζ,hz,C,hC,A,hA,hlln⟩ := price_weighted_lln hf hp hg hb.bandwidth.1
    hb.log_small hb.bandwidth.2 hR hF.nonneg hh.le hε hη' hz₀
  obtain ⟨M,hM,hr⟩ := lln_reflected_slopes hf hp hb.bandwidth.1
    hb.log_small hb.bandwidth.2 hR
  obtain ⟨P,hP,Q,hQ,hpilot⟩ := step_pilot_slopes hf (fun u hu => (hp u hu).le) hl hb hz.1 hR
  let D := max F (max M P)
  have hfD : F ≤ D := le_max_left _ _
  have hmD : M ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hpD : P ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hD := hF.nonneg.trans hfD
  let ω := fun n => stepOmega Q n + (L:ℝ)*(R/cubeTime n)
  have hω (n) : 0 ≤ ω n := add_nonneg (stepOmega_nonneg hQ n) (by unfold cubeTime; positivity)
  have hlim : Tendsto (fun n => G n/cubeTime n * ω n) atTop (𝓝 0) := by
    have ho := log_grid_limit (by norm_num : (1:ℝ) ≤ 11/10) hg.fine hg.rate
    convert (hg.omega_limit hQ).add (ho.const_mul ((L:ℝ)*R)) using 1
    · ext n
      unfold ω
      ring
    · simp
  obtain ⟨δ,hδ,hcounts⟩ := price_weighted_flags hf hp hg hC A hR hh hD hε hη'
  obtain ⟨H,hH,hflags⟩ := lln_price_flags hf hp hg hR hC A hD hh.le (.of_forall hω) hlim
  refine ⟨ζ,hz,C,hC,A,hA,?_⟩
  have h8 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 8
  filter_upwards [hlln,hr ζ 1 hz.1 one_pos,
    lln_fixed_slopes (D := D) hf.continuousOn hR hz.1 one_pos,hpilot,
    hcounts,hflags δ τ hδ hτ,h8.eventually_le_const hη',hg.regime.root]
    with n hlln' hr' hs' hpilot' hcounts' hflags' h8' ht
  intro ι _ w hc hsep hx hw
  obtain ⟨ha,hcen⟩ := hlln' w hc hsep hx
  refine ⟨ha,?_⟩
  intro a χ hχ
  obtain ⟨_,U,hU,hμ,hpil⟩ := hpilot'
  have hu : a.law.real (Prod.fst ⁻¹' U) ≤ η/12 := by
    rw [← map_measureReal_apply measurable_fst hU,a.sample.map_eq]
    exact hμ.trans h8'
  have hi (i) : (w i).x ∈ Ioo (0:ℝ) 1 :=
    ⟨hz.1.trans_le (hx i).1,(hx i).2.trans_lt (sub_lt_self _ hz.1)⟩
  have hd (i) := hF.bound _ (hi i)
  obtain ⟨E,hE,hδ',hctrl⟩ := hflags' a
  obtain ⟨hfit,hgauss⟩ := hcounts' a hc hE hδ'
  have hfixed := hs' w hx (fun i => deriv f (w i).x) (fun i => (hd i).trans hfD)
  have href := hr' w hx χ hχ
  have href' : LLNSlopes f n R ζ D 1 w (fun i => cutSlope (χ i) (b n) (w i).x) := by
    refine ⟨href.meas,?_,href.pair⟩
    intro i
    obtain ⟨V,hm,hv,hs⟩ := href.small i
    exact ⟨V,hm,hv,fun X hX => (hs X hX).trans hmD⟩
  have hor := a.price_failure (g := fun _ => f) hh hu hctrl
    (fun _ _ i => oracle_price_slopes hl (hF.weaken hfD) (w i) (hi i) (hω n)
      (le_add_of_nonneg_left (stepOmega_nonneg hQ n))) hfit (hgauss hfixed)
    (fun β hβ => (hcen a (fun _ => β) (fun _ => hβ)).1 _ hd)
  have hpr := a.price_failure (g := kernelPilot (b n)) hh hu hctrl
    (fun z hz' i => by
      obtain ⟨hg',hq,hd'⟩ := hpil z.1 hz' (hx i) (hχ i) (hw i).1
        ((w i).grid.length_bound (w i).pos).1.le (hw i).2 (w i).grid.lower (w i).grid.upper
      exact ⟨hg'.weaken hpD,hq.weaken hpD,hd'.weaken (le_add_of_nonneg_right (by positivity))⟩)
    hfit (hgauss href') (fun β hβ => (hcen a (fun _ => β) (fun _ => hβ)).2 χ hχ)
  refine ⟨E,D,hD,H,hH,ω n,hω n,_,(measureReal_union_le _ _).trans
    ((add_le_add hor hpr).trans_eq (by ring)),?_⟩
  intro z hz'
  exact ⟨by_contra fun h => hz' (.inl h),by_contra fun h => hz' (.inr h)⟩

end OracleCount.GridCone
