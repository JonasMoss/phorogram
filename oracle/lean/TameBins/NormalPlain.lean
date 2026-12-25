module

public import TameBins.ArmPlainMain
public import TameBins.RestAll
public import TameBins.ExampleFlats
public import TameBins.ExampleSlope
import Mathlib.Tactic

/-!
# The normal limit for each density without critical ends

`normalLimit_plain` is the conclusion of `NormalLimit` for one density in the class whose curved ends
are not critical. It has no other hypothesis, and the constant `v` is the same for all densities.
`classic_plain` is the case without flat intervals: both counts have the limit `N(0, v)`.
`HasNormalLimit.of_flat` is the case of a step function: the least count has the limit 0, and the
greatest count a sum of Rayleigh variables.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins
open Rest (End CurvedEnd)
open OracleCount.CLT (winLo winHi)

variable {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ≥0}

/-- The conclusion of `NormalLimit` for one density. -/
def HasNormalLimit (v : ℝ≥0) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J →
    ConvergesTo f (centred (least f D) f) (gaussianReal 0 (v * (slopeMass f).toNNReal)) ∧
    ConvergesTo f (centred (greatest f D) f)
      ((limitLaw (v * (slopeMass f).toNNReal) K).map fun z =>
        z.1 + ∑ k, √((law f).real (J k)) * (z.2 k - √(Real.pi / 2)))

/-- No end is critical: there is no pole and no tail with an order of exactly 1. -/
def NoCritical (f : ℝ → ℝ) : Prop := ∀ e : End, CurvedEnd f e → ¬ Zone.Critical f e

/-- The rest is small, for one density without critical ends. -/
theorem restSmall_plain (hf : Shape f) (hD : IsDomain f D) (hc : NoCritical f) {K : ℕ}
    {J : Fin K → Set ℝ} (hJ : Flats f J) : RestSmallFor (fun _ X => least f D X) winLo f J ∧
      RestSmallFor (fun _ X => greatest f D X) winHi f J := by
  have hd := hf.density
  have hF := Rest.flatClose_of_compare FlatPiece.flat_compare f D hf hD K J hJ
  have hA (e) (he : CurvedEnd f e) (δ : ℝ) (hδ : 0 < δ) :=
    Zone.armSmall_of_not_critical hf hD he (hc e he) hδ
  constructor
  · exact Rest.restFor hf hJ (.inl rfl)
      (fun n hn => (Rest.exists_cores hd hD hn).mono fun X h => h.1)
      (fun n => measurable_from_nat.comp_aemeasurable (aemeasurable_least hd hD n))
      (fun e he δ hδ => (hA e he δ hδ).1)
      (fun a b u w h1 h2 h3 h4 δ hδ =>
        (Rest.windowClose f D hd hD a b u w h1 h2 h3 h4 δ hδ).mono fun n h => h.1)
      fun k δ hδ => (hF k δ hδ).mono fun n h => h.1
  · exact Rest.restFor hf hJ (.inr rfl)
      (fun n hn => (Rest.exists_cores hd hD hn).mono fun X h => h.2)
      (fun n => measurable_from_nat.comp_aemeasurable (aemeasurable_greatest hd hD n))
      (fun e he δ hδ => (hA e he δ hδ).2)
      (fun a b u w h1 h2 h3 h4 δ hδ =>
        (Rest.windowClose f D hd hD a b u w h1 h2 h3 h4 δ hδ).mono fun n h => h.2)
      fun k δ hδ => (hF k δ hδ).mono fun n h => h.2

/-- The proof of `normalLimit_of_parts`, for one density. -/
theorem hasNormalLimit_of_rest (hW : WindowNormal v) (hf : Density f) (hD : IsDomain f D)
    (hR : ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J →
      RestSmallFor (fun _ X => least f D X) winLo f J ∧
      RestSmallFor (fun _ X => greatest f D X) winHi f J) : HasNormalLimit v f D := by
  intro K J hJ
  obtain ⟨r1, r2⟩ := hR K J hJ
  have hcast : Measurable fun k : ℕ => (k : ℝ) := measurable_of_countable _
  constructor
  · have h1 := count_lim (count := fun _ X => least f D X) hf hW (Or.inl rfl)
      (fun n => hcast.comp_aemeasurable (aemeasurable_least hf hD n))
      (fun n => (bounded_count hf hD n).mono fun X hX => hX.1) hJ.flat
      (by simp [integrable_dirac]) (flat_least hf hJ.flat) r1
    rw [plus, Measure.conv_dirac_zero] at h1
    exact converges_of_lim h1 hf (gauss_sq _).1
  · obtain ⟨p1, p2, p3⟩ := ray_sum (fun k => √((law f).real (J k))) (√(Real.pi / 2))
    have hp := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun k => rayleigh.map
      fun z => √((law f).real (J k)) * (z - √(Real.pi / 2)))
      (f := fun z : Fin K → ℝ => ∑ k, z k) (by fun_prop)).mpr p1
    have h0 := (FlatPiece.flat_limit f hf K J hJ.flat (flats_disjoint hJ)).lim hf fun n =>
      memLp_finsetSum _ fun k _ => (cen_facts hf ((hJ.flat k).facts hf (Or.inr rfl)) n).1
    have h1 := count_lim (count := fun _ X => greatest f D X) hf hW (Or.inr rfl)
      (fun n => hcast.comp_aemeasurable (aemeasurable_greatest hf hD n))
      (fun n => (bounded_count hf hD n).mono fun X hX => hX.2) hJ.flat p2 h0 r2
    have h2 := converges_of_lim h1 hf (plus_sq p2 _).1
    rwa [p3] at h2

/-- **The normal limit** for every density in the class without critical ends. -/
theorem normalLimit_plain : ∃ v : ℝ≥0, 0 < v ∧ ∀ f D, Shape f → IsDomain f D → NoCritical f →
    HasNormalLimit v f D := by
  obtain ⟨v, hv, hW⟩ := Normal.window_normal
  exact ⟨v, hv, fun f D hf hD hc => hasNormalLimit_of_rest hW hf.density hD fun K J hJ =>
    restSmall_plain hf hD hc hJ⟩

/-! ## Without flat intervals -/

/-- The least and the greatest count both have the limit `N(0, v)`. -/
def ClassicLimit (v : ℝ≥0) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ConvergesTo f (centred (least f D) f) (gaussianReal 0 v) ∧
    ConvergesTo f (centred (greatest f D) f) (gaussianReal 0 v)

/-- Without flat intervals `f'(X) ≠ 0` almost surely. -/
theorem slopeMass_eq_one (hf : Shape f) (h : ∀ S, ¬ IsFlat f S) : slopeMass f = 1 := by
  have := hf.density.prob
  obtain ⟨Z, hZ⟩ := hf.pieces
  have key : ∀ x ∉ Z, f x ≠ 0 → deriv f x ≠ 0 := by
    intro x hx h0
    obtain ⟨a, b, hab, h'⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
    rcases hZ a b (hab.1.trans hab.2) (fun y hy hy' => h' hy' hy) with h1 | ⟨c, hc, h1⟩ | h1
    · exact (h0 (h1 x hab)).elim
    · exact (h _ (isFlat_Ioo (hab.1.trans hab.2) hc h1)).elim
    · exact h1.slope x hab
  have h1 : ∀ᵐ x ∂law f, x ∈ {x | deriv f x ≠ 0} := by
    rw [law, ae_withDensity_iff hf.density.meas.ennreal_ofReal]
    filter_upwards [compl_mem_ae_iff.2 (Z.finite_toSet.measure_zero volume)] with x hx h0
    exact key x (by simpa using hx) fun h2 => h0 (by simp [h2])
  exact (measureReal_congr (eventuallyEqSet_univ.2 h1)).trans probReal_univ

theorem limitLaw_zero (s : ℝ≥0) (g : ℝ × (Fin 0 → ℝ) → ℝ) (hg : ∀ z, g z = z.1) :
    (limitLaw s 0).map g = gaussianReal 0 s := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => rayleigh) := ⟨by simp⟩
  rw [show g = Prod.fst from funext hg, limitLaw, Measure.map_fst_prod, measure_univ, one_smul]

theorem HasNormalLimit.classic (h : HasNormalLimit v f D) (hf : Shape f)
    (h0 : Flats f (fun k : Fin 0 => k.elim0)) : ClassicLimit v f D := by
  have h1 : slopeMass f = 1 := slopeMass_eq_one hf fun S hS =>
    (h0.all S hS).exists.elim fun k _ => k.elim0
  have h2 := h 0 _ h0
  rw [h1, Real.toNNReal_one, mul_one, limitLaw_zero _ _ fun z => by simp] at h2
  exact h2

/-! ## Step functions -/

/-- If `f'(X) = 0` almost surely, then the normal part is 0. -/
theorem HasNormalLimit.of_flat (h : HasNormalLimit v f D) (h0 : slopeMass f = 0) {K : ℕ}
    {J : Fin K → Set ℝ} (hJ : Flats f J) :
    ConvergesTo f (centred (least f D) f) (Measure.dirac 0) ∧
    ConvergesTo f (centred (greatest f D) f) ((Measure.pi fun _ : Fin K => rayleigh).map fun z =>
      ∑ k, √((law f).real (J k)) * (z k - √(Real.pi / 2))) := by
  have h2 := h K J hJ
  have : SFinite (Measure.pi fun _ : Fin K => rayleigh) := inferInstance
  rw [h0, Real.toNNReal_zero, mul_zero, limitLaw, gaussianReal_zero_var, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  simpa [Function.comp_def] using h2

end TameBins
