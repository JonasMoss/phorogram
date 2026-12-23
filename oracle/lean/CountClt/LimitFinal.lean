module

public import CountClt.LimitNear
public import CountClt.LimitPieces
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic

/-! # One constant for the variance and for the normal limit

The variance of the optimal number of bins, divided by n, has a limit v > 0 that is the same for
all smooth densities and for both extreme counts. So the count, centred at its mean and divided by
√(v n), is normal in the limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot

/-- **The limit of the variance of the number of bins.** One constant v > 0 for all C¹ densities of
the class and both counts. -/
theorem count_clt : ∃ v : ℝ≥0, 0 < v ∧ ∀ f, Sloped f → ContDiff ℝ 1 f → ∀ count, IsExtreme count →
    Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v) :=
  count_clt_near window_near

/-- **The limit of the variance for finitely many smooth pieces.** One constant v > 0 for all these
densities and both counts. -/
theorem count_clt_pieces : ∃ v : ℝ≥0, 0 < v ∧ ∀ f, PieceSmooth f → ∀ count, IsExtreme count →
    Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v) :=
  count_clt_pieces_near window_near

/-- The law of a product with a fixed number. -/
theorem map_prod_dirac {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (a : ℝ) :
    ((P.map Y).prod (Measure.dirac a)).map (fun p : ℝ × ℝ => p.1*p.2) = P.map fun x => Y x*a := by
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop),
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY]
  rfl

/-- Slutsky's theorem for factors that are numbers. The spaces may depend on the index. -/
theorem tendstoInDistribution_mul {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [MeasurableSpace Ω'] {l : Filter ι} {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] (h : TendstoInDistribution X l Z μ ν) {c : ι → ℝ} {b : ℝ}
    (hc : Tendsto c l (𝓝 b)) :
    TendstoInDistribution (fun i x => X i x * c i) l (fun x => Z x * b) μ ν where
  forall_aemeasurable i := (h.forall_aemeasurable i).mul_const _
  aemeasurable_limit := h.aemeasurable_limit.mul_const _
  tendsto := by
    have h1 := (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (h.tendsto.prodMk_nhds ((continuous_diracProba.tendsto b).comp hc))
    have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1
      (f := fun p : ℝ × ℝ => p.1*p.2) (by fun_prop)
    convert! h2 using 2 with i
    · exact Subtype.ext (map_prod_dirac (μ i) (h.forall_aemeasurable i) (c i)).symm
    · exact Subtype.ext (map_prod_dirac ν h.aemeasurable_limit b).symm

/-- If the variance divided by n converges to v > 0, one can take √(v n) in place of the standard
deviation in the normal limit. The last line is the same limit in elementary form. -/
theorem clt_of_limit {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] (hd : H1Density f)
    {count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hc : IsExtreme count) {v : ℝ≥0} (hv : 0 < v)
    (hl : Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v))
    (h1 : TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1)) :
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n)/√(v*n))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) ∧
    ∀ x : ℝ, Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x*√(v*n)}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  have hv' : (0:ℝ) < v := hv
  have h2 : Tendsto (fun n : ℕ => √(Var[count f n; sampleLaw f n]/n/v)) atTop (𝓝 1) := by
    have := (hl.div_const (v:ℝ)).sqrt
    rwa [div_self hv'.ne', Real.sqrt_one] at this
  have main : TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
      (count f n X - ∫ Y, count f n Y ∂sampleLaw f n)/√(v*n))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) := by
    refine (tendstoInDistribution_mul h1 h2).congr (fun n => ?_) (ae_of_all _ fun x => mul_one x)
    rcases (variance_nonneg (count f n) (sampleLaw f n)).eq_or_lt with h0 | h0
    · filter_upwards [ae_eq_integral_of_variance_eq_zero (hc.memLp hd n) h0.symm] with X hX
      rw [hX]; simp
    · refine ae_of_all _ fun X => ?_
      dsimp only
      have h3 : 0 < √(Var[count f n; sampleLaw f n]) := Real.sqrt_pos.mpr h0
      rw [div_div, mul_comm (n:ℝ), Real.sqrt_div h0.le, div_mul_div_cancel₀ h3.ne']
  refine ⟨main, cdf_of_tendsto ?_ main⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  positivity

instance {f : ℝ → ℝ} [h : Fact (PieceSmooth f)] : Fact (Kinked f) := ⟨h.out.kinked⟩

/-- **The normal limit with one constant.** There is one number v > 0 such that for every density
with finitely many smooth pieces, and for the least and the greatest optimal number of bins, the
variance divided by n converges to v, and the count, centred at its mean and divided by √(v n),
converges in distribution to the standard normal law. The last line is the same limit in elementary
form. -/
theorem count_clt_normal : ∃ v : ℝ≥0, 0 < v ∧ ∀ (f : ℝ → ℝ) [Fact (PieceSmooth f)],
    ∀ count, IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v) ∧
      TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
          (count f n X - ∫ Y, count f n Y ∂sampleLaw f n)/√(v*n))
        atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
        (∫ Y, count f n Y ∂sampleLaw f n) + x*√(v*n)}) atTop
        (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  obtain ⟨v, hv, hlim⟩ := count_clt_pieces
  refine ⟨v, hv, fun f hF count hc => ?_⟩
  have hf := hF.out
  have hl := hlim f hf count hc
  have := hf.kinked.h1.prob
  exact ⟨hl, clt_of_limit hf.kinked.h1 hc hv hl (count_normal_kinked (f := f) hc).2⟩

end OracleCount.CLT
