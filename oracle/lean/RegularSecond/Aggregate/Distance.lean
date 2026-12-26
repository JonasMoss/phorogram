module

public import RegularSecond.Aggregate.Line
public import RegularSecond.Shared.Loss

/-! # Bridge from weighted distances to the empirical cross term -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

/-- The last sum is independent of H. The remaining term, divided by total
weight, is the criterion used by the numerical selector. -/
theorem distance_sum {ι : Type} (s : Finset ι) (w : ι → ℝ) (p : ι → ℝ → ℝ)
    {H : ℝ → ℝ} (hH : MemLp H 2 volume) (hp : ∀ i ∈ s, MemLp (p i) 2 volume) :
    (∑ i ∈ s, w i * ∫ x, (H x - p i x)^2) =
      (∑ i ∈ s, w i) * (∫ x, H x ^ 2) -
      2 * (∫ x, H x * ∑ i ∈ s, w i * p i x) +
      ∑ i ∈ s, w i * ∫ x, p i x ^ 2 := by
  have hi (i) (h : i ∈ s) : Integrable (fun x => H x * (w i * p i x)) :=
    hH.integrable_mul ((hp i h).const_mul _)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hi, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i h => ?_
  have hab : Integrable (fun x => H x * p i x) := hH.integrable_mul (hp i h)
  have e : (fun x => (H x - p i x)^2) =
      fun x => H x ^ 2 - 2 * (H x * p i x) + p i x ^ 2 := by funext x; ring
  have e' : (fun x => H x * (w i * p i x)) =
      fun x => w i * (H x * p i x) := by funext x; ring
  have hs : Integrable (fun x => H x ^ 2 - 2 * (H x * p i x)) :=
    hH.integrable_sq.sub (hab.const_mul 2)
  rw [e, integral_add hs (hp i h).integrable_sq,
    integral_sub hH.integrable_sq (hab.const_mul 2), integral_const_mul, e', integral_const_mul]
  ring

theorem pilot_memLp {Ω : Set ℝ} {δ : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : SplineKernel Ω δ k) {n : ℕ} {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Ω) :
    MemLp (linePilot k X) 2 volume := by
  change MemLp (fun x => (∑ i, k x (X i)) / (n : ℝ)) 2 volume
  simp only [div_eq_mul_inv]
  exact (memLp_finsetSum _ fun i _ => (hk.spline _ (hx i)).sq).mul_const _

variable {ι : Type}

/-- The numerical objective with the common softmax denominator cleared. -/
def crossScore (s : Finset ι) (K : Kernels ι) : Score := fun n m X =>
  let H := hist (1 / m) 0 X
  let w := fun i => cvWeight (K i n) X
  (∑ i ∈ s, w i) * (∫ x, H x ^ 2) -
    2 * ∫ x, H x * ∑ i ∈ s, w i * linePilot (K i n) X x

theorem cross_order {s : Finset ι} {K : Kernels ι} {n m l : ℕ} {Ω : Set ℝ}
    {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Ω)
    (hk : ∀ i ∈ s, ∃ δ, SplineKernel Ω δ (K i n)) (hm : 0 < m) (hl : 0 < l) :
    empiricalLine s K n m X < empiricalLine s K n l X ↔
      crossScore s K n m X < crossScore s K n l X := by
  let w := fun i => cvWeight (K i n) X
  let p := fun i => linePilot (K i n) X
  have hp (i) (hi : i ∈ s) : MemLp (p i) 2 volume :=
    pilot_memLp (hk i hi).choose_spec hx
  have he (j : ℕ) (hj : 0 < j) : empiricalLine s K n j X =
      crossScore s K n j X + ∑ i ∈ s, w i * ∫ x, p i x ^ 2 :=
    distance_sum s w p (memLp_hist (h := 1 / j) (a := 0) (by positivity) X) hp
  rw [he m hm, he l hl, add_lt_add_iff_right]

theorem cross_exact {Ω : Set ℝ} {f f' : ℝ → ℝ} (hf : LineH1 Ω f f')
    {s : Finset ι} {K : Kernels ι}
    (hk : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      SplineKernel Ω (c * (n:ℝ) ^ (-(1/4) : ℝ)) (K i n))
    (h : Exact f (empiricalLine s K)) : Exact f (crossScore s K) := by
  let μ := volume.withDensity fun x => ENNReal.ofReal (f x)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (.of_forall hf.nonneg), hf.mass,
      ENNReal.ofReal_one]
  have inside (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Ω := by
    have h1 : ∀ᵐ x ∂μ, x ∈ Ω := by
      rw [ae_withDensity_iff' hf.integrable.aemeasurable.ennreal_ofReal]
      refine .of_forall fun x hx => ?_
      by_contra bad
      exact hx (by simp [(hf.outside x bad).1])
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp (m : ℕ) (hm : m ∈ menu n) : 0 < m := by
    have hlog := Real.log_pos hn'
    have hn0 := zero_lt_one.trans hn'
    have hm' : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm.1
    exact_mod_cast hm'
  refine measure_mono_ae ?_
  filter_upwards [inside n] with X hx bad good
  obtain ⟨m, hm, hm0, hmin, hl⟩ := good
  apply bad
  refine ⟨m, hm, hm0, fun l hmem hne => ?_, hl⟩
  refine (cross_order hx ?_ hm0 (hp l hmem)).mp (hmin l hmem hne)
  intro i hi
  obtain ⟨c, _, hc⟩ := hk i hi
  exact ⟨_, hc n (by omega)⟩

end OracleCount.RegularSecond.Aggregate
