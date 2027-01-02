module

public import RegularSecond.Aggregate.TailEnvelope

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {v : ℝ → ℝ} {C c : ℝ}

theorem rho_remainder (hf : UnitDensity f f') (hc : 0 < c) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n,
      |rho f m (err f (Spline.cells c n) X) X| ≤ Y ⟨n,X⟩ := by
  obtain ⟨K,hk,hK⟩ := rho_max_tail hf hc
  let P := fun (d : Draw) (z : ℝ) => Inside d.X → ∀ m ∈ menu d.n,
    |rho f m (err f (Spline.cells c d.n) d.X) d.X| ≤ z * N d ^ (-(5/6+1/100):ℝ)
  have ht : ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 1 ≤ z →
      sampleLaw f n {X | ¬ P ⟨n,X⟩ z} ≤ ENNReal.ofReal (K / z^4) := by
    filter_upwards [hK,eventually_ge_atTop 1] with n hn h1 z hz
    refine (hn z hz).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
    exact mul_le_of_le_one_right hk (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast h1) (by norm_num))
  obtain ⟨Y,hy,hY⟩ := tail_envelope hf.toUnitH1.isProbability_sample P hk ht
  refine ⟨Y,hy,?_⟩
  filter_upwards [hY,eventually_ge_atTop 1] with n hn h1
  filter_upwards [hn,hf.toUnitH1.ae_mem n] with X hX hx m hm
  obtain ⟨z,hz,hp,he⟩ := hX
  exact (hp hx m hm).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : (1:ℝ) ≤ n)
      (by norm_num : -(5/6+1/100:ℝ) ≤ -(5/6))) (zero_le_one.trans hz)).trans he)

/-- Normalize the derivative error by the threshold used in the
deterministic spline estimates. Its squared multiplier costs O(1) in mean. -/
theorem slope_remainder (hf : UnitH1 f f') (h : Slope v (slopeEnergy f') C)
    (hp : Prim f v) (hc : 0 < c) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      ∃ R : ℝ, 1 ≤ R ∧ R^2 * (n:ℝ)^(-(5/6):ℝ) ≤ Y ⟨n,X⟩ ∧
        dnorm f (Spline.cells c n) (gc (Spline.cells c n) X) ≤
          R * (n:ℝ)^(-(1/8)+1/200:ℝ) := by
  have hC := h.pos
  let K := 48 * C * c⁻¹ + 96 * (c + 1)^3
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨n₀,h0⟩ := eventually_atTop.1 (dnorm_moment hf h hp hc)
  choose! U hu using h0
  let t := fun n : ℕ => (n:ℝ)^(-(1/8)+1/200:ℝ)
  let s := fun n : ℕ => (n:ℝ)^(-(5/6):ℝ)
  let Y := fun d : Draw => if n₀ ≤ d.n then (1 + U d.n d.X / (t d.n)^2)*s d.n else 0
  refine ⟨Y, ⟨?_, 1+K, by positivity, ?_⟩, ?_⟩
  · intro d
    unfold Y
    split
    · next hd =>
        have hU := (sq_nonneg _).trans ((hu d.n hd).2.1 d.X)
        unfold s
        positivity
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with n hn hn1
    have := hf.isProbability_sample n
    obtain ⟨hi,_,he⟩ := hu n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have ht : 0 < t n := by unfold t; positivity
    have hs : 0 ≤ s n := by unfold s; positivity
    simp only [Y, ite_eq_left hn]
    have hi' := hi.div_const (t n ^ 2)
    refine ⟨((integrable_const (1:ℝ)).add hi').mul_const _, ?_⟩
    erw [integral_mul_const, integral_add (integrable_const _) hi', integral_const,
      integral_div]
    simp only [probReal_univ, one_smul]
    apply mul_le_mul_of_nonneg_right _ hs
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity : 0 < (t n)^2)]
    apply he.trans
    unfold t
    rw [← rpow_mul_natCast hn0.le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      (by norm_num)) hk
  · filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with n hn hn1 X
    let D := dnorm f (Spline.cells c n) (gc (Spline.cells c n) X)
    have ht : 0 < t n := by unfold t; positivity
    have hs : 0 ≤ s n := by unfold s; positivity
    have hU : D^2 ≤ U n X := (hu n hn).2.1 X
    simp only [Y, ite_eq_left hn]
    refine ⟨max 1 (D/t n), le_max_left _ _, mul_le_mul_of_nonneg_right ?_ hs,
      (div_le_iff₀ ht).mp (le_max_right _ _)⟩
    rcases max_choice (1:ℝ) (D/t n) with h1 | h1
    · rw [h1, one_pow]
      exact le_add_of_nonneg_right (div_nonneg ((sq_nonneg _).trans hU) (sq_nonneg _))
    · rw [h1, div_pow]
      exact (div_le_div_of_nonneg_right hU (sq_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

end OracleCount.RegularSecond.Aggregate
