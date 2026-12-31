module
public import GridCounts.FlatInterval
import Mathlib.Tactic

/-! # Fixed intervals in Lemma 2(ii)

For oracle/notes/ratio-one-general.md, §3. Any fixed interval of
positive length eventually contains a block of natural length δ^(-2/3).
The constant is uniform, while the threshold may depend on δ and length.
-/

open MeasureTheory Set Real Filter Asymptotics
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem SampleRegime.flat_length {T G : ℕ → ℝ} (h : SampleRegime T G)
    (δ : ℝ) {L U : ℝ} (hlu : L < U) :
    ∀ᶠ n in atTop, flatLength δ ≤ T n*(U-L) := by
  filter_upwards [h.root,h.cube,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    ((flatLength δ/(U-L))^3)] with n ht hn hlarge
  exact (div_le_iff₀ (sub_pos.mpr hlu)).mp
    (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) ht.le (hlarge.trans hn.ge))

theorem sample_flat_fixed {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T G : ℕ → ℝ}, SampleRegime T G →
      ((fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T) →
      ∀ {δ L U : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ L → L < U → U ≤ 1 →
        ∀ᶠ n in atTop, ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)],
          ContinuousOn f (Icc 0 1) → (∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) →
          (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) → BoundedSlope L U (3*δ) f → ∀ a : ℝ,
          Integrable (fun z => visitMax n (T n) (G n) a L U (3*δ) 0 z ^ 2) (iidLaw (densLaw f) n) ∧
          (∫ z, visitMax n (T n) (G n) a L U (3*δ) 0 z ^ 2 ∂iidLaw (densLaw f) n) ≤
            (C*δ^((8:ℝ)/15)*(U-L)*(T n*(G n/T n)^((1:ℝ)/5)))^2 := by
  obtain ⟨C,hC,hcount⟩ := sample_flat_count hm hM
  refine ⟨C,hC,?_⟩
  intro T G h hsmall δ L U hd hd1 hL hlu hU
  filter_upwards [hcount h hsmall hd hd1,h.flat_length δ hlu] with n hc hlen
  intro f _ hf hl hu hs a
  exact hc hf hl hu hL hU hlen hs

end OracleCount.GridCone
