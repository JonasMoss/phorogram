module

public import RegularSecond.Aggregate.Remainder

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

/-- Summing outer tail bounds gives a measurable envelope even when
measurability of the quantity being bounded is unavailable. -/
theorem tail_envelope (hf : ∀ n, IsProbabilityMeasure (sampleLaw f n)) (P : Draw → ℝ → Prop)
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 1 ≤ z →
      sampleLaw f n {X | ¬ P ⟨n,X⟩ z} ≤ ENNReal.ofReal (K / z^4)) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      ∃ z : ℝ, 1 ≤ z ∧ P ⟨n,X⟩ z ∧ z * (n:ℝ)^(-(5/6):ℝ) ≤ Y ⟨n,X⟩ := by
  classical
  let E := fun n (j : ℕ) => toMeasurable (sampleLaw f n) {X | ¬ P ⟨n,X⟩ (↑(j+1:ℕ)) }
  let I := fun n j => (E n j).indicator (1 : (Fin n → ℝ) → ENNReal)
  let T := fun n X => ∑' j, I n j X
  let a := fun j : ℕ => K / (↑(j+1:ℕ) : ℝ)^4
  have ha : Summable a := by
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4))
    simpa only [a, mul_one_div] using hs.mul_left K
  have ha0 (j) : 0 ≤ a j := by unfold a; positivity
  have hm (n j) : Measurable (I n j) :=
    measurable_one.indicator (measurableSet_toMeasurable _ _)
  have ht (n) : Measurable (T n) := by
    unfold T
    simp only [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun j _ => hm n j
  have hu : ∀ᶠ n : ℕ in atTop,
      (∫⁻ X, T n X ∂sampleLaw f n) ≤ ENNReal.ofReal (∑' j, a j) := by
    filter_upwards [h] with n hn
    unfold T
    rw [lintegral_tsum (fun j => (hm n j).aemeasurable), ENNReal.ofReal_tsum_of_nonneg ha0 ha]
    apply tsum_le_tsum
    intro j
    simp only [I,E,a]
    rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact hn _ (by simp)
  have hfin : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, T n X < ⊤ := by
    filter_upwards [hu] with n hn
    exact ae_lt_top (ht n) (ne_of_lt (hn.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨fun d => (1 + (T d.n d.X).toReal) * (d.n:ℝ)^(-(5/6):ℝ),
    ⟨fun d => by positivity, 1 + ∑' j, a j, add_nonneg zero_le_one (tsum_nonneg ha0), ?_⟩, ?_⟩
  · filter_upwards [hu,hfin] with n hn hfin
    have := hf n
    have hi := integrable_toReal_of_lintegral_ne_top (ht n).aemeasurable
      (ne_of_lt (hn.trans_lt ENNReal.ofReal_lt_top))
    refine ⟨((integrable_const (1:ℝ)).add hi).mul_const ((n:ℝ)^(-(5/6):ℝ)), ?_⟩
    erw [integral_mul_const, integral_add (integrable_const _) hi, integral_const,
      integral_toReal (ht n).aemeasurable hfin]
    simp only [probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (ENNReal.toReal_le_of_le_ofReal (tsum_nonneg ha0) hn)) (by positivity)
  · filter_upwards [hfin] with n hn
    filter_upwards [hn] with X hx
    let r := (T n X).toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have hex : ∃ j ≤ ⌊r⌋₊, P ⟨n,X⟩ ↑(j+1:ℕ) := by
      by_contra! hb
      have hh : (↑(⌊r⌋₊+1:ℕ) : ENNReal) ≤ T n X := by
        apply le_trans _ (sum_le_tsum (Finset.range (⌊r⌋₊+1)))
        have he : ∀ j ∈ Finset.range (⌊r⌋₊+1), I n j X = 1 := by
          intro j hj
          exact indicator_of_mem (show X ∈ E n j from subset_toMeasurable _ _
            (hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) _
        rw [Finset.sum_congr rfl he]
        simp
      have hab := ENNReal.toReal_mono hx.ne hh
      rw [ENNReal.toReal_natCast] at hab
      exact ((Nat.floor_lt hr).mp (Nat.lt_succ_self _)).not_ge hab
    obtain ⟨j,hj,hp⟩ := hex
    refine ⟨↑(j+1:ℕ), by simp, hp, ?_⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    linarith [(Nat.cast_le.mpr hj : (j:ℝ) ≤ ⌊r⌋₊), Nat.floor_le hr]

end OracleCount.RegularSecond.Aggregate
