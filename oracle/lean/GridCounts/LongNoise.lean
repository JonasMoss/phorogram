module
public import GridCounts.LongNoiseScale
public import GridCounts.LongNoiseUnion
public import GridCounts.ConeDensityGuard
import PseudoRegular.PoissonSquare
import Mathlib.Tactic

/-! # Uniform noise control for long bins

For oracle/notes/ratio-one-general.md, §2, Long bins.
For every fixed positive ε the observed slope differs from the
true mean by at most ε log(n)/T on every grid interval of length
at least log(n)/T, outside an event of vanishing probability.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem long_noise_one {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    {M : ℝ} (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) {n : ℕ} (hn : 0 < n)
    {x t v : ℝ} (hx : 0 < x) (ht : 0 < t) (hv : 0 ≤ v)
    (h : ∀ w : ℝ, t ≤ w → x ≤ M*((n:ℝ)*w) ∧ 4*M*x ≤ v^2*((n:ℝ)*w)) (l u : ℝ) :
    ∃ E : Set Batch, MeasurableSet E ∧ (poissonSample (densLaw f) n).real E ≤ 2*exp (-x) ∧
      ∀ w ∉ E, 0 ≤ l → u ≤ 1 → t ≤ u-l →
        |chordSlope (observedMass n w) l u-binMean f l u| ≤ v := by
  by_cases hi : 0 ≤ l ∧ u ≤ 1 ∧ t ≤ u-l
  · obtain ⟨h0,h1,hw⟩ := hi
    have hpw := ht.trans_le hw
    have hlu := sub_pos.mp hpw
    have hb : 0 < (n:ℝ)*(u-l) := by positivity
    have hm : n*(densLaw f).real (Ioc l u) ≤ M*((n:ℝ)*(u-l)) :=
      (mul_le_mul_of_nonneg_left (densLaw_upper hf hp hu h0 hlu.le h1)
        (Nat.cast_nonneg n)).trans_eq (by ring)
    have htail := PseudoRegular.squareCount_tail measurableSet_Ioc hb hm hx (h _ hw).1
    let E := {w : Batch | 4*M*x ≤
      ((countIn (Ioc l u) w:ℝ)-n*(densLaw f).real (Ioc l u))^2 / (n*(u-l))}
    have hme : MeasurableSet E := by
      have hm' := measurable_countIn (measurableSet_Ioc (a := l) (b := u))
      exact measurableSet_le measurable_const (by fun_prop)
    refine ⟨E,hme,htail,?_⟩
    intro w hnot _ _ _
    have hsq : ((countIn (Ioc l u) w:ℝ)-n*(densLaw f).real (Ioc l u))^2 ≤
        (v*(n*(u-l)))^2 := by
      have hlt : ((countIn (Ioc l u) w:ℝ)-n*(densLaw f).real (Ioc l u))^2 / (n*(u-l))
          < 4*M*x := lt_of_not_ge hnot
      refine ((div_le_iff₀ hb).mp (hlt.le.trans (h _ hw).2)).trans_eq ?_
      ring
    rw [chordSlope,binMean,observedMass_sub h0 hlu.le,← densLaw_interval hf hp h0 hlu.le h1,
      ← sub_div, div_sub' (by positivity : (n:ℝ) ≠ 0), div_div, abs_div, abs_of_pos hb, div_le_iff₀ hb]
    exact le_of_sq_le_sq (by rw [sq_abs]; simpa [mul_comm] using hsq) (by positivity)
  · refine ⟨∅,MeasurableSet.empty,by simp; positivity,?_⟩
    exact fun _ _ h0 h1 hw => (hi ⟨h0,h1,hw⟩).elim

theorem sample_long_noise {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {T G : ℕ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (h : SampleRegime T G)
    {ε : ℝ} (he : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ a : ℝ, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
      (iidLaw (densLaw f) n).real bad ≤ η ∧
      ∀ z ∉ bad, ∀ l ∈ latticeSites a (1/G n), ∀ u ∈ latticeSites a (1/G n),
        0 ≤ l → u ≤ 1 → log (n:ℝ)/T n ≤ u-l →
        |chordSlope (observedMass n (draw n z)) l u - binMean f l u| ≤ ε*(log (n:ℝ)/T n) := by
  obtain ⟨M,hmax⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have hu : ∀ y ∈ Icc (0:ℝ) 1, f y ≤ max 1 M :=
    fun _ hy => le_max_of_le_right (hmax (mem_image_of_mem f hy))
  obtain ⟨C,hC,htr⟩ := iid_transfer (densLaw f)
  have hc := zero_le_one.trans hC
  filter_upwards [h.root,h.size,eventually_gt_atTop 0,
    long_noise_parameters h (le_max_left 1 M) hc he hη] with n ht hg hn hh
  obtain ⟨hl,hg',hb,hs⟩ := hh
  intro a
  exact long_noise_union hg hg' (div_pos hl ht) (by positivity) (htr n hn).1 hb
    (long_noise_one hf (fun y hy => (hp y hy).le) hu hn
      (by positivity) (div_pos hl ht) (by positivity) hs)

end OracleCount.GridCone
