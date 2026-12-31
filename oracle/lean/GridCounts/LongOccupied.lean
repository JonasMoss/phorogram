module
public import GridCounts.LongMany
public import GridCounts.LongNoiseScale
public import GridCounts.LongNoiseUnion
public import GridCounts.ConeDensityLimit
import Count.Splitting
import Mathlib.Tactic

/-! # Every grid interval contains an observation

For oracle/notes/ratio-one-general.md, §1 and §3, Corollary 3.
On a sufficiently fine grid in the regime of Lemma 2, each
positive length interval with endpoints on the same grid has
expected count at least 4 log(n). This gives a single event on
which every fitted bin is occupied, simultaneously for all fits.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open ProbabilityTheory Asymptotics
open scoped NNReal

private theorem empty_interval {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    (hf : ContinuousOn f (Icc 0 1)) {m : ℝ} (hm : 0 < m)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) {n : ℕ} {G : ℝ} (hg : 0 < G)
    (hsize : 4/m*log (n:ℝ) ≤ (n:ℝ)/G) (l u : ℝ) :
    ∃ E : Set Batch, MeasurableSet E ∧
      (poissonSample (densLaw f) n).real E ≤ 2*exp (-(4*log (n:ℝ))) ∧
      ∀ w ∉ E, 0 ≤ l → u ≤ 1 → 1/G ≤ u-l → 0 < countIn (Ioc l u) w := by
  by_cases hi : 0 ≤ l ∧ u ≤ 1 ∧ 1/G ≤ u-l
  · obtain ⟨h0,h1,hw⟩ := hi
    have hlu := sub_nonneg.mp ((by positivity : 0 ≤ 1/G).trans hw)
    have hμ := densLaw_lower hf hm hl h0 hlu h1
    have hrate : 4*log (n:ℝ) ≤ n*(densLaw f).real (Ioc l u) := by
      calc
        _ = 4/m*log (n:ℝ)*m := by field_simp
        _ ≤ (n:ℝ)/G*m := mul_le_mul_of_nonneg_right hsize hm.le
        _ = n*(1/G*m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hw hm.le).trans hμ) (Nat.cast_nonneg n)
    let E := countIn (Ioc l u) ⁻¹' ({0} : Set ℕ)
    have hc := measurable_countIn (measurableSet_Ioc (a := l) (b := u))
    refine ⟨E,hc (measurableSet_singleton 0),?_,fun w hw _ _ _ => Nat.pos_of_ne_zero hw⟩
    unfold E
    rw [measureReal_def,← Measure.map_apply hc (measurableSet_singleton _),
      countIn_law (densLaw f) n measurableSet_Ioc,← measureReal_def,poissonMeasure_real_singleton]
    simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,NNReal.coe_mul,
      NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,← measureReal_def]
    exact (exp_le_exp.mpr (neg_le_neg hrate)).trans (by linarith [exp_pos (-(4*log (n:ℝ)))])
  · refine ⟨∅,MeasurableSet.empty,by simp; positivity,?_⟩
    exact fun _ _ h0 h1 hw => (hi ⟨h0,h1,hw⟩).elim

theorem sample_grid_occupied {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {T G : ℕ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ a : ℝ, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
      (iidLaw (densLaw f) n).real bad ≤ η ∧
      ∀ z ∉ bad, ∀ l ∈ latticeSites a (1/G n), ∀ u ∈ latticeSites a (1/G n),
        0 ≤ l → u ≤ 1 → l < u → 0 < countIn (Ioc l u) (draw n z) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  have hl : ∀ y ∈ Icc (0:ℝ) 1, f x ≤ f y := fun _ hy => hmin hy
  obtain ⟨C,hC,htr⟩ := iid_transfer (densLaw f)
  have hc := zero_le_one.trans hC
  filter_upwards [h.size,eventually_gt_atTop 0,h.many.eventually_ge_atTop 1,
    h.long_many hsmall (4/f x),long_grid_probability hc hη] with n hg hn hmany hs hb
  intro a
  have ht : 0 < 1/G n := by positivity
  obtain ⟨bad,hb',hb'',hgood⟩ := long_grid_union (a := a)
    (fun l u w => 0 < countIn (Ioc l u) w) hg ((one_le_div hg).mp hmany) ht
    (by positivity) (htr n hn).1 hb (empty_interval hf (hp x hx) hl hg hs)
  exact ⟨bad,hb',hb'',fun z hz l hl u hu h0 h1 hlu =>
    hgood z hz l hl u hu h0 h1 (lattice_sep a ht l hl u hu hlu)⟩

end OracleCount.GridCone
