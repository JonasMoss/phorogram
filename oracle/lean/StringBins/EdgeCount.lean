import StringBins.EdgeProb
import StringBins.ThetaInt
import TautRange.Digits
import Budget.PriceDens
import TautString.Spread
import Mathlib.Tactic

/-! # From edges near a point to the number of bins

`length_le`: the points whose neighbourhood of radius ρ contains an edge have total length at most 2ρ
times the number of edges. `mean_edges`: the mean of this length is asymptotically at least
2ρ₀ n^(-1/3) times any number below 2G ∫(f'²/f)^(1/3), if ρ = ρ₀ n^(-1/3) and ρ₀ is small.
`edges_spread`: the length does not vary. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.StringBins
open TautString GeneralPilot SharpRisk EdgePlaces Budget

variable {f : ℝ → ℝ} {n : ℕ} {x ρ a b c : ℝ} {lo hi : ℕ → ℝ} {S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
  {B : Bins} {v : ℝ × ℝ → ℝ}

/-! ### One sample -/

theorem stepFn_out (hB : FreePartition B) (hx : x ∉ Ico (0:ℝ) 1) : stepFn B v x = 0 := by
  refine Finset.sum_eq_zero fun e he => indicator_of_notMem (fun h => hx ?_) _
  exact ⟨(hB.proper e he).1.trans h.1, h.2.trans_le (hB.proper e he).2.2⟩

/-- Between two points with different slopes there is an edge. -/
theorem exists_edge (hB : FreePartition B) (hab : a ≤ b) (h : stepFn B v a ≠ stepFn B v b) :
    ∃ c ∈ insert 0 (B.image Prod.snd), a < c ∧ c ≤ b := by
  by_contra! hne
  refine h ?_
  rcases lt_or_ge a 0 with h0 | h0
  · have := hne 0 (Finset.mem_insert_self _ _) h0
    rw [stepFn_out hB fun h => h.1.not_gt h0, stepFn_out hB fun h => h.1.not_gt this]
  rcases lt_or_ge a 1 with h1 | h1
  · obtain ⟨e, he, hx⟩ := hB.covers a ⟨h0, h1⟩
    have := hne e.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he)) hx.2
    rw [stepFn_eq hB v he hx, stepFn_eq hB v he ⟨hx.1.trans hab, this⟩]
  · rw [stepFn_out hB fun h => h.2.not_ge h1, stepFn_out hB fun h => h.2.not_ge (h1.trans hab)]

theorem length_le (hB : FreePartition B) (hρ : 0 ≤ ρ) :
    volume {x | stepFn B v (x-ρ) ≠ stepFn B v (x+ρ)} ≤ ENNReal.ofReal (2*ρ*(B.card+1)) := by
  classical
  let C := insert 0 (B.image Prod.snd)
  have h1 : {x | stepFn B v (x-ρ) ≠ stepFn B v (x+ρ)} ⊆ ⋃ c ∈ C, Ico (c-ρ) (c+ρ) := fun x hx => by
    obtain ⟨c, hc, h2, h3⟩ := exists_edge hB (by linarith) hx
    exact mem_biUnion hc ⟨by linarith, by linarith⟩
  have h2 : (C.card:ℝ) ≤ B.card + 1 := by
    exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_Ico]
  rw [Finset.sum_congr rfl fun c _ => by rw [show c+ρ-(c-ρ) = 2*ρ by ring], Finset.sum_const,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### Samples -/

/-- The points where the density has a slope. -/
def slopeVol (f : ℝ → ℝ) : Measure ℝ := unitVol.restrict {x | deriv f x ≠ 0}

theorem slope_set : MeasurableSet {x | deriv f x ≠ 0} :=
  measurable_deriv f (measurableSet_singleton 0).compl

theorem slopeVol_le : slopeVol f ≤ volume := Measure.restrict_le_self.trans Measure.restrict_le_self

instance : IsFiniteMeasure (slopeVol f) := by
  unfold slopeVol unitVol; infer_instance

/-- The sample and the point at which the slopes on the two sides differ. -/
def edges (S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (ρ₀ : ℝ) (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ Edge S ρ₀ n p.2}

theorem edges_meas (hS : Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) (ρ₀ : ℝ) :
    MeasurableSet (edges S ρ₀ n) := by
  have h1 : Measurable fun p : (Fin n → ℝ) × ℝ => S n p.1 (p.2-ρ₀/cube n) :=
    hS.comp (by fun_prop : Measurable fun p : (Fin n → ℝ) × ℝ => (p.1, p.2-ρ₀/cube n))
  have h2 : Measurable fun p : (Fin n → ℝ) × ℝ => S n p.1 (p.2+ρ₀/cube n) :=
    hS.comp (by fun_prop : Measurable fun p : (Fin n → ℝ) × ℝ => (p.1, p.2+ρ₀/cube n))
  exact (measurableSet_eq_fun h1 h2).compl

/-- The points about which `edge_event` speaks. -/
theorem seen_ae (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi)
    (hS : SlopeOf f lo hi S) : ∀ᵐ x ∂slopeVol f, x ∈ Ioo (0:ℝ) 1 ∧ HasDerivAt f (deriv f x) x ∧
      deriv f x ≠ 0 ∧ Seen f S x (deriv f x) := by
  obtain ⟨T, hT⟩ := edge_event hf hp hl hr
  have hne : ∀ᵐ x ∂slopeVol f, x ∉ T :=
    (Measure.absolutelyContinuous_of_le slopeVol_le).ae_le
      (measure_eq_zero_iff_ae_notMem.mp (T.finite_toSet.measure_zero _))
  filter_upwards [ae_restrict_of_ae (deriv_ae hf), hne, ae_restrict_mem slope_set] with x h1 h2 h3
  exact ⟨h1.1, h1.2.1, h3, hT x h1.1 h2 h1.2.1 h3 S hS⟩

/-- **The length does not vary.** -/
theorem edges_spread (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi)
    (hS : SlopeOf f lo hi S) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    Tendsto (fun n => ∫ X, |total (slopeVol f) (fun _ => 1) (edges S ρ₀ n) X -
      ∫ Y, total (slopeVol f) (fun _ => 1) (edges S ρ₀ n) Y ∂sampleLaw f n| ∂sampleLaw f n)
      atTop (𝓝 0) := by
  have := hf.prob
  have hs := seen_ae hf hp hl hr hS
  refine spread_small (P := fun n => sampleLaw f n) (hS.mono fun n h => edges_meas h.1 ρ₀)
    (integrable_const 1) ?_
  have hne : ∀ᵐ p ∂(slopeVol f).prod (slopeVol f), p.1 ≠ p.2 := by
    have hms : MeasurableSet {p : ℝ × ℝ | ¬ p.1 ≠ p.2} := by
      simp only [not_not]; exact measurableSet_eq_fun measurable_fst measurable_snd
    refine (Measure.measure_prod_null hms).2 (ae_of_all _ fun z => ?_)
    have e : Prod.mk z ⁻¹' {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {z} := by ext q; simp [eq_comm]
    beta_reduce
    rw [e]
    exact le_antisymm ((slopeVol_le (f := f) _).trans_eq (by simp)) (zero_le)
  filter_upwards [hne, Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs] with p h1 h2 h3
  have h4 := (edge_localized h2.2.2.2 hρ).pair hf h2.1 h3.1 h1 (edge_localized h3.2.2.2 hρ)
  refine h4.congr fun n => ?_
  rfl

/-- **The mean length**, by Fatou's lemma, first in n and then in ρ₀. -/
theorem mean_edges (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi)
    (hS : SlopeOf f lo hi S) (hm : ∀ n, Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2))
    (hc : c < 2*tautG*∫ x in (0:ℝ)..1, theta f x) : ∃ ρ₀ > 0, ∀ᶠ n in atTop,
      c*(2*ρ₀) ≤ ∫ X, total (slopeVol f) (fun _ => 1) (edges S ρ₀ n) X ∂sampleLaw f n := by
  have := hf.prob
  have hG : 0 < 2*tautG := by linarith [TautRange.tautG_digits.1]
  let ρ (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hρ (k) : 0 < ρ k := by positivity
  have hρ0 : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hρ⟩
  let q (k n : ℕ) (x : ℝ) : ℝ := (sampleLaw f n).real (Edge S (ρ k) n x)/(2*ρ k)
  have qm (k n : ℕ) : Measurable (q k n) :=
    (measurable_measure_prodMk_right (edges_meas (hm n) (ρ k))).ennreal_toReal.div_const _
  have qi (k n : ℕ) : Integrable (fun x => (sampleLaw f n).real (Edge S (ρ k) n x)) (slopeVol f) :=
    (integrable_const (1:ℝ)).mono
      (measurable_measure_prodMk_right (edges_meas (hm n) (ρ k))).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg, norm_one]; exact measureReal_le_one)
  have point : ∀ᵐ x ∂slopeVol f, ENNReal.ofReal (2*tautG*theta f x) ≤
      liminf (fun k => liminf (fun n => ENNReal.ofReal (q k n x)) atTop) atTop := by
    filter_upwards [seen_ae hf hp hl hr hS] with x ⟨h1, h2, h3, h4⟩
    refine le_of_forall_lt fun y hy => ?_
    obtain ⟨z, hz, hz'⟩ := exists_between hy
    have hz0 : z ≠ ⊤ := (hz'.trans ENNReal.ofReal_lt_top).ne
    have hz1 : z.toReal < 2*tautG*(|deriv f x|^2/f x)^(1/3:ℝ) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hz0).1 hz'
    refine hz.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hρ0.eventually (edge_prob hf h1 h2 h3 h4 hz1)] with k hk
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hk] with n hn
    rw [← ENNReal.ofReal_toReal hz0]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by linarith [hρ k])).2 hn)
  have fatou : ENNReal.ofReal (2*tautG*∫ x in (0:ℝ)..1, theta f x) ≤
      liminf (fun k => liminf (fun n => ∫⁻ x, ENNReal.ofReal (q k n x) ∂slopeVol f) atTop) atTop := by
    have e1 : 2*tautG*∫ x in (0:ℝ)..1, theta f x = ∫ x, 2*tautG*theta f x ∂slopeVol f := by
      rw [unit_integral, integral_const_mul]
      congr 1
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have hx : deriv f x = 0 := not_not.1 hx
      rw [theta, hx, abs_zero, zero_pow two_ne_zero, zero_div, Real.zero_rpow (by norm_num)]
    have i1 : Integrable (fun x => 2*tautG*theta f x) (slopeVol f) :=
      ((theta_integrable hf hp).mono_measure Measure.restrict_le_self).const_mul _
    rw [e1, ofReal_integral_eq_lintegral_ofReal i1 ((ae_restrict_of_ae (theta_nonneg hf)).mono
      fun x hx => mul_nonneg hG.le hx)]
    refine (lintegral_mono_ae point).trans ((lintegral_liminf_le fun k =>
      .liminf fun n => (qm k n).ennreal_ofReal).trans ?_)
    exact liminf_le_liminf (.of_forall fun k =>
      lintegral_liminf_le fun n => (qm k n).ennreal_ofReal)
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact ⟨1, one_pos, .of_forall fun n => le_trans (by linarith)
      (integral_nonneg fun X => integral_nonneg fun x => mul_nonneg zero_le_one
        (indicator_nonneg (fun _ _ => zero_le_one) _))⟩
  have h1 := ((ENNReal.ofReal_lt_ofReal_iff (hc0.trans_lt hc)).2 hc).trans_le fatou
  obtain ⟨k, hk⟩ := (eventually_lt_of_lt_liminf h1).exists
  refine ⟨ρ k, hρ k, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hk] with n hn
  have h2 := (qi k n).div_const (2*ρ k)
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun x =>
    div_nonneg measureReal_nonneg (by linarith [hρ k]))] at hn
  have h3 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).1 hn
  rw [integral_div, lt_div_iff₀ (by linarith [hρ k])] at h3
  rw [(total_moments (P := sampleLaw f n) (edges_meas (hm n) (ρ k)) (integrable_const 1)).1]
  simp only [one_mul]
  exact h3.le

end OracleCount.StringBins
