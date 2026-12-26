module

public import RegularSecond.Aggregate.LineOracle

public import RegularSecond.LineFormula.Hindsight

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Anchored LineSpline

variable {Ω : Set ℝ} {ι : Type} {s : Finset ι} {K : Kernels ι}
  (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
  (hne : s.Nonempty) (hk : Valid Ω s K)

include hΩ hf hs hne hk

/-- A bound in mean for the empirical selector. The objective uses the
same observations for weighting the pilots and choosing the count. -/
theorem empirical_line_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => lossAt f (linePick s K X) X) (sampleLaw f n) ∧
      Integrable (fun X => lossAt f (linePick s K X) X - bestLoss integerGrids f X)
        (sampleLaw f n) ∧
      (∫ X, lossAt f (linePick s K X) X - bestLoss integerGrids f X ∂sampleLaw f n)
        ∈ Icc 0 (ε * lineScale f f' n) := by
  obtain ⟨U,P⟩ := exists_pair hΩ
  obtain ⟨v,C,D,hv⟩ := exists_dens P hf hs
  have ha := P.ae_eq (f := f) fun x hx => (hf.outside x hx).1
  obtain ⟨hm,hQ⟩ := selection D P hne hk
  have hG : integerGrids ∈ lineFamilies Ω := Or.inr (Or.inr rfl)
  filter_upwards [Anchored.oracle_bound hΩ hf ha hv D hQ he, hm, menu_pos,
    count_spec (empiricalLine s K) D.energy_pos] with n h1 h2 hp hw
  obtain ⟨A,hi,hA,h⟩ := h1
  rw [law_congr ha] at h2
  have hpos (X : Fin n → ℝ) : 0 < linePick s K X := hp _ (hw X).1.1
  let L := fun X : Fin n → ℝ => lossAt f (linePick s K X) X
  let M := fun X : Fin n → ℝ => bestLoss integerGrids f X
  have hm : Integrable M (sampleLaw f n) := hf.integrable_best hΩ hG n
  have hl : AEMeasurable L (sampleLaw f n) := by
    have hu : Measurable (fun z : (Fin n → ℝ) × ℕ => lossAt f (max 1 z.2) z.1) := by
      apply measurable_from_prod_countable_left
      intro j
      exact measurable_loss (h := 1 / (max 1 j : ℕ)) (by positivity) hf.sq n
    have ht := hu.comp_aemeasurable (aemeasurable_id.prodMk h2)
    have eq (X : Fin n → ℝ) : max 1 (linePick s K X) = linePick s K X := max_eq_right (hpos X)
    simpa only [Function.comp_def,id_eq,eq] using ht
  have hle : ∀ᵐ X ∂sampleLaw f n, L X - M X ≤ A X := by
    filter_upwards [h] with X hx
    exact hx _ (hw X).1
  have h0 (X) : 0 ≤ L X - M X := sub_nonneg.mpr
    (bestLoss_le f X (G := (1/(linePick s K X:ℝ),0)) ⟨_,hpos X,rfl⟩)
  have hr : Integrable (fun X => L X - M X) (sampleLaw f n) := by
    refine hi.mono' (hl.aestronglyMeasurable.sub hm.aestronglyMeasurable) ?_
    filter_upwards [hle] with X hx
    rw [Real.norm_of_nonneg (h0 X)]
    exact hx
  have hL : Integrable L (sampleLaw f n) := by
    simpa only [Pi.add_def,sub_add_cancel] using hr.add hm
  exact ⟨hL,hr,integral_nonneg h0,(integral_mono_ae hr hi hle).trans hA⟩

/-- For either anchored domain, expected regret is little-o of the
hindsight scale under intrinsic half-smoothness alone. -/
theorem second_order_regret_line :
    Tendsto (fun n => (∫ X, lossAt f (linePick s K X) X - bestLoss integerGrids f X
      ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [empirical_line_bound hΩ hf hs hne hk (half_pos he),
    hf.scale_facts hΩ 1] with n ⟨_,_,hl,hu⟩ ⟨_,_,_,_,hγ⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hl hγ.le),div_lt_iff₀ hγ]
  exact hu.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hγ)

/-- The anchored empirical ensemble attains the full leading gain against
all reciprocal integer widths, both on ℝ and on the positive half-line. -/
theorem gain_empirical_line :
    Tendsto (fun n => (bestRisk integerGrids f n -
      ∫ X, lossAt f (linePick s K X) X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 1) := by
  have hG : integerGrids ∈ lineFamilies Ω := Or.inr (Or.inr rfl)
  have ht := (hindsight_line Ω hΩ f f' hf hs integerGrids hG (Or.inr rfl)).sub
    (second_order_regret_line hΩ hf hs hne hk)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [empirical_line_bound hΩ hf hs hne hk one_pos] with n hn
  dsimp only [gain]
  rw [integral_sub hn.1 (hf.integrable_best hΩ hG n)]
  ring

end OracleCount.RegularSecond.Aggregate
