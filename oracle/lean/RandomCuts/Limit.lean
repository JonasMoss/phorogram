import RandomCuts.Error

/-! # One constant for M random candidates

The two pieces of a forced cut are stretches of the path that do not depend on the place of the cut,
and their trees are fresh. So the mean cost F satisfies F l = 2 ∫ F(yl) k(y) dy up to O(l^(3/4)),
where k is the density of the candidate nearest the middle, and F l / l converges. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast (WienerClock.look WienerClock.law)
variable {m M : ℕ} {l x r : ℝ}

/-- The mean over the path. -/
def pathMean (V : Tree (Fin M → ℝ)) (r : ℝ) : ℝ≥0∞ := ∫⁻ W : Path, ENNReal.ofReal (final W V 0 r) ∂wiener

/-- The mean cost as a number in [0,∞]. -/
def total (M : ℕ) (r : ℝ) : ℝ≥0∞ := ∫⁻ V, pathMean V r ∂cutLaw M

theorem pathMean_meas (M : ℕ) : Measurable fun p : Tree (Fin M → ℝ) × ℝ => pathMean p.1 p.2 := by
  have : Measurable fun q : (Tree (Fin M → ℝ) × ℝ) × Path => ENNReal.ofReal (final q.2 q.1.1 0 q.1.2) :=
    (final_meas measurable_snd (measurable_fst.comp measurable_fst) measurable_const
      (measurable_snd.comp measurable_fst)).ennreal_ofReal
  exact this.lintegral_prod_right'

theorem total_meas (M : ℕ) : Measurable (total M) := (pathMean_meas M).lintegral_prod_left'

/-- The path started afresh at x has the same law. -/
theorem pathMean_shift {V : Tree (Fin M → ℝ)} (hV : Inside V) (hx : 0 ≤ x) (hr : 0 < r) :
    ∫⁻ W : Path, ENNReal.ofReal (final W V x (x+r)) ∂wiener = pathMean V r := by
  have hm : Measurable fun W : Path => ENNReal.ofReal (final W V 0 r) :=
    (final_meas measurable_id measurable_const measurable_const measurable_const).ennreal_ofReal
  have h := (WienerClock.law hx one_pos).lintegral_comp hm
  rw [pathMean, ← h]
  refine lintegral_congr fun W => ?_
  rw [final_move (w := W) (w' := WienerClock.look x 1 W) (x := x) (k := W x) hV hr fun t ht => ?_, add_zero]
  simp [WienerClock.look, max_eq_left ht.1]

theorem mean_ok (hl : 0 < l) : meanCost M l = (total M l).toReal ∧ total M l ≤ ENNReal.ofReal (l^3/12+1) := by
  have hm : Measurable fun p : Path × Tree (Fin M → ℝ) => final p.1 p.2 0 l :=
    final_meas measurable_fst measurable_snd measurable_const measurable_const
  have pos : ∀ᵐ p : Path × Tree (Fin M → ℝ) ∂wiener.prod (cutLaw M), 0 ≤ final p.1 p.2 0 l :=
    (Measure.quasiMeasurePreserving_snd.ae inside_ae).mono fun p hp => final_nonneg hp hl
  constructor
  · rw [meanCost, integral_eq_lintegral_of_nonneg_ae pos hm.aestronglyMeasurable,
      lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
    rfl
  · have h0 := inc_sq le_rfl hl
    have step : ∀ᵐ V ∂cutLaw M, pathMean V l ≤ ENNReal.ofReal (l^3/12+1) := by
      filter_upwards [inside_ae] with V hV
      have i1 : Integrable (fun W : Path => l^3/12 + (W l - W 0)^2/(l-0)) wiener := (integrable_const _).add h0.1
      calc _ ≤ ∫⁻ W : Path, ENNReal.ofReal (l^3/12 + (W l - W 0)^2/(l-0)) ∂wiener :=
            lintegral_mono fun W => ENNReal.ofReal_le_ofReal ((final_le hV hl).trans_eq (by rw [cost]; simp))
        _ = _ := by
            rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun W => by positivity)]
            congr 1
            refine (integral_add (integrable_const _) h0.1).trans ?_
            rw [h0.2, integral_const, probReal_univ, one_smul]
    exact (lintegral_mono_ae step).trans (by simp)

theorem total_lt (hl : 0 < l) : total M l < ∞ := (mean_ok hl).2.trans_lt ENNReal.ofReal_lt_top

theorem fresh_pair {ρ : ℝ → ℝ} (hρ : Measurable ρ) (i : Fin M) :
    Measurable fun p : (Fin M → ℝ) × Tree (Fin M → ℝ) => (p.2, ρ (p.1 i)) :=
  measurable_snd.prodMk (hρ.comp ((measurable_pi_apply i).comp measurable_fst))

theorem fresh_comp {ρ : ℝ → ℝ} (hρ : Measurable ρ) (i : Fin M) :
    Measurable ((fun q : Tree (Fin M → ℝ) × ℝ => pathMean q.1 q.2) ∘
      fun p : (Fin M → ℝ) × Tree (Fin M → ℝ) => (p.2, ρ (p.1 i))) :=
  (pathMean_meas M).comp (fresh_pair hρ i)

theorem fresh_meas {ρ : ℝ → ℝ} (hρ : Measurable ρ) (i : Fin M) :
    Measurable fun p : (Fin M → ℝ) × Tree (Fin M → ℝ) => pathMean p.2 (ρ (p.1 i)) := fresh_comp hρ i

/-- One piece of the forced cut: its mean cost is that of a fresh interval of its length. -/
theorem piece (b : Bool) {ρ : ℝ → ℝ} (hρ : Measurable ρ) {e : ℝ → ℝ} (hx : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ e p)
    (hr : ∀ p ∈ Ioo (0:ℝ) 1, 0 < ρ p) :
    ∫⁻ V, ∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
      ENNReal.ofReal (final W (below b V) (e (V [] i)) (e (V [] i) + ρ (V [] i)))) 0 ∂wiener ∂cutLaw (m+1) =
      ∫⁻ y in Ioo 0 1, total (m+1) (ρ y) * ENNReal.ofReal (midDens m y) := by
  have h1 : ∀ᵐ V ∂cutLaw (m+1), ∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
      ENNReal.ofReal (final W (below b V) (e (V [] i)) (e (V [] i) + ρ (V [] i)))) 0 ∂wiener =
      atBest (Mid (V [])) (fun i => pathMean (below b V) (ρ (V [] i))) 0 := by
    filter_upwards [inside_ae] with V hV
    rcases atBest_cases (Mid (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> simp only [h]
    · exact pathMean_shift (hV.below b) (hx _ (hV [] i)) (hr _ (hV [] i))
    · exact lintegral_zero
  have gm : Measurable fun p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) =>
      atBest (Mid p.1) (fun i => pathMean p.2 (ρ (p.1 i))) 0 := by
    have h1 (i : Fin (m+1)) : MeasurableSet {p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) | Mid p.1 i} :=
      measurable_fst (mid_meas i)
    have h2 (i : Fin (m+1)) : Measurable fun p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ) =>
        pathMean p.2 (ρ (p.1 i)) := fresh_meas hρ i
    exact atBest_meas h1 h2 measurable_const
  have h2 : ∫⁻ V, atBest (Mid (V [])) (fun i => pathMean (below b V) (ρ (V [] i))) 0 ∂cutLaw (m+1) =
      ∫⁻ p : (Fin (m+1) → ℝ) × Tree (Fin (m+1) → ℝ), atBest (Mid p.1) (fun i => pathMean p.2 (ρ (p.1 i))) 0
        ∂(fracs m).prod (cutLaw (m+1)) := (side (fracs m) b).lintegral_comp gm
  have h3 := mid_law (m := m) (ψ := fun y => total (m+1) (ρ y)) ((total_meas (m+1)).comp hρ)
  rw [lintegral_congr_ae h1, h2, ← h3, lintegral_prod _ gm.aemeasurable]
  refine lintegral_congr fun U => ?_
  rcases atBest_cases (Mid U) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> simp only [h]
  · rfl
  · exact lintegral_zero

theorem total_flip (φ : ℝ → ℝ≥0∞) (m : ℕ) :
    ∫⁻ y in Ioo 0 1, φ (1-y) * ENNReal.ofReal (midDens m y) =
      ∫⁻ y in Ioo 0 1, φ y * ENNReal.ofReal (midDens m y) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self _ 1]
  refine lintegral_congr fun y => ?_
  have : (1-y ∈ Ioo (0:ℝ) 1) ↔ y ∈ Ioo (0:ℝ) 1 := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : y ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem (this.mpr h), indicator_of_mem h, midDens_flip, sub_sub_cancel]
  · rw [indicator_of_notMem (fun h' => h (this.mp h')), indicator_of_notMem h]

/-- The mean cost of the forced cut. -/
theorem forced_mean (hl : 0 < l) : ∫⁻ p, ENNReal.ofReal (forced p.1 p.2 l) ∂wiener.prod (cutLaw (m+1)) =
    2 * ∫⁻ y in Ioo 0 1, total (m+1) (y*l) * ENNReal.ofReal (midDens m y) := by
  rw [lintegral_prod_symm _ (forced_meas l).ennreal_ofReal.aemeasurable]
  have e : ∀ᵐ V ∂cutLaw (m+1), ∫⁻ W : Path, ENNReal.ofReal (forced W V l) ∂wiener =
      (∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
        ENNReal.ofReal (final W (below false V) 0 (0 + V [] i*l))) 0 ∂wiener) +
      ∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
        ENNReal.ofReal (final W (below true V) (V [] i*l) (V [] i*l + (1-V [] i)*l))) 0 ∂wiener := by
    filter_upwards [inside_ae] with V hV
    have fm (b : Bool) (a c : ℝ) : Measurable fun W : Path => ENNReal.ofReal (final W (below b V) a c) :=
      (final_meas measurable_id measurable_const measurable_const measurable_const).ennreal_ofReal
    rcases atBest_cases (Mid (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> simp only [forced, h]
    · rw [← lintegral_add_left (fm _ _ _)]
      refine lintegral_congr fun W => ?_
      have hp := place_mem hl (hV [] i)
      rw [ENNReal.ofReal_add (final_nonneg (hV.below _) hp.1) (final_nonneg (hV.below _) hp.2),
        place_zero, zero_add, show V [] i*l + (1-V [] i)*l = l by ring]
    · simp
  have p1 := piece (m := m) false (ρ := fun p => p*l) (by fun_prop) (e := fun _ => 0) (fun _ _ => le_rfl)
    fun p hp => mul_pos hp.1 hl
  have p2 := piece (m := m) true (ρ := fun p => (1-p)*l) (by fun_prop) (e := fun p => p*l)
    (fun p hp => (mul_pos hp.1 hl).le) fun p hp => mul_pos (sub_pos.mpr hp.2) hl
  have hm : AEMeasurable (fun V : Tree (Fin (m+1) → ℝ) => ∫⁻ W : Path, atBest (Mid (V [])) (fun i =>
      ENNReal.ofReal (final W (below false V) 0 (0 + V [] i*l))) 0 ∂wiener) (cutLaw (m+1)) := by
    have : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path => atBest (Mid (q.1 [])) (fun i =>
        ENNReal.ofReal (final q.2 (below false q.1) 0 (0 + q.1 [] i*l))) 0 := by
      have hr : Measurable fun q : Tree (Fin (m+1) → ℝ) × Path => q.1 [] :=
        (measurable_pi_apply []).comp measurable_fst
      refine atBest_meas (fun i => hr (mid_meas i)) (fun i => (final_meas measurable_snd
        ((below_meas _).comp measurable_fst) measurable_const ?_).ennreal_ofReal) measurable_const
      exact (((measurable_pi_apply i).comp hr).mul_const l).const_add 0
    exact this.lintegral_prod_right'.aemeasurable
  rw [lintegral_congr_ae e, lintegral_add_left' hm, p1, p2, two_mul]
  congr 1
  have tm := total_meas (m+1)
  exact total_flip (fun y => total (m+1) (y*l)) m

/-- The mean cost almost satisfies the renewal equation. -/
theorem mean_step (m : ℕ) : ∃ D : ℝ, ∀ l ≥ 1,
    |meanCost (m+1) l - 2 * ∫ y in Ioo 0 1, meanCost (m+1) (y*l) * midDens m y| ≤ D * l^(3/4:ℝ) := by
  obtain ⟨D, hD⟩ := forced_error m
  refine ⟨max D 0, fun l hl => ?_⟩
  have l0 : 0 < l := by linarith
  have good : ∀ᵐ p : Path × Tree (Fin (m+1) → ℝ) ∂wiener.prod (cutLaw (m+1)), Inside p.2 :=
    Measure.quasiMeasurePreserving_snd.ae inside_ae
  have fpos {W : Path} {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) : 0 ≤ forced W V l := by
    rcases atBest_cases (Mid (V [])) with ⟨i, _, h⟩ | ⟨_, h⟩ <;> simp only [forced, h]
    · have hp := place_mem l0 (hV [] i)
      exact add_nonneg (final_nonneg (hV.below _) hp.1) (final_nonneg (hV.below _) hp.2)
    · exact le_rfl
  have fm : Measurable fun p : Path × Tree (Fin (m+1) → ℝ) => final p.1 p.2 0 l :=
    final_meas measurable_fst measurable_snd measurable_const measurable_const
  have i1 : Integrable (fun p : Path × Tree (Fin (m+1) → ℝ) => final p.1 p.2 0 l) (wiener.prod (cutLaw (m+1))) := by
    refine ⟨fm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (good.mono fun p hp => final_nonneg hp l0),
      lintegral_prod_symm _ fm.ennreal_ofReal.aemeasurable]
    exact total_lt l0
  have i3 : Integrable (fun p : Path × Tree (Fin (m+1) → ℝ) => final p.1 p.2 0 l - forced p.1 p.2 l)
      (wiener.prod (cutLaw (m+1))) := by
    refine ⟨(fm.sub (forced_meas l)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact (hD l hl).trans_lt ENNReal.ofReal_lt_top
  have i2 : Integrable (fun p : Path × Tree (Fin (m+1) → ℝ) => forced p.1 p.2 l) (wiener.prod (cutLaw (m+1))) :=
    (i1.sub i3).congr (ae_of_all _ fun p => sub_sub_cancel _ _)
  have e : ∫ p, forced p.1 p.2 l ∂wiener.prod (cutLaw (m+1)) =
      2 * ∫ y in Ioo 0 1, meanCost (m+1) (y*l) * midDens m y := by
    rw [integral_eq_lintegral_of_nonneg_ae (good.mono fun p hp => fpos hp) i2.aestronglyMeasurable,
      forced_mean l0, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    congr 1
    have tm := total_meas (m+1)
    have dm := (midDens_cont m).measurable
    have e1 : ∫ y in Ioo 0 1, meanCost (m+1) (y*l) * midDens m y =
        ∫ y in Ioo 0 1, (total (m+1) (y*l) * ENNReal.ofReal (midDens m y)).toReal :=
      setIntegral_congr_fun measurableSet_Ioo fun y hy => by
        rw [ENNReal.toReal_mul, ← (mean_ok (mul_pos hy.1 l0)).1, ENNReal.toReal_ofReal (midDens_nonneg hy).le]
    rw [e1, integral_toReal (by fun_prop)]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy =>
      ENNReal.mul_lt_top (total_lt (mul_pos hy.1 l0)) ENNReal.ofReal_lt_top)
  rw [← e, meanCost, ← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) i3.abs.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hD l hl).trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem mean_meas (M : ℕ) : Measurable (fun l => (total M l).toReal) := (total_meas M).ennreal_toReal

/-- The mean cost per unit of length converges, for every number of candidates. -/
theorem mean_converges (m : ℕ) : ∃ C, 0 ≤ C ∧ Tendsto (fun l => meanCost (m+1) l / l) atTop (𝓝 C) := by
  obtain ⟨D, hD⟩ := mean_step m
  obtain ⟨C, hC, h⟩ := ratio_limit (mid_shape m) (mean_meas (m+1)) (fun _ _ => ENNReal.toReal_nonneg)
    (fun X => ⟨X^3/12+1, fun l hl hX => ENNReal.toReal_le_of_le_ofReal (by have := hl.trans_le hX; positivity)
      ((mean_ok hl).2.trans (ENNReal.ofReal_le_ofReal (by gcongr)))⟩) (D := D) fun l hl => by
      have h1 := hD l hl
      have h0 : (0:ℝ) < l := by linarith
      rw [← (mean_ok h0).1]
      refine le_of_eq_of_le ?_ h1
      congr 3
      exact setIntegral_congr_fun measurableSet_Ioo fun y hy => by
        rw [← (mean_ok (mul_pos hy.1 h0)).1]
  refine ⟨C, hC, h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [(mean_ok hl).1]

end OracleCount.RandomCuts
