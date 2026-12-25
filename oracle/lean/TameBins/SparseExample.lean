module

public import TameBins.SparseMain

/-!
# The sparse law for `1/(x log x (log log x)²)`: about `√e / 2 * n / log n` bins
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open Real (exp log)

theorem logLog_tail {A : ℝ} (hA : exp (exp 1) ≤ A) :
    (law logLog).real (Ici A) = (log (log A))⁻¹ := by
  have hd := logLog_density
  have key : ∀ x ∈ Ici A, HasDerivAt (fun x => -(log (log x))⁻¹)
      (1 / (x * log x * log (log x) ^ 2)) x := fun x hx => by
    obtain ⟨h0, h1, h2⟩ := logLog_facts (hA.trans hx)
    have h1' : 0 < log x := (Real.exp_pos 1).trans_le h1
    have h2' : 0 < log (log x) := one_pos.trans_le h2
    refine ((((Real.hasDerivAt_log h1'.ne').comp x (Real.hasDerivAt_log h0.ne')).inv
      h2'.ne').neg).congr_deriv ?_
    simp only [Function.comp]
    field_simp
  have lim : Tendsto (fun x => -(log (log x))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' key (fun x hx => by
    obtain ⟨h0, h1, h2⟩ := logLog_facts (hA.trans (le_of_lt hx))
    have h1' : 0 < log x := (Real.exp_pos 1).trans_le h1
    positivity) lim
  have e : (law logLog).real (Ici A) = ∫ x in Ici A, logLog x := hd.real_eq measurableSet_Ici
  rw [e, integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi
    (fun x hx => logLog_of_mem (hA.trans (le_of_lt hx))), h]
  ring

/-- The far places hold the mass `1 / log n` up to smaller terms. -/
theorem logLog_farMass : ∀ᶠ n : ℕ in atTop, (log n)⁻¹ ≤ farMass logLog n ∧
    farMass logLog n ≤ (log n - 2 * log (log n))⁻¹ := by
  have hp : poles logLog = ∅ := poles_eq_empty logLog_le
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun u : ℝ => u - 2 * log u) atTop atTop := by
    have h := (Real.isLittleO_log_id_atTop).bound (show (0 : ℝ) < 1 / 4 by norm_num)
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    filter_upwards [h, eventually_ge_atTop 1] with u hu h1
    simp only [id, Real.norm_eq_abs] at hu ⊢
    rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (by linarith)] at hu
    linarith
  filter_upwards [hl.eventually_ge_atTop (exp 1), (hs.comp hl).eventually_ge_atTop (exp 1),
    eventually_gt_atTop 0] with n h1 h2 hn
  simp only [Function.comp] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : (1 : ℝ) ≤ exp 1 := Real.one_le_exp zero_le_one
  have hL : 0 < log n := by linarith
  have hexp : exp 1 ≤ (n : ℝ) := by
    rw [← Real.exp_log hn']; exact Real.exp_le_exp.2 (e1.trans h1)
  have hfin := logLog_density.tail
  have hfin' : IsProbabilityMeasure (law logLog) := hfin
  have hset : ∀ x, x ∈ {x | n * (Metric.infDist x (insert 0 (poles logLog)) * logLog x) ≤ 1} ↔
      n * (|x| * logLog x) ≤ 1 := fun x => by simp [hp, Metric.infDist_singleton]
  constructor
  · have hA : exp (exp 1) ≤ exp n := Real.exp_le_exp.2 hexp
    have h := logLog_tail hA
    rw [Real.log_exp] at h
    rw [← h]
    refine measureReal_mono fun x hx => (hset x).2 ?_
    obtain ⟨g0, g1, g2⟩ := logLog_facts (hA.trans hx)
    have g3 : (n : ℝ) ≤ log x := by rwa [Real.le_log_iff_exp_le g0]
    have g1' : 0 < log x := hn'.trans_le g3
    rw [logLog_of_mem (hA.trans hx), abs_of_pos g0]
    have : (n : ℝ) * (x * (1 / (x * log x * log (log x) ^ 2))) = n / (log x * log (log x) ^ 2) := by
      field_simp
    rw [this, div_le_one (by positivity)]
    exact g3.trans (le_mul_of_one_le_right g1'.le (one_le_pow₀ g2))
  · set v := (n : ℝ) / log n ^ 2 with hv
    have hv0 : 0 < v := by positivity
    have hlv : log v = log n - 2 * log (log n) := by
      rw [hv, Real.log_div hn'.ne' (by positivity), Real.log_pow]; norm_num
    have hve : exp 1 ≤ v := by
      rw [← Real.exp_log hv0, hlv]; exact Real.exp_le_exp.2 (e1.trans h2)
    have hA : exp (exp 1) ≤ exp v := Real.exp_le_exp.2 hve
    have h := logLog_tail hA
    rw [Real.log_exp, hlv] at h
    rw [← h]
    have hz : law logLog {x | logLog x = 0} = 0 := by
      rw [law, withDensity_apply_eq_zero' (by
        exact (logLog_density.integrable.aestronglyMeasurable.aemeasurable).ennreal_ofReal)]
      refine measure_mono_null (t := ∅) ?_ (by simp)
      rintro x ⟨a, b⟩
      simp only [mem_ofPred_eq] at a b
      simp [b] at a
    have hsub : {x | n * (Metric.infDist x (insert 0 (poles logLog)) * logLog x) ≤ 1} ⊆
        Ici (exp v) ∪ {x | logLog x = 0} := fun x hx => by
      have hx := (hset x).1 hx
      by_cases hm : x ∈ Ici (exp (exp 1))
      swap
      · exact .inr (indicator_of_notMem hm _)
      left
      by_contra hc
      obtain ⟨g0, g1, g2⟩ := logLog_facts hm
      have g1' : 0 < log x := (Real.exp_pos 1).trans_le g1
      have g4 : log x < v := by rwa [Real.log_lt_iff_lt_exp g0, ← not_le]
      have g5 : log (log x) ≤ log n := by
        have : v ≤ n := div_le_self hn'.le (one_le_pow₀ (e1.trans h1))
        exact Real.log_le_log g1' (g4.le.trans this)
      rw [logLog_of_mem hm, abs_of_pos g0] at hx
      have : (n : ℝ) * (x * (1 / (x * log x * log (log x) ^ 2))) =
          n / (log x * log (log x) ^ 2) := by
        field_simp
      rw [this, div_le_one (by positivity)] at hx
      have g6 : log x * log (log x) ^ 2 < v * log n ^ 2 :=
        mul_lt_mul g4 (by gcongr) (by positivity) hv0.le
      have g7 : v * log n ^ 2 = n := by rw [hv]; field_simp
      linarith
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    simp [Measure.real, hz]

theorem logLog_farMass_limit :
    Tendsto (fun n : ℕ => farMass logLog n * log n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun u : ℝ => (1 - 2 * (log u / u))⁻¹) atTop (𝓝 1) := by
    have h := (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
    simpa using ((h.const_mul 2).const_sub 1).inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h0.comp hl) ?_ ?_
  · filter_upwards [logLog_farMass, hl.eventually_gt_atTop 0] with n h h1
    calc (1 : ℝ) = (log n)⁻¹ * log n := (inv_mul_cancel₀ h1.ne').symm
      _ ≤ _ := by gcongr; exact h.1
  · filter_upwards [logLog_farMass, hl.eventually_gt_atTop 0] with n h h1
    calc farMass logLog n * log n ≤ (log n - 2 * log (log n))⁻¹ * log n := by gcongr; exact h.2
      _ = _ := by
        simp only [Function.comp]
        rw [show 1 - 2 * (log (log n) / log n) = (log n - 2 * log (log n)) / log n by
          field_simp, inv_div, div_eq_mul_inv, mul_comm]

/-- **An example with an explicit rate.** For the density `1/(x log x (log log x)²)` all best
histograms have about `√e / 2 * n / log n` bins, and 91 percent of them hold one observation. -/
theorem logLog_sparse {ε : ℝ} (hε : 0 < ε) : Likely logLog (Ici (exp (exp 1))) fun n c =>
    |(c.length : ℝ) / (n / log n) - √(exp 1) / 2| ≤ ε ∧
    ∑' k, |share c (k + 1) - sparse (k + 1)| ≤ ε := by
  obtain ⟨hs, hg, -, hD, -⟩ := logLog_inClass
  set γ := √(exp 1) / 2 with hγ
  have hγ0 : 0 < γ := by positivity
  set η := min ε (ε / (2 * (γ + ε + 1))) with hη
  have hη0 : 0 < η := by positivity
  have h := sparse_law logLog _ hs hg hD logLog_index η hη0
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfin' : IsProbabilityMeasure (law logLog) := logLog_density.tail
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ h
  filter_upwards [(Metric.tendsto_nhds.1 logLog_farMass_limit) η hη0,
    hl.eventually_gt_atTop 0, eventually_gt_atTop 0, logLog_farMass] with n h1 h2 h3 h4
  have h3' : (0 : ℝ) < n := by exact_mod_cast h3
  have hF : 0 < farMass logLog n := (inv_pos.2 h2).trans_le h4.1
  have : IsProbabilityMeasure (samples logLog n) := by unfold samples; infer_instance
  refine measureReal_mono fun X hX hc => hX ⟨hc.1, fun c hc' => ?_⟩
  obtain ⟨a, b⟩ := hc.2 c hc'
  refine ⟨?_, b.trans (min_le_left _ _)⟩
  set r := (c.length : ℝ) / (n * farMass logLog n) with hr
  set q := farMass logLog n * log n with hq
  have e : (c.length : ℝ) / (n / log n) = r * q := by rw [hr, hq]; field_simp
  rw [Real.dist_eq] at h1
  have hη1 : η ≤ ε := min_le_left _ _
  have hη2 : η * (2 * (γ + ε + 1)) ≤ ε := by
    have := min_le_right ε (ε / (2 * (γ + ε + 1)))
    rwa [← hη, le_div_iff₀ (by positivity)] at this
  have hr1 : |r| ≤ γ + ε := by
    have := abs_le.1 a
    rw [abs_le]; constructor <;> linarith
  show |(c.length : ℝ) / (n / log n) - γ| ≤ ε
  rw [e]
  calc |r * q - γ| = |r * (q - 1) + (r - γ)| := by ring_nf
    _ ≤ |r| * |q - 1| + |r - γ| := (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ (γ + ε) * η + η := by gcongr
    _ ≤ ε := by nlinarith

end TameBins
