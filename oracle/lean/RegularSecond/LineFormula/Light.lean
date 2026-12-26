module

public import RegularSecond.LineFormula.Var
public import RegularSecond.LineFormula.Domain
public import RegularSecond.Upper.Core

/-! # The deviation of the loss, split at a finite set of bins

The loss minus the risk is $(n^2h)^{-1}$ times the centred sum of the squared counts. What a finite
set of bins J leaves out has second moment $(n^2h)^{-2}(4n^2\sum_{j\notin J}p_j^2+8n)$ at most. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula
open Upper

variable {f : ℝ → ℝ} {h a : ℝ} {n : ℕ}

/-- The centred count of a bin. -/
theorem dev_cell (hf : WeakDensity f) (hh : 0 < h) (X : Fin n → ℝ) (j : ℤ) :
    dev (dlaw f) (cell h a j) X = count h a X j - n * mass f h a j := by
  rw [dev, count_eq_sum, dlaw_real_weak hf (measurableSet_cell h a j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : X i ∈ cell h a j
  · rw [ite_eq_left hx, ite_eq_left ((bin_eq_iff hh).mpr hx)]
  · rw [ite_eq_right hx, ite_eq_right fun h' => hx ((bin_eq_iff hh).mp h')]

/-- **The deviation of the loss.** -/
theorem hasSum_dev (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) :
    HasSum (fun j => 1 / (n ^ 2 * h) * (dev (dlaw f) (cell h a j) X ^ 2 -
      n * (dlaw f).real (cell h a j) * (1 - (dlaw f).real (cell h a j))))
      (loss f h a X - risk f n h a) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := noise_eq_tsum (a := a) hh hf.sq X
  have h2 := (hasSum_mass (a := a) hh hf.integrable).mul_left (1 / (n * h))
  have h3 := (summable_mass_sq (a := a) hh hf.sq).hasSum.mul_left (1 / (n * h))
  rw [hf.mass] at h2
  convert h1.sub (h2.sub h3) using 1
  · ext j
    rw [dev_cell hf hh, dlaw_real_weak hf (measurableSet_cell h a j)]
    change _ = _ - (1 / (n * h) * mass f h a j - _)
    rw [show ∫ x in cell h a j, f x = mass f h a j from rfl]
    field_simp
  · rw [loss_eq hh hf.sq, risk_eq_weak hf hh hn]; ring

theorem sq2_sub {J K : Finset ℤ} (hJK : J ⊆ K) (ν : Measure ℝ) (S : ℤ → Set ℝ) (X : Fin n → ℝ) :
    sq2 ν (K \ J) S X = sq2 ν K S X - sq2 ν J S X := by
  classical
  simp only [sq2]; rw [← Finset.sum_sdiff hJK]; ring

/-- What the bins J leave out. -/
def rest (f : ℝ → ℝ) (h a : ℝ) (J : Finset ℤ) (X : Fin n → ℝ) : ℝ :=
  loss f h a X - risk f n h a - 1 / (n ^ 2 * h) * sq2 (dlaw f) J (cell h a) X

theorem measurable_rest (hf : WeakDensity f) (hh : 0 < h) (J : Finset ℤ) :
    Measurable fun X : Fin n → ℝ => rest f h a J X :=
  ((measurable_loss hh hf.sq n).sub_const _).sub
    ((measurable_sq2 (measurableSet_cell h a)).const_mul _)

/-- **The second moment of the rest.** -/
theorem rest_sq (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) (J : Finset ℤ) {P : ℝ}
    (hP : ∀ K : Finset ℤ, Disjoint K J → ∑ j ∈ K, (dlaw f).real (cell h a j) ^ 2 ≤ P) :
    Integrable (fun X : Fin n → ℝ => rest f h a J X ^ 2) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, rest f h a J X ^ 2 ∂sampleLaw f n ≤
      (1 / (n ^ 2 * h)) ^ 2 * (4 * n ^ 2 * P + 8 * n) := by
  classical
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  have hp' := hf.isProbability_sample n
  set c := 1 / ((n:ℝ) ^ 2 * h)
  set b := c ^ 2 * (4 * n ^ 2 * P + 8 * n)
  have hP0 : 0 ≤ P := by simpa using hP ∅ (by simp)
  have hb : 0 ≤ b := by positivity
  let K (m : ℕ) : Finset ℤ := Finset.Icc (-(m:ℤ)) m
  have hK : Tendsto K atTop atTop := tendsto_atTop_finset_of_monotone
    (fun i j hij => Finset.Icc_subset_Icc (by omega) (by omega)) fun x =>
      ⟨x.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let g (m : ℕ) (X : Fin n → ℝ) : ℝ := (c * sq2 (dlaw f) (K m \ J) (cell h a) X) ^ 2
  have lim (X : Fin n → ℝ) : Tendsto (fun m => g m X) atTop (𝓝 (rest f h a J X ^ 2)) := by
    have h1 := ((hasSum_dev (a := a) hf hh hn X).comp hK).sub_const
      (c * sq2 (dlaw f) J (cell h a) X)
    refine Tendsto.pow (h1.congr' ?_) 2
    filter_upwards [hK.eventually (eventually_ge_atTop J)] with m hm
    rw [sq2_sub hm, mul_sub]
    simp only [Function.comp_def, sq2, Finset.mul_sum]; rfl
  have hd : ∀ (L : Finset ℤ), ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (cell h a i) (cell h a j) :=
    fun _ i _ j _ hij => cell_disjoint hh hij
  have hgm (m) : Measurable (g m) :=
    ((measurable_sq2 (measurableSet_cell h a)).const_mul c).pow_const 2
  have hgi (m) : Integrable (g m) (sampleLaw f n) := by
    refine int_bdd (hgm m) ((|c| * ((K m \ J).card * (2 * (n:ℝ) ^ 2 + n))) ^ 2) fun X => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (sq2_abs_le _) (abs_nonneg _)
  have hgb (m) : ∫ X, g m X ∂sampleLaw f n ≤ b := by
    simp only [g, mul_pow]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 := (sq2_moments (ν := dlaw f) (J := K m \ J) (measurableSet_cell h a) (hd _) n).2
    refine h1.trans ?_
    have := hP (K m \ J) Finset.sdiff_disjoint
    gcongr
  have hl : ∫⁻ X, ENNReal.ofReal (rest f h a J X ^ 2) ∂sampleLaw f n ≤ ENNReal.ofReal b := by
    calc _ = ∫⁻ X, liminf (fun m => ENNReal.ofReal (g m X)) atTop ∂sampleLaw f n := by
          refine lintegral_congr fun X => ?_
          exact ((ENNReal.tendsto_ofReal (lim X)).liminf_eq).symm
      _ ≤ liminf (fun m => ∫⁻ X, ENNReal.ofReal (g m X) ∂sampleLaw f n) atTop :=
          lintegral_liminf_le fun m => (hgm m).ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal b) atTop := by
          refine liminf_le_liminf (.of_forall fun m => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hgi m) (.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hgb m)
      _ = _ := by simp
  have hm := (measurable_rest (n := n) (a := a) hf hh J).pow_const 2
  have hi : Integrable (fun X : Fin n → ℝ => rest f h a J X ^ 2) (sampleLaw f n) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)] at hl
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp hl

/-- Squared bin masses. -/
theorem mass_sq_sum_le (hf : WeakDensity f) (hh : 0 < h) (K : Finset ℤ) :
    ∑ j ∈ K, (dlaw f).real (cell h a j) ^ 2 ≤ h * ∫ x, f x ^ 2 := by
  have h1 : ∀ j, (dlaw f).real (cell h a j) = mass f h a j := fun j =>
    dlaw_real_weak hf (measurableSet_cell h a j)
  simp_rw [h1]
  refine ((summable_mass_sq (a := a) hh hf.sq).sum_le_tsum K fun _ _ => sq_nonneg _).trans ?_
  rw [← integral_avg_sq hh hf.sq]
  exact mul_le_mul_of_nonneg_left (integral_avg_sq_le hh hf.sq) hh.le

/-- The loss of one grid. -/
theorem loss_var (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => (loss f h a X - risk f n h a) ^ 2) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, (loss f h a X - risk f n h a) ^ 2 ∂sampleLaw f n ≤
      (1 / (n ^ 2 * h)) ^ 2 * (4 * n ^ 2 * (h * ∫ x, f x ^ 2) + 8 * n) := by
  have := rest_sq (a := a) hf hh hn ∅ fun K _ => mass_sq_sum_le hf hh K
  simpa [rest, sq2] using this

/-- The bins that expect at least l observations. -/
def heavy (f : ℝ → ℝ) (n : ℕ) (l h a : ℝ) : Set ℤ := {j | l ≤ n * (dlaw f).real (cell h a j)}

theorem heavy_finite (hf : WeakDensity f) {l : ℝ} (hl : 0 < l) (hh : 0 < h) :
    (heavy f n l h a).Finite := by
  have h1 : ∀ j, (dlaw f).real (cell h a j) = mass f h a j := fun j =>
    dlaw_real_weak hf (measurableSet_cell h a j)
  have h2 := ((hasSum_mass (a := a) hh hf.integrable).summable.mul_left (n:ℝ)).tendsto_cofinite_zero
  have h3 := h2.eventually (gt_mem_nhds hl)
  refine Set.Finite.subset (Filter.eventually_cofinite.mp h3) fun j hj => ?_
  simp only [heavy, h1, mem_ofPred_eq] at hj ⊢
  exact not_lt.mpr hj

open Classical in
/-- The same as a finite set (empty if it is infinite, which does not happen). -/
def heavyF (f : ℝ → ℝ) (n : ℕ) (l h a : ℝ) : Finset ℤ :=
  if H : (heavy f n l h a).Finite then H.toFinset else ∅

theorem mem_heavyF (hf : WeakDensity f) {l : ℝ} (hl : 0 < l) (hh : 0 < h) {j : ℤ} :
    j ∈ heavyF f n l h a ↔ l ≤ n * (dlaw f).real (cell h a j) := by
  rw [heavyF, dite_eq_left (heavy_finite hf hl hh)]; simp [heavy]

/-- Light bins have a small sum of squares. -/
theorem light_sq_sum (hf : WeakDensity f) {l : ℝ} (hl : 0 < l) (hh : 0 < h) (hn : 0 < n)
    (K : Finset ℤ) (hK : Disjoint K (heavyF f n l h a)) :
    ∑ j ∈ K, (dlaw f).real (cell h a j) ^ 2 ≤ l / n := by
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc _ ≤ ∑ j ∈ K, l / n * (dlaw f).real (cell h a j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := Finset.disjoint_left.mp hK hj
        rw [mem_heavyF hf hl hh, not_le] at h1
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        rw [le_div_iff₀ hn', mul_comm]; exact h1.le
    _ ≤ l / n * 1 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mass_sum_le (measurableSet_cell h a)
          fun i _ j _ hij => cell_disjoint hh hij) (by positivity)
    _ = _ := mul_one _

/-- **The light bins.** -/
theorem light_var (hf : WeakDensity f) {l : ℝ} (hl : 1 ≤ l) (hh : 0 < h) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => rest f h a (heavyF f n l h a) X ^ 2) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, rest f h a (heavyF f n l h a) X ^ 2 ∂sampleLaw f n ≤
      12 * l * (1 / h) ^ 2 / n ^ 3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := rest_sq (a := a) hf hh hn _ (light_sq_sum (l := l) hf (by linarith) hh hn)
  refine ⟨h1, h2.trans ?_⟩
  calc _ ≤ (1 / ((n:ℝ) ^ 2 * h)) ^ 2 * (4 * n ^ 2 * (l / n) + 8 * (n * l)) := by
        gcongr; exact le_mul_of_one_le_right hn'.le hl
    _ = _ := by field_simp; ring

end OracleCount.RegularSecond.LineFormula
