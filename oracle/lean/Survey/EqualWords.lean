import Survey.Links
import Information.Positive
import RegularSecond.AIC.Joint

/-! # Choosing the number of equal bins: the definitions

The words for `Survey/EqualBins.lean`. The second half of the file links them to the library, whose bins are closed on
the right. This makes no difference, since almost surely no observation is an edge. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ} {n m : ℕ}

/-! ## Scores and losses -/

/-- m equal bins. -/
def equalBins (m : ℕ) : Bins := (Finset.range m).image fun i : ℕ => ((i:ℝ)/m, ((i:ℝ)+1)/m)

/-- AIC, divided by 2n: minus the mean log-likelihood of the histogram with m equal bins, plus (m-1)/n. -/
def aic (n m : ℕ) (X : Sample n) : ℝ := -((∑ i, Real.log (hist X (equalBins m) (X i))) / n) + (m - 1) / n

/-- The histogram with m equal bins. If a bin is empty, it is mixed with the uniform density, which gets the weight
1/n. -/
def filled (X : Sample n) (m : ℕ) (x : ℝ) : ℝ :=
  if ∃ j < m, count X ((j:ℝ)/m, ((j:ℝ)+1)/m) = 0 then (1 - 1/n) * hist X (equalBins m) x + 1/n
  else hist X (equalBins m) x

/-- The Kullback-Leibler divergence from f to this histogram. -/
def klLoss (f : ℝ → ℝ) (n m : ℕ) (X : Sample n) : ℝ :=
  ∫ x in (0:ℝ)..1, f x * Real.log (f x / filled X m x)

/-- The histogram of the sample without the observation X i. -/
def without (X : Sample n) (i : Fin n) (B : Bins) (x : ℝ) : ℝ := ∑ e ∈ B, (Ico e.1 e.2).indicator
  (fun _ => ((Finset.univ.filter fun j => j ≠ i ∧ X j ∈ Ico e.1 e.2).card : ℝ) / ((n - 1) * (e.2 - e.1))) x

/-- Leave-one-out cross-validation for the squared loss of m equal bins. -/
def crossVal (n m : ℕ) (X : Sample n) : ℝ :=
  (∫ x in (0:ℝ)..1, hist X (equalBins m) x ^ 2) - 2 * ((∑ i, without X i (equalBins m) (X i)) / n)

/-- The squared loss of m equal bins. -/
def squareLoss (f : ℝ → ℝ) (n m : ℕ) (X : Sample n) : ℝ := loss f (hist X (equalBins m))

/-! ## What a rule costs -/

/-- R* = inf E L_m, the mean loss of the best number of bins fixed before the data. -/
def fixedNumber (f : ℝ → ℝ) (L : ∀ n, ℕ → Sample n → ℝ) (n : ℕ) : ℝ :=
  ⨅ m : {m : ℕ // 0 < m}, ∫ X, L n m X ∂samples f n

/-- E inf L_m, the mean loss of the best number of bins for the sample. -/
def bestNumber (f : ℝ → ℝ) (L : ∀ n, ℕ → Sample n → ℝ) (n : ℕ) : ℝ :=
  ∫ X, ⨅ m : {m : ℕ // 0 < m}, L n m X ∂samples f n

/-- Let K minimize the score S over all m ≥ 1, with ties broken so that the loss L at K is measurable. Then for large
n the mean loss at K is finite and larger than that of the best fixed number. In the limit it exceeds it by `a` times
what hindsight gains, and its ratio to the mean loss of hindsight tends to one. -/
def Costs (f : ℝ → ℝ) (S L : ∀ n, ℕ → Sample n → ℝ) (a : ℝ) : Prop :=
  ∀ K : ∀ n, Sample n → ℕ,
    (∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, 0 < K n X ∧ ∀ m, 0 < m → S n (K n X) X ≤ S n m X) →
    (∀ᶠ n in atTop, AEStronglyMeasurable (fun X => L n (K n X) X) (samples f n)) →
    (∀ᶠ n in atTop, Integrable (fun X => L n (K n X) X) (samples f n) ∧
      fixedNumber f L n < ∫ X, L n (K n X) X ∂samples f n) ∧
    Tendsto (fun n => ((∫ X, L n (K n X) X ∂samples f n) - fixedNumber f L n) /
      (fixedNumber f L n - bestNumber f L n)) atTop (𝓝 a) ∧
    Tendsto (fun n => (∫ X, L n (K n X) X ∂samples f n) / bestNumber f L n) atTop (𝓝 1)

/-- Condition (S) of the survey: ∫ (f'(x+t) - f'(x))² ≤ A t. It allows corners. -/
def SlopeModulus (f : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∫ x in (0:ℝ)..(1 - t), (deriv f (x + t) - deriv f x)^2 ≤ A * t

/-! ## The links to the library -/

open OracleCount.RegularSecond (UnitH1 UnitDensity bin cell Inside)
open OracleCount.RegularSecond.AIC (cells energy)
open OracleCount.RegularSecond.AIC.LogScore (masses data evaluated empirical)

/-- f on [0,1], and 0 elsewhere. -/
def cut (f : ℝ → ℝ) : ℝ → ℝ := (Icc (0:ℝ) 1).indicator f

theorem cut_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : cut f x = f x := indicator_of_mem hx _

theorem cut_int (F : ℝ → ℝ → ℝ) : ∫ x in (0:ℝ)..1, F x (cut f x) = ∫ x in (0:ℝ)..1, F x (f x) :=
  intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx
    simp only [cut_eq hx]

theorem samples_cut (f : ℝ → ℝ) (n : ℕ) : samples f n = OracleCount.RegularSecond.sampleLaw (cut f) n := by
  rw [← samples_zero (f := cut f) (fun x hx => indicator_of_notMem hx _) n]
  have : law (Icc 0 1) f = law (Icc 0 1) (cut f) :=
    withDensity_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by simp only [cut_eq hx])
  simp only [samples, this]

theorem cut_unit (hf : Density f) (hu : NotUniform f) : UnitH1 (cut f) (deriv f) := by
  have hi : IntegrableOn (fun x => deriv f x ^ 2) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf.slope
  refine ⟨fun x hx => indicator_of_notMem hx _, indicator_nonneg hf.nonneg, ?_, ?_, fun x hx => ?_, ?_⟩
  · rw [cut_int fun _ y => y]; exact hf.mass
  · exact (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).mpr hi
  · rw [cut_eq hx, cut_eq (by simp)]
    have h1 := hf.smooth.mono (c := 0) (d := x) (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
    linarith [h1.integral_deriv_eq_sub]
  · have h0 : 0 ≤ ∫ x in (0:ℝ)..1, deriv f x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    refine h0.lt_of_ne fun h => ?_
    have h1 := OracleCount.Information.J_pos hf.h1 hu
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hi.mono_set Ioc_subset_Icc_self)).mp h.symm
    rw [intervalIntegral.integral_of_le zero_le_one, integral_eq_zero_of_ae] at h1
    · exact lt_irrefl _ h1
    · filter_upwards [h2] with x hx
      have : deriv f x = 0 := by simpa using hx
      simp [this]

theorem cut_density (hf : Density f) (hu : NotUniform f) (hs : SlopeModulus f) :
    UnitDensity (cut f) (deriv f) := ⟨cut_unit hf hu, hs⟩

/-- No observation is 0, 1 or an edge of equal bins. -/
def Off (X : Sample n) : Prop := ∀ i, X i ∈ Ioo (0:ℝ) 1 ∧ ∀ m j : ℕ, X i ≠ (j:ℝ)/m

theorem off_ae (hf : Density f) (hu : NotUniform f) (n : ℕ) : ∀ᵐ X ∂samples f n, Off X := by
  have h1 := (cut_unit hf hu).isProbability
  rw [samples_cut]
  refine ae_all_iff.mpr fun i => ?_
  have h2 : ∀ᵐ x ∂(volume.withDensity fun x => ENNReal.ofReal (cut f x)), ∀ m j : ℕ, x ≠ (j:ℝ)/m :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_all_iff.mpr fun m => ae_all_iff.mpr fun j => by simp [ae_iff])
  have h3 := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => volume.withDensity
    fun x => ENNReal.ofReal (cut f x)) i).ae h2
  filter_upwards [h3, (cut_unit hf hu).ae_mem n] with X h4 h5
  exact ⟨⟨(h5 i).1, (h5 i).2.lt_of_ne (by simpa using h4 1 1)⟩, h4⟩

/-! ### One set of equal bins -/

/-- x is in (0,1) and is no edge of the m bins. -/
def Inner (m : ℕ) (x : ℝ) : Prop := x ∈ Ioo (0:ℝ) 1 ∧ ∀ j : ℕ, x ≠ (j:ℝ)/m

theorem inner_ae (m : ℕ) : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), Inner m x := by
  have h1 : ∀ᵐ x : ℝ, ∀ j : ℕ, x ≠ (j:ℝ)/m := ae_all_iff.mpr fun j => by simp [ae_iff]
  have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Ioc] with x a b c
  exact ⟨⟨c.1, c.2.lt_of_ne b⟩, a⟩

theorem bin_iff (hm : 0 < m) {x : ℝ} (hx : ∀ j : ℕ, x ≠ (j:ℝ)/m) (j : ℕ) :
    x ∈ Ico ((j:ℝ)/m) (((j:ℝ)+1)/m) ↔ bin (1/m) 0 x = (j:ℤ) := by
  rw [OracleCount.RegularSecond.bin_eq_iff (by positivity), cell, mem_Ioc, mem_Ico]
  have h1 := hx j
  have h2 := hx (j+1)
  push_cast at h2 ⊢
  rw [zero_add, zero_add, mul_one_div, mul_one_div]
  exact ⟨fun h => ⟨h.1.lt_of_ne h1.symm, h.2.le⟩, fun h => ⟨h.1.le, h.2.lt_of_ne h2⟩⟩

theorem exists_bin (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : ∃ j < m, bin (1/m) 0 x = (j:ℤ) := by
  by_contra! h
  exact OracleCount.RegularSecond.cell_outside hm (fun i hi => (h i (Finset.mem_range.mp hi)).symm)
    ((OracleCount.RegularSecond.bin_eq_iff (by positivity)).mp rfl) hx

theorem count_bin (hm : 0 < m) {X : Sample n} (hX : Off X) (j : ℕ) :
    count X ((j:ℝ)/m, ((j:ℝ)+1)/m) = OracleCount.RegularSecond.count (1/m) 0 X j := by
  unfold count OracleCount.RegularSecond.count
  congr 1
  exact Finset.filter_congr fun i _ => bin_iff hm ((hX i).2 m) j

/-- A step function takes the value of the bin. -/
theorem step_at (hm : 0 < m) {x : ℝ} (hx : Inner m x) {j : ℕ} (hj : j < m) (h : bin (1/m) 0 x = (j:ℤ))
    (a : ℝ × ℝ → ℝ) : ∑ e ∈ equalBins m, (Ico e.1 e.2).indicator (fun _ => a e) x =
      a ((j:ℝ)/m, ((j:ℝ)+1)/m) := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [equalBins, Finset.sum_image fun i _ k _ e => by
    have := (Prod.mk.inj e).1
    field_simp at this
    exact_mod_cast this]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · exact indicator_of_mem ((bin_iff hm hx.2 j).mpr h) _
  · intro i _ hij
    refine indicator_of_notMem (fun hi => hij ?_) _
    have := (bin_iff hm hx.2 i).mp hi
    rw [h] at this
    exact_mod_cast this.symm

theorem width_bin (j : ℕ) : ((j:ℝ)+1)/m - (j:ℝ)/m = 1/m := by ring

theorem hist_at (hm : 0 < m) {X : Sample n} (hX : Off X) {x : ℝ} (hx : Inner m x) :
    hist X (equalBins m) x = OracleCount.RegularSecond.hist (1/m) 0 X x := by
  obtain ⟨j, hj, h⟩ := exists_bin hm (Ioo_subset_Ioc_self hx.1)
  rw [hist, step_at hm hx hj h fun e => (count X e / (n * (e.2 - e.1)) : ℝ), OracleCount.RegularSecond.hist, h,
    count_bin hm hX, width_bin]

theorem cells_mass {j : ℕ} (hj : j < m) (X : Sample n) :
    masses (data m X) j = (OracleCount.RegularSecond.count (1/m) 0 X j : ℝ) / n := by
  simp [masses, data, hj]

/-- An integral over [0,1], bin by bin. -/
theorem integral_equal (hm : 0 < m) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (V : ℤ → ℝ) :
    ∫ x in (0:ℝ)..1, g x * V (bin (1/m) 0 x) = ∑ j ∈ Finset.range m, (∫ x in cell (1/m) 0 j, g x) * V j ∧
    IntervalIntegrable (fun x => g x * V (bin (1/m) 0 x)) volume 0 1 := by
  have hm' : (0:ℝ) < m := by positivity
  have hle (j : ℕ) : (j:ℝ)/m ≤ ((j+1:ℕ):ℝ)/m := by push_cast; gcongr; linarith
  have hc (j : ℕ) : cell (1/m) 0 (j:ℤ) = Ioc ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m) := by
    rw [cell, zero_add, zero_add, mul_one_div, mul_one_div]; push_cast; rfl
  have he (j : ℕ) : EqOn (fun x => g x * V (bin (1/m) 0 x)) (fun x => g x * V j)
      (Ioc ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m)) := fun x hx => by
    rw [← hc] at hx
    simp only [(OracleCount.RegularSecond.bin_eq_iff (by positivity)).mpr hx]
  have hi (j : ℕ) (hj : j < m) : IntervalIntegrable (fun x => g x * V (bin (1/m) 0 x)) volume
      ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle j)]
    refine IntegrableOn.congr_fun ?_ (he j).symm measurableSet_Ioc
    refine Integrable.mul_const ?_ _
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg).mono_set
      (Ioc_subset_Ioc (by positivity) ?_)
    rw [div_le_one hm']; exact_mod_cast hj
  have h0 : ((0:ℕ):ℝ)/m = 0 := by simp
  have h1 : (m:ℝ)/m = 1 := div_self hm'.ne'
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/m) hi
  have ht := IntervalIntegrable.trans_iterate (a := fun j : ℕ => (j:ℝ)/m) hi
  simp only [h0, h1] at hs ht
  refine ⟨?_, ht⟩
  rw [← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_of_le (hle j), setIntegral_congr_fun measurableSet_Ioc (he j),
    integral_mul_const, hc]

end Survey
