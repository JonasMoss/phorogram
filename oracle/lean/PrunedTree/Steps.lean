import PrunedTree.Basis

/-! # The loss of the histogram of a tree

`loss_eq` is the identity (5) in section 6 of `oracle/entries/roughness.md`: the loss is the bias of the tree and the
squared errors of its Haar coefficients. `bias_eq`: the bias is the squared distance of f from its averages on the
leaves. `loss_crude` holds for every sample. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.PrunedTree
open GeneralPilot hiding bias
variable {n : ℕ} {T : Finset (ℕ × ℕ)} {f : ℝ → ℝ} {X : Fin n → ℝ} {p : ℕ × ℕ → ℝ}

/-- The step function with the masses p on the leaves of T. -/
def step (T : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ leaves T, (Ico (bin i).1 (bin i).2).indicator (fun _ => 2^i.1 * p i) x

/-- The share of the sample in a dyadic interval. -/
def share (X : Fin n → ℝ) (i : ℕ × ℕ) : ℝ := sampleMass X (bin i).1 (bin i).2

theorem histogram_step (X : Fin n → ℝ) (T : Finset (ℕ × ℕ)) : histogram X (leafBins T) = step T (share X) := by
  funext x
  rw [histogram, leafBins, Finset.sum_image bin_inj.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sampleHeight, bin_length, div_inv_eq_mul, mul_comm]; rfl

theorem IsTree.step_sq (h : IsTree n T) (p : ℕ × ℕ → ℝ) (x : ℝ) : step T p x ^ 2 =
    ∑ i ∈ leaves T, (Ico (bin i).1 (bin i).2).indicator (fun _ => (2^i.1 * p i)^2) x := by
  by_cases hx : ∃ i ∈ leaves T, x ∈ Ico (bin i).1 (bin i).2
  · obtain ⟨i, hi, hxi⟩ := hx
    have h0 : ∀ j ∈ leaves T, j ≠ i → x ∉ Ico (bin j).1 (bin j).2 := by
      intro j hj hne hxj
      have := disjoint_left.mp (h.partition.disjoint (Finset.mem_image_of_mem _ hj) (Finset.mem_image_of_mem _ hi)
        (bin_inj.ne hne)) hxj
      exact this hxi
    rw [step, Finset.sum_eq_single_of_mem i hi fun j hj hne => indicator_of_notMem (h0 j hj hne) _,
      Finset.sum_eq_single_of_mem i hi fun j hj hne => indicator_of_notMem (h0 j hj hne) _,
      indicator_of_mem hxi, indicator_of_mem hxi]
  · push Not at hx
    rw [step, Finset.sum_eq_zero fun j hj => indicator_of_notMem (hx j hj) _,
      Finset.sum_eq_zero fun j hj => indicator_of_notMem (hx j hj) _]
    simp

theorem unit_bin {i : ℕ × ℕ} (h : Inside i) :
    unitVol.restrict (Ico (bin i).1 (bin i).2) = volume.restrict (cell i) := by
  rw [unitVol, ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0:ℝ)) (b := 1)),
    Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr (Ico_subset_Ico h.bin.1 h.bin.2),
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  rfl

theorem unit_bin_int {i : ℕ × ℕ} (h : Inside i) (g : ℝ → ℝ) :
    ∫ x, (Ico (bin i).1 (bin i).2).indicator g x ∂unitVol = ∫ x in cell i, g x := by
  rw [integral_indicator measurableSet_Ico, unit_bin h]

instance : IsProbabilityMeasure unitVol := ⟨by simp [unitVol]⟩

theorem cell_real (i : ℕ × ℕ) : volume.real (cell i) = (2^i.1)⁻¹ := by
  change volume.real (Ioc (bin i).1 (bin i).2) = _
  rw [Real.volume_real_Ioc_of_le (bin_lt i).le, bin_length]

/-- The distance of a step function from f. -/
theorem IsTree.step_loss (h : IsTree n T) (hf : MemLp f 2 unitVol) (p : ℕ × ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, (step T p x - f x)^2 =
      (∫ x in (0:ℝ)..1, f x^2) + ∑ i ∈ leaves T, 2^i.1 * (p i * p i) - 2 * ∑ i ∈ leaves T, 2^i.1 * (p i * mass f i) := by
  have hi : Integrable f unitVol := hf.integrable one_le_two
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  change ∫ x, _ ∂unitVol = (∫ x, _ ∂unitVol) + _ - _
  have e : (fun x => (step T p x - f x)^2) = fun x => f x^2 + ∑ i ∈ leaves T,
      (Ico (bin i).1 (bin i).2).indicator (fun x => (2^i.1 * p i)^2 - 2 * (2^i.1 * p i) * f x) x := by
    funext x
    have h1 := h.step_sq p x
    have h2 : ∑ i ∈ leaves T, (Ico (bin i).1 (bin i).2).indicator
        (fun x => (2^i.1 * p i)^2 - 2 * (2^i.1 * p i) * f x) x = step T p x^2 - 2 * step T p x * f x := by
      rw [h1, step, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ Ico (bin i).1 (bin i).2
      · simp only [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    rw [h2]; ring
  have hint : ∀ i, Integrable ((Ico (bin i).1 (bin i).2).indicator
      fun x => (2^i.1 * p i)^2 - 2 * (2^i.1 * p i) * f x) unitVol := fun i =>
    ((integrable_const _).sub (hi.const_mul _)).indicator measurableSet_Ico
  rw [e, integral_add hf.integrable_sq (integrable_finsetSum _ fun i _ => hint i), integral_finsetSum _ fun i _ => hint i,
    add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hl => ?_
  have hc : IntegrableOn f (cell i) := by
    rw [IntegrableOn, ← unit_bin (h.leaf hl).1]; exact hi.restrict
  have hfin : volume (cell i) ≠ ⊤ := by simp [cell]
  rw [unit_bin_int (h.leaf hl).1, integral_sub (integrableOn_const hfin) (hc.const_mul _), integral_const_mul,
    setIntegral_const, cell_real, smul_eq_mul, mass]
  have : (2:ℝ)^i.1 ≠ 0 := by positivity
  field_simp

theorem mass_adds (hf : Integrable f unitVol) : Adds (mass f) := by
  intro i hi
  have hc : IntegrableOn f (cell i) := by rw [IntegrableOn, ← unit_bin hi]; exact hf.restrict
  have e : cell i = cell (low i) ∪ cell (high i) := by
    change Ioc (bin i).1 (bin i).2 = Ioc (bin (low i)).1 (bin (low i)).2 ∪ Ioc (bin (high i)).1 (bin (high i)).2
    have h1 := bin_lt (low i)
    have h2 := bin_lt (high i)
    rw [low_snd] at *
    rw [Ioc_union_Ioc_eq_Ioc h1.le h2.le, low_fst, high_snd]
  rw [e] at hc
  rw [mass, e, setIntegral_union _ (show MeasurableSet (cell (high i)) from measurableSet_Ioc) hc.left_of_union hc.right_of_union]
  · rfl
  · rw [disjoint_left]
    intro x hx hy
    have h3 : x ≤ (bin (low i)).2 := hx.2
    rw [low_snd] at h3
    exact hy.1.not_ge h3

theorem mass_top (h1 : ∫ x in (0:ℝ)..1, f x = 1) : mass f (0,0) = 1 := by
  rw [← h1, intervalIntegral.integral_of_le zero_le_one, mass, cell]; norm_num

theorem mass_nonneg (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) {i : ℕ × ℕ} (hi : Inside i) : 0 ≤ mass f i :=
  setIntegral_nonneg measurableSet_Ioc fun x hx => h0 x
    ⟨hi.bin.1.trans (show (bin i).1 < x from hx.1).le, (show x ≤ (bin i).2 from hx.2).trans hi.bin.2⟩

theorem share_eq (X : Fin n → ℝ) (i : ℕ × ℕ) :
    share X i = (∑ k, (Ico (bin i).1 (bin i).2).indicator (fun _ => (1:ℝ)) (X k)) / n := by
  simp only [share, sampleMass, indicator_apply, mem_Ico]

theorem share_adds (X : Fin n → ℝ) : Adds (share X) := by
  intro i _
  simp only [share_eq, bin_split i, Finset.sum_add_distrib, add_div]

theorem share_nonneg (X : Fin n → ℝ) (i : ℕ × ℕ) : 0 ≤ share X i := by
  rw [share_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Nat.cast_nonneg n)

theorem share_le (X : Fin n → ℝ) (i : ℕ × ℕ) : share X i ≤ 1 := by
  rw [share_eq]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  refine (Finset.sum_le_sum fun k _ => indicator_le_self' (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) (X k)).trans ?_
  simp

theorem share_top (hn : 0 < n) (hX : ∀ k, X k ∈ Ico (0:ℝ) 1) : share X (0,0) = 1 := by
  rw [share_eq]
  have : ∀ k, X k ∈ Ico (bin (0,0)).1 (bin (0,0)).2 := by simpa [bin] using hX
  simp only [indicator_of_mem (this _)]
  have : (n:ℝ) ≠ 0 := by positivity
  simp [this]

/-- **The loss of the histogram of a tree** is its bias and the squared errors of its Haar coefficients. -/
theorem IsTree.loss_eq (h : IsTree n T) (hn : 0 < n) (hf : MemLp f 2 unitVol) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hX : ∀ k, X k ∈ Ico (0:ℝ) 1) :
    histLoss f X (leafBins T) = bias f T + ∑ i ∈ T, (haar (share X) i - coef f i)^2 := by
  have hm := mass_adds (hf.integrable one_le_two)
  rw [histLoss, histogram_step, h.step_loss hf, h.haar_sum (share_adds X) (share_adds X), h.haar_sum (share_adds X) hm,
    mass_top h1, share_top hn hX, bias, ← coef_eq]
  have : ∑ i ∈ T, (haar (share X) i - coef f i)^2 = ∑ i ∈ T, haar (share X) i * haar (share X) i +
      ∑ i ∈ T, coef f i^2 - 2 * ∑ i ∈ T, haar (share X) i * coef f i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- **The bias of a tree** is the squared distance of f from its averages on the leaves. -/
theorem IsTree.bias_eq (h : IsTree n T) (hf : MemLp f 2 unitVol) (h1 : ∫ x in (0:ℝ)..1, f x = 1) :
    ∫ x in (0:ℝ)..1, (step T (mass f) x - f x)^2 = bias f T := by
  have hm := mass_adds (hf.integrable one_le_two)
  rw [h.step_loss hf, h.haar_sum hm hm, mass_top h1, bias, ← coef_eq]
  simp only [← pow_two]; ring

theorem IsTree.bias_nonneg (h : IsTree n T) (hf : MemLp f 2 unitVol) (h1 : ∫ x in (0:ℝ)..1, f x = 1) :
    0 ≤ bias f T := by
  rw [← h.bias_eq hf h1]
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

/-- A bound of the loss for every sample. -/
theorem IsTree.loss_crude (h : IsTree n T) (hn : 0 < n) (hf : MemLp f 2 unitVol) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (X : Fin n → ℝ) : histLoss f X (leafBins T) ≤ 2 * n^2 + ∫ x in (0:ℝ)..1, f x^2 := by
  rw [histLoss, histogram_step, h.step_loss hf]
  have h2 : 0 ≤ ∑ i ∈ leaves T, 2^i.1 * (share X i * mass f i) := Finset.sum_nonneg fun i hi =>
    mul_nonneg (by positivity) (mul_nonneg (share_nonneg X i) (mass_nonneg h0 (h.leaf hi).1))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : ∑ i ∈ leaves T, 2^i.1 * (share X i * share X i) ≤ ∑ i ∈ leaves T, 2 * (n:ℝ)^2 * share X i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h4 : (2:ℝ)^i.1 ≤ 2 * (n:ℝ)^2 := by
      rcases (h.leaf hi).2 with rfl | h4
      · norm_num; nlinarith
      · exact_mod_cast h4
    have h5 := share_nonneg X i
    exact mul_le_mul h4 (mul_le_of_le_one_left h5 (share_le X i)) (by positivity) (by positivity)
  have h4 : ∑ i ∈ leaves T, share X i = share X (0,0) := by
    rw [h.sum_leaves, Finset.sum_eq_zero fun i hi => by rw [share_adds X i (h i hi).1.1]; ring, add_zero]
  rw [← Finset.mul_sum, h4] at h3
  have h5 := mul_le_mul_of_nonneg_left (share_le X (0,0)) (show (0:ℝ) ≤ 2 * (n:ℝ)^2 by positivity)
  linarith

end OracleCount.PrunedTree
