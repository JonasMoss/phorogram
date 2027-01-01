import Survey.EqualWords
import RegularSecond.AIC.LogCosts
import RegularSecond.AIC.Squared

/-! # Choosing the number of equal bins

Theorems 6.1 and 6.2 of oracle/survey.md. AIC and cross-validation choose the number m of equal bins from the sample.
How much worse is this than the best fixed m, and than the best m for the sample? The definitions are in
`Survey/EqualWords.lean`.

* `aic_cost`: for AIC and the Kullback-Leibler loss, half of what hindsight gains.
* `cross_cost`: for cross-validation and the squared loss, a share of at least 1/2 that depends on f. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ} {n m : ℕ}

open OracleCount.RegularSecond (UnitH1 UnitDensity bin cell Inside)
open OracleCount.RegularSecond.AIC (cells energy)
open OracleCount.RegularSecond.AIC.LogScore (masses data evaluated empirical mixed)

/-! ## The scores and losses are those of the library -/

theorem Off.inside {X : Sample n} (hX : Off X) : Inside X := fun i => Ioo_subset_Ioc_self (hX i).1

theorem Off.inner {X : Sample n} (hX : Off X) (m : ℕ) (i : Fin n) : Inner m (X i) := ⟨(hX i).1, (hX i).2 m⟩

theorem aic_eq (hm : 0 < m) {X : Sample n} (hX : Off X) :
    aic n m X = OracleCount.RegularSecond.AIC.LogScore.classical m X := by
  have h1 := OracleCount.RegularSecond.AIC.by_cell hm hX.inside fun j =>
    Real.log ((OracleCount.RegularSecond.count (1/m) 0 X j : ℝ) / (n * (1/m)))
  have h2 (i : Fin n) : Real.log (hist X (equalBins m) (X i)) = Real.log
      ((OracleCount.RegularSecond.count (1/m) 0 X (bin (1/m) 0 (X i)) : ℝ) / (n * (1/m))) := by
    rw [hist_at hm hX (hX.inner m i)]; rfl
  rw [aic, OracleCount.RegularSecond.AIC.LogScore.classical, OracleCount.RegularSecond.AIC.LogScore.train]
  simp only [h2, ← h1, Finset.sum_div, empirical, Bool.false_eq_true, ite_false]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [cells_mass (Finset.mem_range.mp hj), cells]
  have e : (OracleCount.RegularSecond.count (1/m) 0 X j : ℝ) / (n * (1/m)) =
      m * ((OracleCount.RegularSecond.count (1/m) 0 X j : ℝ) / n) := by
    have hm' : (m:ℝ) ≠ 0 := by positivity
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · field_simp
  rw [e]; ring

theorem square_eq (hm : 0 < m) {X : Sample n} (hX : Off X) :
    squareLoss f n m X = OracleCount.RegularSecond.lossAt (cut f) m X := by
  rw [OracleCount.RegularSecond.lossAt, OracleCount.RegularSecond.loss,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 0 1) fun x hx => ?_,
    integral_Icc_eq_integral_Ioc, squareLoss, loss, intervalIntegral.integral_of_le zero_le_one]
  · refine integral_congr_ae ((inner_ae m).mono fun x hx => ?_)
    dsimp only
    rw [hist_at hm hX hx, cut_eq (Ioo_subset_Icc_self hx.1)]
  · have h1 : OracleCount.RegularSecond.count (1/m) 0 X (bin (1/m) 0 x) = 0 := by
      refine OracleCount.RegularSecond.count_outside hm hX.inside fun j hj h => hx ?_
      have h2 := (OracleCount.RegularSecond.bin_eq_iff (by positivity)).mp h.symm
      have hm' : (0:ℝ) < m := by positivity
      have h3 : (j:ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
      rw [cell, mem_Ioc, zero_add, zero_add, mul_one_div, mul_one_div] at h2
      push_cast at h2
      exact ⟨(by positivity : (0:ℝ) ≤ (j:ℝ)/m).trans h2.1.le, h2.2.trans ((div_le_one hm').mpr h3)⟩
    rw [OracleCount.RegularSecond.hist, h1, cut, indicator_of_notMem hx]; simp

theorem cross_eq (hm : 0 < m) (hn : 1 < n) {X : Sample n} (hX : Off X) :
    crossVal n m X = OracleCount.RegularSecond.AIC.lscv m X := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [OracleCount.RegularSecond.AIC.leave_one_out hm hn hX.inside, crossVal]
  congr 1
  · have h := (integral_equal hm (g := fun _ => 1) intervalIntegrable_const fun j =>
      ((OracleCount.RegularSecond.count (1/m) 0 X j : ℝ) / (n * (1/m)))^2).1
    have e : ∫ x in (0:ℝ)..1, hist X (equalBins m) x ^ 2 = ∫ x in (0:ℝ)..1, 1 *
        ((OracleCount.RegularSecond.count (1/m) 0 X (bin (1/m) 0 x) : ℝ) / (n * (1/m)))^2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae ((inner_ae m).mono fun x hx => ?_)
      dsimp only
      rw [hist_at hm hX hx, one_mul]; rfl
    rw [e, h, energy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : ∫ _ in cell (1/m) 0 (j:ℤ), (1:ℝ) = 1/m := by
      have h4 : (0:ℝ) + (j:ℤ) * (1/m) ≤ 0 + ((j:ℤ) + 1) * (1/m) := by
        gcongr; linarith
      rw [cell, ← intervalIntegral.integral_of_le h4, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [h3, cells]; field_simp
  · rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨j, hj, h⟩ := exists_bin hm (hX.inside i)
    have h1 : (Finset.univ.filter fun k => k ≠ i ∧ X k ∈ Ico ((j:ℝ)/m) (((j:ℝ)+1)/m)).card + 1 =
        OracleCount.RegularSecond.count (1/m) 0 X j := by
      have hi := (bin_iff hm (hX.inner m i).2 j).mpr h
      rw [← count_bin hm hX, count, ← Finset.card_insert_of_notMem (a := i) (by simp)]
      congr 1
      ext k
      by_cases hk : k = i
      · subst hk; simpa using hi
      · simp [hk]
    rw [without, step_at hm (hX.inner m i) hj h fun e =>
      ((Finset.univ.filter fun k => k ≠ i ∧ X k ∈ Ico e.1 e.2).card : ℝ) / ((n - 1) * (e.2 - e.1)), h, ← h1, width_bin]
    push_cast
    have h2 : (n:ℝ) - 1 ≠ 0 := by
      have : (1:ℝ) < n := by exact_mod_cast hn
      linarith
    field_simp
    ring

theorem kl_eq (hf : Density f) {ε : ℝ} (hε : 0 < ε) (hb : ∀ x ∈ Icc (0:ℝ) 1, ε ≤ f x) (hm : 0 < m) (hn : 0 < n)
    {X : Sample n} (hX : Off X) :
    klLoss f n m X = OracleCount.RegularSecond.AIC.LogScore.kl (cut f) m X := by
  have hm' : (0:ℝ) < m := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have hc : ContinuousOn f (Icc 0 1) := by simpa using hf.smooth.continuousOn
  let u := masses (data m X)
  have hu (j : ℕ) : 0 ≤ u j := by simp only [u, masses]; split <;> positivity
  have hw (j : ℕ) (hj : j < m) : 0 < evaluated n m u j := by
    unfold evaluated mixed
    split_ifs with h
    · have : (1:ℝ)/n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
      have := mul_nonneg (sub_nonneg.mpr this) (hu j)
      positivity
    · exact (hu j).lt_of_ne fun h1 => h ⟨j, Finset.mem_range.mpr hj, h1.symm⟩
  have hfill {x : ℝ} (hx : Inner m x) {j : ℕ} (hj : j < m) (h : bin (1/m) 0 x = (j:ℤ)) :
      filled X m x = m * evaluated n m u j := by
    have h1 : hist X (equalBins m) x = m * u j := by
      rw [hist_at hm hX hx, OracleCount.RegularSecond.hist, h,
        show u j = _ from cells_mass hj X]
      field_simp
    have h2 : (∃ i < m, count X ((i:ℝ)/m, ((i:ℝ)+1)/m) = 0) ↔ ∃ i ∈ Finset.range m, u i = 0 := by
      refine exists_congr fun i => ?_
      rw [Finset.mem_range]
      refine and_congr_right fun hi => ?_
      rw [count_bin hm hX, show u i = _ from cells_mass hi X, div_eq_zero_iff, Nat.cast_eq_zero]
      simp [hn.ne']
    unfold filled evaluated mixed
    rw [h1]
    by_cases h3 : ∃ i ∈ Finset.range m, u i = 0
    · rw [ite_eq_left (h2.mpr h3), ite_eq_left h3]; field_simp
    · rw [ite_eq_right (fun h => h3 (h2.mp h)), ite_eq_right h3]
  have hi : IntervalIntegrable f volume 0 1 := hf.smooth.continuousOn.intervalIntegrable
  obtain ⟨h1, h2⟩ := integral_equal hm hi fun k => Real.log (m * evaluated n m u k.toNat)
  have h3 : IntervalIntegrable (fun x => f x * Real.log (f x)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hc.mul (hc.log fun x hx => (hε.trans_le (hb x hx)).ne')
  have h4 : klLoss f n m X = ∫ x in (0:ℝ)..1, (f x * Real.log (f x) -
      f x * Real.log (m * evaluated n m u (bin (1/m) 0 x).toNat)) := by
    rw [klLoss, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ((inner_ae m).mono fun x hx => ?_)
    obtain ⟨j, hj, h⟩ := exists_bin hm (Ioo_subset_Ioc_self hx.1)
    dsimp only
    rw [hfill hx hj h, h, Int.toNat_natCast, Real.log_div (hε.trans_le (hb x (Ioo_subset_Icc_self hx.1))).ne'
      (mul_pos hm' (hw j hj)).ne', mul_sub]
  rw [h4, intervalIntegral.integral_sub h3 h2, h1, OracleCount.RegularSecond.AIC.LogScore.kl,
    cut_int fun _ y => y * Real.log y, OracleCount.RegularSecond.AIC.LogScore.test, empirical, sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Int.toNat_natCast, OracleCount.RegularSecond.pr, OracleCount.RegularSecond.mass]
  congr 1
  refine setIntegral_congr_fun (by rw [cell]; exact measurableSet_Ioc) fun x hx => (cut_eq ?_).symm
  by_contra hx'
  have hjm : (j:ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
  rw [cell, mem_Ioc, zero_add, zero_add, mul_one_div, mul_one_div] at hx
  push_cast at hx
  exact hx' ⟨(by positivity : (0:ℝ) ≤ (j:ℝ)/m).trans hx.1.le, hx.2.trans ((div_le_one hm').mpr hjm)⟩

/-- The law of the costs, in the words of the library. -/
theorem costs_of (hf : Density f) (hu : NotUniform f) {S L : ∀ n, ℕ → Sample n → ℝ}
    {S' L' : OracleCount.RegularSecond.AIC.Contrast} {a : ℝ}
    (hS : ∀ᶠ n in atTop, ∀ X : Sample n, Off X → ∀ m, 0 < m → S n m X = S' m X)
    (hL : ∀ᶠ n in atTop, ∀ X : Sample n, Off X → ∀ m, 0 < m → L n m X = L' m X)
    (h : OracleCount.RegularSecond.AIC.CostLaw (cut f) S' L'
      (fun n => ⨅ m : {m : ℕ // 0 < m}, ∫ X, L' m X ∂OracleCount.RegularSecond.sampleLaw (cut f) n)
      (fun n => (⨅ m : {m : ℕ // 0 < m}, ∫ X, L' m X ∂OracleCount.RegularSecond.sampleLaw (cut f) n) -
        ∫ X, ⨅ m : {m : ℕ // 0 < m}, L' m X ∂OracleCount.RegularSecond.sampleLaw (cut f) n) a) :
    Costs f S L a := by
  intro K hK hm
  have e1 : ∀ᶠ n in atTop, (fun X => L n (K n X) X) =ᵐ[samples f n] fun X => L' (K n X) X := by
    filter_upwards [hK, hL] with n h1 h2
    filter_upwards [h1, off_ae hf hu n] with X h3 h4 using h2 X h4 _ h3.1
  have e2 : ∀ᶠ n in atTop, fixedNumber f L n = ⨅ m : {m : ℕ // 0 < m}, ∫ X, L' m X ∂samples f n := by
    filter_upwards [hL] with n h1
    exact iInf_congr fun m => integral_congr_ae ((off_ae hf hu n).mono fun X h2 => h1 X h2 m m.2)
  have e3 : ∀ᶠ n in atTop, bestNumber f L n = ∫ X, ⨅ m : {m : ℕ // 0 < m}, L' m X ∂samples f n := by
    filter_upwards [hL] with n h1
    exact integral_congr_ae ((off_ae hf hu n).mono fun X h2 => iInf_congr fun m => h1 X h2 m m.2)
  simp only [OracleCount.RegularSecond.AIC.CostLaw, OracleCount.RegularSecond.AIC.meanLoss, ← samples_cut,
    sub_sub_cancel] at h
  obtain ⟨h1, h2, h3⟩ := h K (by
    filter_upwards [hK, hS] with n h1 h2
    filter_upwards [h1, off_ae hf hu n] with X h3 h4
    refine ⟨h3.1, fun k hk => ?_⟩
    change S' (K n X) X ≤ S' k X
    rw [← h2 X h4 _ h3.1, ← h2 X h4 k hk]
    exact h3.2 k hk) (by filter_upwards [hm, e1] with n h1 h2 using h1.congr h2)
  refine ⟨?_, h2.congr' ?_, h3.congr' ?_⟩
  · filter_upwards [h1, e1, e2] with n h1 h2 h3
    rw [h3, integral_congr_ae h2]
    exact ⟨h1.1.congr h2.symm, h1.2⟩
  · filter_upwards [e1, e2, e3] with n h1 h2 h3
    rw [h2, h3, integral_congr_ae h1]
  · filter_upwards [e1, e3] with n h1 h3
    rw [h3, integral_congr_ae h1]

/-! ## The theorems -/

/-- **AIC loses half of what hindsight gains.** Let f be a density in H¹[0,1] that is not uniform, at least ε > 0, and
with the condition (S). If AIC chooses the number of equal bins among all m ≥ 1, then its mean Kullback-Leibler loss
exceeds that of the best fixed number. The excess, divided by what hindsight gains over that number, tends to 1/2. The
mean loss of AIC divided by that of hindsight tends to one. -/
theorem aic_cost (hf : Density f) (hu : NotUniform f) {ε : ℝ} (hε : 0 < ε) (hb : ∀ x ∈ Icc (0:ℝ) 1, ε ≤ f x)
    (hs : SlopeModulus f) : Costs f aic (klLoss f) (1/2) := by
  refine costs_of hf hu (.of_forall fun n X hX m hm => aic_eq hm hX) ?_
    (OracleCount.RegularSecond.AIC.LogScore.classical_cost (cut_density hf hu hs) hε fun x hx => ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn X hX m hm using kl_eq hf hε hb hm hn hX
  · rw [cut_eq (Ioc_subset_Icc_self hx)]; exact hb x (Ioc_subset_Icc_self hx)

/-- **Cross-validation.** For the squared loss and leave-one-out cross-validation the same holds, for densities that may
have zeros. The share 1/2 becomes 1/√(1 + 3u) with u = ∫ f f'² / (∫ f'² ∫ f²). -/
theorem cross_cost (hf : Density f) (hu : NotUniform f) (hs : SlopeModulus f) :
    Costs f crossVal (squareLoss f) (1 / √(1 + 3 * ((∫ x in (0:ℝ)..1, f x * deriv f x^2) /
      ((∫ x in (0:ℝ)..1, deriv f x^2) * ∫ x in (0:ℝ)..1, f x^2)))) := by
  have h := (OracleCount.RegularSecond.AIC.squared_costs (cut_density hf hu hs)).1
  have e : OracleCount.RegularSecond.AIC.deviation (cut f) (deriv f) =
      √(1 + 3 * ((∫ x in (0:ℝ)..1, f x * deriv f x^2) /
      ((∫ x in (0:ℝ)..1, deriv f x^2) * ∫ x in (0:ℝ)..1, f x^2))) := by
    rw [OracleCount.RegularSecond.AIC.deviation, OracleCount.RegularSecond.slopeRatio,
      OracleCount.RegularSecond.slopeEnergy, cut_int fun x y => deriv f x^2 * y, cut_int fun _ y => y^2]
    simp only [mul_comm]
  rw [OracleCount.RegularSecond.AIC.squareCost, e] at h
  refine costs_of hf hu ?_ (.of_forall fun n X hX m hm => square_eq hm hX) h
  filter_upwards [eventually_gt_atTop 1] with n hn X hX m hm using cross_eq hm hn hX

end Survey
