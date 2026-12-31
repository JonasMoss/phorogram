import RegularSecond.AIC.LogSelector
import Mathlib.Tactic

/-! # The raw likelihood loss at the AIC choice has infinite mean

AIC picks the number m of equal bins among all positive integers. If all observations lie in the
first quarter, two bins beat one, and with two or more bins the last bin is empty. So the
Kullback-Leibler loss of the histogram at the choice of AIC is infinite with positive probability
(`aic_kl_top`). For every n ≥ 1 the choice exists for almost every sample (`aic_exists`). -/

open MeasureTheory Set Filter InformationTheory Real
open OracleCount.RegularSecond OracleCount.RegularSecond.AIC OracleCount.RegularSecond.AIC.LogScore
open OracleCount.RegularSecond.Upper
open scoped ENNReal
noncomputable section
namespace OracleCount.SmallClaims
variable {f f' : ℝ → ℝ} {m n : ℕ} {c : ℝ} {X : Fin n → ℝ}

/-- The score `classical` is the one of the survey: minus the mean log height, plus (m-1)/n. -/
theorem classical_eq (hm : 0 < m) (hn : 0 < n) (hX : Inside X) :
    classical m X = -(∑ i, log (hist (1/m) 0 X (X i)))/n + (m-1)/n := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have e (j) (hj : j ∈ Finset.range m) : masses (data m X) j * log (m*masses (data m X) j) =
      ∑ i, if bin (1/m) 0 (X i) = (j:ℤ) then log (hist (1/m) 0 X (X i))/n else 0 := by
    have h1 : masses (data m X) j = RegularSecond.count (1/m) 0 X (j:ℤ) / n := by
      simp [masses, data, Finset.mem_range.mp hj]
    rw [h1]
    have h2 (i : Fin n) : (if bin (1/m) 0 (X i) = (j:ℤ) then log (hist (1/m) 0 X (X i))/n else 0) =
        (if bin (1/m) 0 (X i) = (j:ℤ) then (1:ℝ) else 0) *
          (log (m*(RegularSecond.count (1/m) 0 X (j:ℤ)/n))/n) := by
      split_ifs with h
      · rw [hist, h, one_mul]; congr 2; field_simp
      · simp
    simp_rw [h2]
    rw [← Finset.sum_mul, ← count_eq_sum]; ring
  rw [classical, train]
  simp only [Bool.false_eq_true, ite_false, empirical]
  rw [Finset.sum_congr rfl e, Finset.sum_comm, neg_div, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∃ j ∈ Finset.range m, (j:ℤ) = bin (1/m) 0 (X i) := by
    by_contra! h
    exact cell_outside hm h ((bin_eq_iff (by positivity)).mp rfl) (hX i)
  obtain ⟨j, hj, h⟩ := this
  simp only [← h, Nat.cast_inj]
  rw [Finset.sum_ite_eq, ite_eq_left hj]

/-- A set in [0,1] of positive length has positive mass. -/
theorem dlaw_pos (hf : UnitH1 f f') (hb : ∀ x ∈ Ioc (0:ℝ) 1, 0 < f x) {l r : ℝ} (hl : 0 ≤ l)
    (hlr : l < r) (hr : r ≤ 1) : dlaw f (Ioc l r) ≠ 0 := by
  intro h0
  have h1 := hf.law_real (measurableSet_Ioc (a := l) (b := r))
  change (dlaw f).real _ = _ at h1
  rw [measureReal_def, h0, ENNReal.toReal_zero, ← intervalIntegral.integral_of_le hlr.le] at h1
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
    (fun x (hx : x ∈ Ioo l r) => hb x ⟨hl.trans_lt hx.1, hx.2.le.trans hr⟩) hlr
  linarith

/-- An empty bin of [0,1] makes the loss infinite. -/
theorem kl_cell (hf : UnitH1 f f') (hb : ∀ x ∈ Ioc (0:ℝ) 1, 0 < f x) (hm : 0 < m)
    (h0 : RegularSecond.count (1/m) 0 X ((m:ℤ)-1) = 0) : klDiv (dlaw f) (dlaw (hist (1/m) 0 X)) = ∞ := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc : RegularSecond.cell (1/m) 0 ((m:ℤ)-1) = Ioc (1-1/(m:ℝ)) 1 := by
    unfold RegularSecond.cell; push_cast; congr 1 <;> field_simp <;> ring
  have h1 : 1/(m:ℝ) ≤ 1 := by rw [div_le_one mp]; exact m1
  apply klDiv_of_not_ac
  intro hac
  apply dlaw_pos hf hb (sub_nonneg.mpr h1) (by linarith [one_div_pos.mpr mp]) le_rfl
  apply hac
  rw [dlaw, withDensity_apply _ measurableSet_Ioc]
  have eq : EqOn (fun x => ENNReal.ofReal (hist (1/m) 0 X x)) (fun _ => 0) (Ioc (1-1/(m:ℝ)) 1) := by
    intro x hx
    rw [← hc] at hx
    have hb := (bin_eq_iff (one_div_pos.mpr mp)).mpr hx
    simp only [hist, hb, h0]
    simp
  rw [setLIntegral_congr_fun measurableSet_Ioc eq]
  simp

/-- With all observations in the first quarter AIC takes at least two bins. -/
theorem two_bins (hn : 2 ≤ n) (hX : ∀ i, X i ∈ Ioc (0:ℝ) (1/4)) (hw : Wins (@classical) X m) :
    2 ≤ m := by
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hi : Inside X := fun i => ⟨(hX i).1, (hX i).2.trans (by norm_num)⟩
  by_contra! h
  have := hw.1
  obtain rfl : m = 1 := by omega
  have h2 := hw.2 2 two_pos
  have one := (first_zero (f := fun _ => 0) (by omega : 0 < n) hi).1
  rw [classical, one, classical_eq two_pos (by omega) hi] at h2
  have hz (i : Fin n) : bin (1/((2:ℕ):ℝ)) 0 (X i) = 0 := by
    rw [bin_eq_iff (by norm_num), RegularSecond.cell]
    constructor <;> push_cast <;> linarith [(hX i).1, (hX i).2]
  have hh (i : Fin n) : hist (1/((2:ℕ):ℝ)) 0 X (X i) = 2 := by
    have : RegularSecond.count (1/((2:ℕ):ℝ)) 0 X 0 = n := by simp only [RegularSecond.count, hz]; simp
    rw [hist, hz, this]; push_cast; field_simp
  simp_rw [hh] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : -((n:ℝ)*log 2)/n = -log 2 := by field_simp
  have h4 : (1:ℝ)/n ≤ 1/2 := one_div_le_one_div_of_le two_pos np
  rw [h3] at h2
  norm_num at h2 h4
  linarith [Real.log_two_gt_d9]

/-- **AIC has infinite mean likelihood loss.** Let f be a nonuniform density in H¹[0,1], positive on
(0,1], and let n ≥ 2. Let p choose, for almost every sample, a minimizer of AIC over all positive
numbers m of equal bins. Then the mean Kullback-Leibler divergence from f to the raw histogram with p
bins is infinite. The rule need not be measurable: the lower integral is infinite. -/
theorem aic_kl_top (hf : UnitH1 f f') (hb : ∀ x ∈ Ioc (0:ℝ) 1, 0 < f x) (hn : 2 ≤ n)
    {p : (Fin n → ℝ) → ℕ} (hp : ∀ᵐ X ∂sampleLaw f n, Wins (@classical) X (p X)) :
    (∫⁻ X, klDiv (dlaw f) (dlaw (hist (1/(p X:ℝ)) 0 X)) ∂sampleLaw f n) = ∞ := by
  have := hf.isProbability
  let S := univ.pi (fun _ : Fin n => Ioc (0:ℝ) (1/4))
  have hm : MeasurableSet S := (measurableSet_pi countable_univ).mpr (Or.inl fun _ _ => measurableSet_Ioc)
  have hpos : sampleLaw f n S ≠ 0 := by
    unfold S sampleLaw
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => dlaw_pos hf hb le_rfl (by norm_num) (by norm_num)
  apply top_unique
  have htop : (∫⁻ X, S.indicator (fun _ => ∞) X ∂sampleLaw f n) = ∞ := by
    rw [lintegral_indicator hm, setLIntegral_const, ENNReal.top_mul hpos]
  refine htop.ge.trans (lintegral_mono_ae ?_)
  filter_upwards [hp] with X hw
  by_cases hX : X ∈ S
  · have hX' : ∀ i, X i ∈ Ioc (0:ℝ) (1/4) := fun i => hX i (mem_univ i)
    have h2 := two_bins hn hX' hw
    have p2 : (2:ℝ) ≤ p X := by exact_mod_cast h2
    rw [kl_cell hf hb hw.1]
    · exact le_top
    rw [RegularSecond.count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have h3 := ((bin_eq_iff (by positivity)).mp hi).1
    push_cast at h3
    have h4 : (0:ℝ) + (p X - 1)*(1/p X) = 1 - 1/p X := by field_simp; ring
    have h5 : (1:ℝ)/p X ≤ 1/2 := one_div_le_one_div_of_le two_pos p2
    rw [h4] at h3
    linarith [(hX' i).2]
  rw [indicator_of_notMem hX]
  exact bot_le

/-- For every n ≥ 1 almost every sample has a minimizer of AIC over all positive numbers of bins. -/
theorem aic_exists (hf : UnitH1 f f') (hn : 0 < n) :
    ∃ p : (Fin n → ℝ) → ℕ, ∀ᵐ X ∂sampleLaw f n, Wins (@classical) X (p X) := by
  classical
  suffices h : ∀ᵐ X ∂sampleLaw f n, ∃ m, Wins (@LogScore.classical) X m from
    ⟨fun X => if h : ∃ m, Wins (@LogScore.classical) X m then h.choose else 0,
      h.mono fun X h => by simp only [dite_eq_left h]; exact h.choose_spec⟩
  have np : (0:ℝ) < n := by exact_mod_cast hn
  filter_upwards [hf.ae_mem n, diffuse hf n] with X hx hi
  have t : Tendsto (fun m : ℕ => (m:ℝ)/(2*n)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have far : ∀ᶠ m : ℕ in atTop, LogScore.classical 1 X ≤ LogScore.classical m X := by
    filter_upwards [singles hi, eventually_gt_atTop 0,
      t.eventually_ge_atTop (LogScore.classical 1 X + log 2 + 1/n)] with m h1 m0 hm
    have mp : (0:ℝ) < m := by exact_mod_cast m0
    have l := log_le_sub_one_of_pos (show 0 < (m:ℝ)/(2*n) by positivity)
    rw [log_div mp.ne' (by positivity), log_mul two_ne_zero np.ne'] at l
    have e : (m:ℝ)/n = 2*(m/(2*n)) := by field_simp
    change _ ≤ train false m X + (m-1:ℝ)/n
    rw [train_single m0 hn hx h1, sub_div, e]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp far
  let I := Finset.Icc 1 (max 1 N)
  have h1 : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨m, hm, w⟩ := I.exists_min_image (fun j => LogScore.classical j X) ⟨1, h1⟩
  refine ⟨m, (Finset.mem_Icc.mp hm).1, fun k hk => ?_⟩
  by_cases a : k ∈ I
  · exact w k a
  · exact (w 1 h1).trans (hN k (by
      by_contra! z
      exact a (Finset.mem_Icc.mpr ⟨hk, z.le.trans (le_max_right _ _)⟩)))

end OracleCount.SmallClaims
