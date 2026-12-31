import ShortBins.Swap
import ClosePair.Bins
import Mathlib.Tactic

/-! # No crowded intervals

`many`: the chance of t or more observations in a set of probability at most p is at most
(e n p / t)^t. `calm_prob`: with high probability every interval of length h ≤ β with c ≥ t₀
observations has c² ≤ h/v, where v is a fixed multiple of the least width. -/

open MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk ClosePair

variable {n : ℕ} {f g : ℝ → ℝ} {F v β : ℝ}

/-- The number of observations in [a,b). -/
def pts (X : Fin n → ℝ) (a b : ℝ) : ℕ := #(inside X a b)

theorem mass_pts (X : Fin n → ℝ) (a b : ℝ) : sampleMass X a b = (pts X a b : ℝ)/n := mass_inside X a b

theorem pts_mono {X : Fin n → ℝ} {a b a' b' : ℝ} (h1 : a' ≤ a) (h2 : b ≤ b') :
    pts X a b ≤ pts X a' b' := by
  refine card_le_card fun i hi => ?_
  simp only [inside, mem_filter, Finset.mem_univ, true_and, Set.mem_Ico] at hi ⊢
  exact ⟨by linarith, by linarith⟩

theorem pts_le (X : Fin n → ℝ) (a b : ℝ) : pts X a b ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)

theorem many (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b p : ℝ}
    (hs : ν.real (Set.Ico a b) ≤ p) {t : ℕ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => ν).real {X | t ≤ pts X a b} ≤ (Real.exp 1*(n*p)/t)^t := by
  have hp : 0 ≤ p := measureReal_nonneg.trans hs
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  rcases le_or_gt (t:ℝ) (n*p) with h1 | h1
  · refine measureReal_le_one.trans (one_le_pow₀ ?_)
    rw [le_div_iff₀ ht', one_mul]
    have := Real.add_one_le_exp (1:ℝ)
    nlinarith
  -- a slightly larger mean avoids the division by zero
  have key : ∀ q : ℝ, 0 < q → n*p ≤ q → q ≤ t →
      (Measure.pi fun _ : Fin n => ν).real {X | t ≤ pts X a b} ≤ (Real.exp 1*q/t)^t := by
    intro q hq hq1 hq2
    set c := t/q with hc
    have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ hq]; linarith
    have hc0 : 0 < c := by linarith
    let φ : ℝ → ℝ := fun x => 1 + (c-1)*(Set.Ico a b).indicator 1 x
    have hφ : Measurable φ := ((measurable_one.indicator measurableSet_Ico).const_mul _).const_add _
    have hφ1 (x) : φ x = if x ∈ Set.Ico a b then c else 1 := by
      by_cases h : x ∈ Set.Ico a b
      · simp only [φ, indicator_of_mem h, h, ite_true, Pi.one_apply]; ring
      · simp only [φ, indicator_of_notMem h, h, ite_false]; ring
    have hi : Integrable ((Set.Ico a b).indicator (1 : ℝ → ℝ)) ν :=
      (integrable_const (1:ℝ)).indicator measurableSet_Ico
    have e1 : ∫ x, φ x ∂ν = 1 + (c-1)*ν.real (Set.Ico a b) := by
      simp only [φ]
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
        integral_indicator_one measurableSet_Ico]
      simp
    have e2 (X : Fin n → ℝ) : ∏ i, φ (X i) = c^pts X a b := by
      simp only [hφ1]
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      rfl
    have e3 : ∫ X, ∏ i, φ (X i) ∂(Measure.pi fun _ : Fin n => ν) = (∫ x, φ x ∂ν)^n := by
      rw [integral_fintype_prod_eq_prod]; simp
    have hle : (∫ x, φ x ∂ν)^n ≤ Real.exp t := by
      have h2 : ∫ x, φ x ∂ν ≤ Real.exp (c*p) := by
        rw [e1]
        have := Real.add_one_le_exp (c*p)
        have : (c-1)*ν.real (Set.Ico a b) ≤ c*p := by
          have := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hc1)
          nlinarith
        linarith
      have h3 : 0 ≤ ∫ x, φ x ∂ν := by
        rw [e1]
        have := mul_nonneg (sub_nonneg.mpr hc1) (measureReal_nonneg (μ := ν) (s := Set.Ico a b))
        linarith
      refine (pow_le_pow_left₀ h3 h2 n).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      calc (n:ℝ)*(c*p) = c*(n*p) := by ring
        _ ≤ c*q := by gcongr
        _ = t := by rw [hc]; field_simp
    have hint : Integrable (fun X : Fin n → ℝ => ∏ i, φ (X i)) (Measure.pi fun _ : Fin n => ν) := by
      refine Integrable.of_bound (Finset.measurable_prod _ fun i _ =>
        hφ.comp (measurable_pi_apply i)).aestronglyMeasurable (c^n) (ae_of_all _ fun X => ?_)
      rw [e2, Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ hc1 (pts_le X a b)
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => by
      rw [e2]; positivity) hint (c^t)
    rw [e3] at hM
    have h4 : (Measure.pi fun _ : Fin n => ν).real {X | t ≤ pts X a b} ≤
        (Measure.pi fun _ : Fin n => ν).real {X | c^t ≤ ∏ i, φ (X i)} :=
      measureReal_mono fun X hX => by
        change c^t ≤ ∏ i, φ (X i)
        rw [e2]; exact pow_le_pow_right₀ hc1 hX
    have h5 : c^t*(Measure.pi fun _ : Fin n => ν).real {X | t ≤ pts X a b} ≤ Real.exp t :=
      (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (hM.trans hle)
    rw [mul_comm, ← le_div_iff₀ (by positivity)] at h5
    refine h5.trans_eq ?_
    rw [show Real.exp (t:ℝ) = Real.exp 1^t by rw [← Real.exp_natCast_mul, mul_one], ← div_pow, hc]
    congr 1; field_simp
  rcases (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp).eq_or_lt with h2 | h2
  · -- let q go to zero
    rw [← h2, mul_zero, zero_div, zero_pow ht.ne']
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    have hl : Filter.Tendsto (fun q : ℝ => (Real.exp 1*q/t)^t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have : ContinuousAt (fun q : ℝ => (Real.exp 1*q/t)^t) 0 := by fun_prop
      have := this.tendsto
      simp only [mul_zero, zero_div, zero_pow ht.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨q, h3, h4⟩ := ((hl.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT ht')).exists
    exact (key q h4.1 (by rw [← h2]; exact h4.1.le) h4.2.le).trans h3.le
  · exact key _ h2 le_rfl h1.le

theorem law_bin_le (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F) (a b : ℝ) (h : a ≤ b) :
    (densLaw f).real (Set.Ico a b) ≤ F*(b-a) := by
  have := law_le hF ((Set.Ico a b).indicator 1)
  rw [lintegral_indicator_one measurableSet_Ico, lintegral_indicator_one measurableSet_Ico,
    Real.volume_Ico, ← ENNReal.ofReal_mul hF0] at this
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hF0 (by linarith)) this

/-- Every interval of length h ≤ β with c ≥ t₀ observations has c² v ≤ h. -/
def Calm (v β : ℝ) (t₀ : ℕ) (X : Fin n → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → b-a ≤ β → t₀ ≤ pts X a b → (pts X a b:ℝ)^2*v ≤ b-a

/-- t observations in two neighbouring cells of width t² v. -/
def crowd (v : ℝ) (t : ℕ) (X : Fin n → ℝ) : Prop :=
  ∃ j ∈ range (⌊1/((t:ℝ)^2*v)⌋₊+1), t ≤ pts X (j*((t:ℝ)^2*v)) ((j+2)*((t:ℝ)^2*v))

theorem calm_of (hv : 0 < v) {t₀ : ℕ} (ht : 0 < t₀) (hβ : (t₀:ℝ)^2*v ≤ 4*β) {X : Fin n → ℝ}
    (h : ∀ t ∈ Finset.Icc t₀ n, (t:ℝ)^2*v ≤ 4*β → ¬crowd v t X) : Calm v β t₀ X := by
  intro a b ha hab hb hl hc
  by_contra hn
  push Not at hn
  have hex : ∃ t : ℕ, t₀ ≤ t ∧ b-a ≤ (t:ℝ)^2*v := ⟨_, hc, hn.le⟩
  classical
  let t := Nat.find hex
  obtain ⟨h1, h2⟩ : t₀ ≤ t ∧ b-a ≤ (t:ℝ)^2*v := Nat.find_spec hex
  have h3 : t ≤ pts X a b := Nat.find_min' hex ⟨hc, hn.le⟩
  have h4 : (t:ℝ)^2*v ≤ 4*β := by
    rcases h1.eq_or_lt with e | e
    · rw [← e]; exact hβ
    · have h5 := Nat.find_min hex (show t-1 < t by omega)
      push Not at h5
      have h6 := h5 (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h6
      have h7 : (2:ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
      have h8 : (t:ℝ)^2 ≤ 4*((t:ℝ)-1)^2 := by nlinarith
      nlinarith
  refine h t (Finset.mem_Icc.mpr ⟨h1, h3.trans (pts_le _ _ _)⟩) h4 ?_
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht.trans_le h1
  set s := (t:ℝ)^2*v with hs
  have hs0 : 0 < s := by positivity
  have f1 := Nat.floor_le (div_nonneg ha hs0.le)
  have f2 := Nat.lt_floor_add_one (a/s)
  rw [le_div_iff₀ hs0] at f1
  rw [div_lt_iff₀ hs0] at f2
  refine ⟨⌊a/s⌋₊, ?_, h3.trans (pts_mono f1 (by nlinarith))⟩
  rw [Finset.mem_range]
  exact Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr; linarith))

theorem crowd_prob (hD : Dens f g) (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F) (hv : 0 < v)
    {t : ℕ} (ht : 0 < t) (hs : (t:ℝ)^2*v ≤ 4*β) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : 16*(2*Real.exp 1*F*n)^2*(β*v) ≤ ρ^2) :
    (sampleLaw f n).real {X | crowd v t X} ≤ (1/v+1)*ρ^t := by
  have := hD.prob
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have e : {X : Fin n → ℝ | crowd v t X} = ⋃ j ∈ range (⌊1/((t:ℝ)^2*v)⌋₊+1),
      {X | t ≤ pts X (j*((t:ℝ)^2*v)) ((j+2)*((t:ℝ)^2*v))} := by ext X; simp [crowd]
  set s := (t:ℝ)^2*v with hs'
  have hs0 : 0 < s := by positivity
  have h1 (j : ℕ) : (sampleLaw f n).real {X | t ≤ pts X (j*s) ((j+2)*s)} ≤ ρ^t := by
    refine (many (densLaw f) (law_bin_le hF0 hF (j*s) ((j+2)*s) (by nlinarith)) ht).trans ?_
    refine pow_le_pow_left₀ (by rw [show ((j:ℝ)+2)*s-j*s = 2*s by ring]; positivity) ?_ t
    refine abs_le_of_sq_le_sq' ?_ hρ |>.2
    have e2 : Real.exp 1*(n*(F*(((j:ℝ)+2)*s-j*s)))/t = 2*Real.exp 1*F*n*(t*v) := by
      rw [hs']; field_simp; ring
    rw [e2, mul_pow]
    refine le_trans ?_ h
    have h3 : (t*v)^2 ≤ 16*(β*v) := by
      have := mul_le_mul_of_nonneg_right hs hv.le
      nlinarith [mul_pos hs0 hv]
    nlinarith [sq_nonneg (2*Real.exp 1*F*n)]
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h1 j).trans ?_)
  rw [card_range, nsmul_eq_mul]
  gcongr
  push_cast
  have h4 := Nat.floor_le (show 0 ≤ 1/s by positivity)
  have h5 : 1/s ≤ 1/v := one_div_le_one_div_of_le hv (by rw [hs']; nlinarith [one_le_pow₀ (n := 2) ht'])
  linarith

/-- **Few samples are not calm.** -/
theorem calm_prob (hD : Dens f g) (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F) (hv : 0 < v)
    {t₀ : ℕ} (ht : 0 < t₀) (hβ : (t₀:ℝ)^2*v ≤ 4*β) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : 16*(2*Real.exp 1*F*n)^2*(β*v) ≤ ρ^2) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (∀ X, X ∉ E → Calm v β t₀ X) ∧
      (sampleLaw f n).real E ≤ (n+1)*((1/v+1)*ρ^t₀) := by
  have := hD.prob
  classical
  let I := (Finset.Icc t₀ n).filter fun t : ℕ => (t:ℝ)^2*v ≤ 4*β
  let U : Set (Fin n → ℝ) := ⋃ t ∈ I, {X | crowd v t X}
  refine ⟨toMeasurable (sampleLaw f n) U, measurableSet_toMeasurable _ _, fun X hX => ?_, ?_⟩
  · refine calm_of hv ht hβ fun t ht1 ht2 hc => hX (subset_toMeasurable _ _ ?_)
    exact mem_biUnion (mem_filter.mpr ⟨ht1, ht2⟩) hc
  · rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    have h1 : ∀ t ∈ I, (sampleLaw f n).real {X | crowd v t X} ≤ (1/v+1)*ρ^t₀ := fun t hI => by
      obtain ⟨h2, h3⟩ := mem_filter.mp hI
      have h2 := (Finset.mem_Icc.mp h2).1
      refine (crowd_prob hD hF0 hF hv (ht.trans_le h2) h3 hρ h).trans ?_
      gcongr ?_*?_
      exact pow_le_pow_of_le_one hρ hρ1 h2
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul]
    gcongr
    have : #I ≤ n+1 := (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this

end OracleCount.ShortBins
