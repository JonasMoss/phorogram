module

public import GridPilot.Coarse

/-! # From one site to all sites

If at almost every x the site of x is bad with small probability, then few sites are bad, up to a
small probability. The events need not be measurable: μ is then the outer measure. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral

instance : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance

/-- The number of i < G with the property P. -/
def count (G : ℕ) (P : ℕ → Prop) : ℕ := by
  classical exact ((Finset.range G).filter P).card

theorem count_eq (G : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    count G P = ((Finset.range G).filter P).card := by
  unfold count; congr

theorem count_mono {G : ℕ} {P Q : ℕ → Prop} (h : ∀ i < G, P i → Q i) : count G P ≤ count G Q := by
  classical
  rw [count_eq, count_eq]
  exact Finset.card_le_card fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨h1, h i (Finset.mem_range.1 h1) h2⟩

theorem count_or (G : ℕ) (P Q : ℕ → Prop) :
    count G (fun i => P i ∨ Q i) ≤ count G P + count G Q := by
  classical
  rw [count_eq, count_eq, count_eq, Finset.filter_or]
  exact Finset.card_union_le _ _

theorem count_le (G : ℕ) (P : ℕ → Prop) : count G P ≤ G := by
  classical
  rw [count_eq]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range G)

theorem count_not (G : ℕ) (P : ℕ → Prop) : count G P + count G (fun i => ¬ P i) = G := by
  classical
  rw [count_eq, count_eq, Finset.card_filter_add_card_filter_not, Finset.card_range]

section share
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {G : ℕ → ℕ} {U : ℕ → ∀ n, ℕ → Set (Ω n)}

theorem share_mean_small (hG : ∀ᶠ n in atTop, 0 < G n)
    (h : ∀ᵐ x ∂unitVol, ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ n in atTop,
      (μ n).real (U k n ⌊(G n:ℝ)*x⌋₊) ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ n in atTop,
      (∑ i ∈ Finset.range (G n), (μ n).real (U k n i)) / G n < ε := by
  let P (k n : ℕ) (x : ℝ) : ℝ≥0∞ := μ n (U k n ⌊(G n:ℝ)*x⌋₊)
  have hP (k n : ℕ) : Measurable (P k n) :=
    (measurable_of_countable fun i => μ n (U k n i)).comp
      (Nat.measurable_floor.comp (by fun_prop))
  have hP1 (k n x) : P k n x ≤ 1 := prob_le_one
  let L (k : ℕ) (x : ℝ) : ℝ≥0∞ := limsup (fun n => P k n x) atTop
  have hL (k) : Measurable (L k) := Measurable.limsup (hP k)
  have hone : ∫⁻ _, (1:ℝ≥0∞) ∂unitVol ≠ ∞ := by
    rw [lintegral_one]; exact measure_ne_top _ _
  have h1 : ∀ᵐ x ∂unitVol, Tendsto (fun k => L k x) atTop (𝓝 0) := by
    filter_upwards [h] with x hx
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    rcases eq_or_ne δ ∞ with rfl | hδ'
    · exact Eventually.of_forall fun _ => le_top
    obtain ⟨k₀, hk⟩ := hx δ.toReal (ENNReal.toReal_pos hδ.ne' hδ')
    filter_upwards [eventually_ge_atTop k₀] with k hk'
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hk k hk'] with n hn
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hδ').1 hn
  have h2 := tendsto_lintegral_of_dominated_convergence (fun _ => (1:ℝ≥0∞)) hL
    (fun k => ae_of_all _ fun x => limsup_le_of_le (h := Eventually.of_forall fun n => hP1 k n x))
    hone h1
  rw [lintegral_zero] at h2
  obtain ⟨k₀, hk⟩ := eventually_atTop.1
    (h2.eventually_lt_const (show (0:ℝ≥0∞) < ENNReal.ofReal ε from ENNReal.ofReal_pos.2 hε))
  refine ⟨k₀, fun k hk' => ?_⟩
  have h3 := (limsup_lintegral_le (fun _ => (1:ℝ≥0∞)) (hP k)
    (fun n => ae_of_all _ fun x => hP1 k n x) hone).trans_lt (hk k hk')
  filter_upwards [eventually_lt_of_limsup_lt h3, hG] with n h4 h5
  have h6 : ∫⁻ x, P k n x ∂unitVol =
      ENNReal.ofReal (∫ x, (μ n).real (U k n ⌊(G n:ℝ)*x⌋₊) ∂unitVol) := by
    rw [ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => measureReal_nonneg)]
    · exact lintegral_congr fun x => (ofReal_measureReal).symm
    · exact (integrable_const (1:ℝ)).mono'
        (site_fun_measurable (fun i => (μ n).real (U k n i)) (G n)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [h6, ENNReal.ofReal_lt_ofReal_iff hε, step_integral (fun i => (μ n).real (U k n i)) h5] at h4
  exact h4

/-- **Few sites are bad.** -/
theorem share_small (hG : ∀ᶠ n in atTop, 0 < G n)
    (h : ∀ᵐ x ∂unitVol, ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ n in atTop,
      (μ n).real (U k n ⌊(G n:ℝ)*x⌋₊) ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ n in atTop, (μ n).real {X | ε * G n ≤
      (count (G n) fun i => X ∈ U k n i : ℝ)} ≤ ε := by
  classical
  obtain ⟨k₀, h1⟩ := share_mean_small hG h (show 0 < ε*ε by positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  filter_upwards [h1 k hk, hG] with n h2 h3
  have hG' : (0:ℝ) < G n := by exact_mod_cast h3
  let V (i : ℕ) : Set (Ω n) := toMeasurable (μ n) (U k n i)
  have hV (i) : MeasurableSet (V i) := measurableSet_toMeasurable _ _
  have h4 := share_mean (μ := μ n) (ν := unitVol) hV (G n)
  have h5 (i : ℕ) : (μ n).real (V i) = (μ n).real (U k n i) := by
    simp only [measureReal_def, V, measure_toMeasurable]
  simp only [h5] at h4
  rw [step_integral (fun i => (μ n).real (U k n i)) h3] at h4
  have hi : Integrable (share unitVol V (G n)) (μ n) :=
    (integrable_const (unitVol.real univ)).mono' (share_measurable hV (G n)) (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (share_nonneg _ _ _ _)]
      exact (integral_mono (site_integrable hV (G n) X) (integrable_const (1:ℝ))
        fun x => indicator_le_self' (fun _ _ => zero_le_one) X).trans_eq (by simp))
  have h6 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (share_nonneg unitVol V (G n))) hi ε
  have h7 : {X | ε * G n ≤ (count (G n) fun i => X ∈ U k n i : ℝ)} ⊆
      {X | ε ≤ share unitVol V (G n) X} := by
    intro X hX
    rw [mem_ofPred_eq, share_unit _ h3, le_div_iff₀ hG']
    refine le_trans hX ?_
    rw [count_eq, ← Finset.sum_boole]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h8 : X ∈ U k n i
    · rw [ite_eq_left h8, indicator_of_mem (subset_toMeasurable _ _ h8), Pi.one_apply]
    · rw [ite_eq_right h8]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have h8 := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ n) h7) hε.le
  rw [h4] at h6
  exact le_of_mul_le_mul_left (h8.trans (h6.trans h2.le)) hε

end share

/-! ### All fits at once -/

/-- The slope of g is close to that of f: the variation of g - f on [0,1] is at most η. -/
def Near (f g : ℝ → ℝ) (η : ℝ) : Prop :=
  eVariationOn (fun y => g y - f y) (Icc 0 1) ≤ ENNReal.ofReal η

variable {f f' g : ℝ → ℝ} {n G M k : ℕ} {X : Fin n → ℝ} {B : Bins} {η : ℝ}

theorem near_self (f : ℝ → ℝ) (η : ℝ) : Near f f η := by
  rw [Near, eVariationOn.constant_on]
  · exact zero_le
  · rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩; simp

theorem near_controls (hη : 0 ≤ η) (h : Near f g η) :
    ∃ v : ℝ → ℝ, Controls v (fun y => g y - f y) ∧ v 1 - v 0 ≤ η := by
  set e := fun y => g y - f y
  have hf (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : eVariationOn e (Icc 0 y) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVariationOn.mono e (Icc_subset_Icc_right hy.2)).trans h)
  have hadd (y z : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (hyz : y ≤ z) :
      eVariationOn e (Icc 0 y) + eVariationOn e (Icc y z) = eVariationOn e (Icc 0 z) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc e (s := univ) hy.1 hyz (mem_univ y)
  have hle : ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, y ≤ z →
      |e y - e z| ≤ (eVariationOn e (Icc 0 z)).toReal - (eVariationOn e (Icc 0 y)).toReal := by
    intro y hy z hz hyz
    have h1 := hadd y z hy hyz
    have h2 : eVariationOn e (Icc y z) ≠ ∞ := fun h3 => hf z hz (by rw [← h1, h3, add_top])
    rw [← h1, ENNReal.toReal_add (hf y hy) h2, add_sub_cancel_left]
    have h3 := eVariationOn.edist_le e (left_mem_Icc.2 hyz) (right_mem_Icc.2 hyz)
    have h4 := ENNReal.toReal_mono h2 h3
    rwa [← dist_edist, Real.dist_eq] at h4
  refine ⟨fun y => (eVariationOn e (Icc 0 y)).toReal, ⟨fun y hy z hz hyz => ?_, hle⟩, ?_⟩
  · exact sub_nonneg.1 ((abs_nonneg _).trans (hle y hy z hz hyz))
  · have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal hη] at h1
    have : 0 ≤ (eVariationOn e (Icc 0 0)).toReal := ENNReal.toReal_nonneg
    linarith

/-- After adding a constant to the target, most sites are tame. -/
theorem fit_tame (hg : Continuous g) (hG : 0 < G) (hM : 0 < M) (hk : 0 < k) (hη : 0 ≤ η)
    (hηk : η ≤ 1/k) (h : Near f g η) (hB : GridFit g X G B) :
    ∃ g₁, Continuous g₁ ∧ GridFit g₁ X G B ∧
      (count G (fun i => ¬ Tame M k G i (fun y => g₁ y - f y) B) : ℝ) ≤
        2*(G/M) + 6*(k:ℝ)^2*η*G := by
  classical
  obtain ⟨v, hv, hv1⟩ := near_controls hη h
  have e1 (y z : ℝ) : g y + -(g 0 - f 0) - f y - (g z + -(g 0 - f 0) - f z) =
      g y - f y - (g z - f z) := by ring
  have hv' : Controls v (fun y => g y + -(g 0 - f 0) - f y) :=
    ⟨hv.mono, fun y hy z hz hyz => by rw [e1]; exact hv.le y hy z hz hyz⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun y => g y + -(g 0 - f 0), by fun_prop, fit_add_const hG hg _ hB, ?_⟩
  rw [count_eq]
  refine (tame_card hG hM hk hB.1 hv' fun y hy => ?_).trans (by gcongr)
  have h2 := hv.le 0 h0 y hy hy.1
  have h3 := hv.mono hy h1 hy.2
  rw [abs_sub_comm] at h2
  rw [show g y + -(g 0 - f 0) - f y = g y - f y - (g 0 - f 0) by ring]
  exact h2.trans (by linarith)

/-- The number of grid points in [0,1) that are a knot of only one of B, C. -/
def cutDiff (G : ℕ) (B C : Bins) : ℕ := count G fun i => ¬ (IsKnot B (gp G i) ↔ IsKnot C (gp G i))

/-- The number of grid points in [0,1) that are not a knot of B. -/
def uncut (G : ℕ) (B : Bins) : ℕ := count G fun i => ¬ IsKnot B (gp G i)

section
variable {G : ℕ → ℕ}

/-- Constants for a given ε: 2/M, and then η for given k. -/
theorem exists_mesh {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, 0 < k → ∃ η : ℝ, 0 < η ∧
    η ≤ 1/k ∧ ∀ G : ℝ, 0 ≤ G → 2*(G/M) + 6*(k:ℝ)^2*η*G ≤ ε*G := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4/ε)
  have hM' : (0:ℝ) < M := lt_trans (by positivity) hM
  refine ⟨M, by exact_mod_cast hM', fun k hk => ?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨min (1/k) (ε/(12*(k:ℝ)^2)), by positivity, min_le_left _ _, fun G hG => ?_⟩
  have h1 : 6*(k:ℝ)^2*min (1/(k:ℝ)) (ε/(12*(k:ℝ)^2)) ≤ ε/2 := by
    calc _ ≤ 6*(k:ℝ)^2*(ε/(12*(k:ℝ)^2)) := by gcongr; exact min_le_right _ _
      _ = ε/2 := by field_simp; norm_num
  have h2 : 2*(G/M) ≤ ε/2*G := by
    rw [div_lt_iff₀ hε] at hM
    rw [mul_div_assoc', div_le_iff₀ hM']
    nlinarith
  nlinarith

/-- **All targets with almost the slope of f have almost the same cuts**, up to a small
probability. -/
theorem cuts_same (hD : Dens f f') (hG : ∀ᶠ n in atTop, 0 < G n)
    (hU : ∀ᵐ x ∂unitVol, Decided f G x) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ᶠ n : ℕ in atTop,
    (iidLaw (densLaw f) n).real {X | ∃ g₁ g₂ B₁ B₂, Continuous g₁ ∧ Continuous g₂ ∧
      Near f g₁ η ∧ Near f g₂ η ∧ GridFit g₁ X (G n) B₁ ∧ GridFit g₂ X (G n) B₂ ∧
      ε * G n < cutDiff (G n) B₁ B₂} ≤ ε := by
  classical
  have := hD.prob
  obtain ⟨M, hM, hM1⟩ := exists_mesh (show 0 < ε/3 by positivity)
  obtain ⟨k₀, hk⟩ := share_small (μ := fun n => iidLaw (densLaw f) n) (G := G)
    (U := fun k n i => (Yes f M k n (G n) i ∪ No f M k n (G n) i)ᶜ) hG
    (hU.mono fun x hx => hx M) (show 0 < ε/3 by positivity)
  have hk1 := hk (k₀+1) (Nat.le_succ _)
  set k := k₀+1
  have hk0 : 0 < k := Nat.succ_pos _
  obtain ⟨η, hη, hηk, hη1⟩ := hM1 k hk0
  refine ⟨η, hη, ?_⟩
  filter_upwards [hk1, hG] with n h1 h2
  refine le_trans (measureReal_mono ?_) (h1.trans (by linarith))
  rintro X ⟨g₁, g₂, B₁, B₂, c1, c2, n1, n2, f1, f2, hlt⟩
  obtain ⟨u₁, d1, e1, t1⟩ := fit_tame c1 h2 hM hk0 hη.le hηk n1 f1
  obtain ⟨u₂, d2, e2, t2⟩ := fit_tame c2 h2 hM hk0 hη.le hηk n2 f2
  replace t1 := t1.trans (hη1 _ (Nat.cast_nonneg _))
  replace t2 := t2.trans (hη1 _ (Nat.cast_nonneg _))
  have h3 : cutDiff (G n) B₁ B₂ ≤ _ := (count_mono (Q := fun i =>
      (X ∈ (Yes f M k n (G n) i ∪ No f M k n (G n) i)ᶜ ∨
      ¬ Tame M k (G n) i (fun y => u₁ y - f y) B₁) ∨
      ¬ Tame M k (G n) i (fun y => u₂ y - f y) B₂) fun i _ hne => by
    by_contra h3
    simp only [not_or, not_not] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    rcases not_not.1 h4 with h7 | h7
    · exact hne (iff_of_true (h7 _ _ d1 e1 h5) (h7 _ _ d2 e2 h6))
    · exact hne (iff_of_false (h7 _ _ d1 e1 h5) (h7 _ _ d2 e2 h6))).trans
      ((count_or _ _ _).trans (Nat.add_le_add_right (count_or _ _ _) _))
  have h4 := (Nat.cast_le (α := ℝ)).2 h3
  push_cast at h4
  rw [mem_ofPred_eq]
  linarith

/-- **On coarse grids almost every grid point is a knot**, for all such targets. -/
theorem cuts_full (hD : Dens f f') (hG : Tendsto (fun n : ℕ => (G n:ℝ)) atTop atTop)
    (hG3 : Tendsto (fun n : ℕ => (G n:ℝ)^3/n) atTop (𝓝 0)) (hs : ∀ᵐ x ∂unitVol, deriv f x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ᶠ n : ℕ in atTop,
    (iidLaw (densLaw f) n).real {X | ∃ g B, Continuous g ∧ Near f g η ∧ GridFit g X (G n) B ∧
      ε * G n < uncut (G n) B} ≤ ε := by
  classical
  have := hD.prob
  have hG0 := coarse_pos hG
  obtain ⟨M, hM, hM1⟩ := exists_mesh (show 0 < ε/2 by positivity)
  obtain ⟨k₀, hk⟩ := share_small (μ := fun n => iidLaw (densLaw f) n) (G := G)
    (U := fun k n i => (Yes f M k n (G n) i)ᶜ) hG0 (by
      filter_upwards [ae_hasDeriv hD, hs, ae_restrict_mem measurableSet_Ioc] with x h1 h2 h3
      exact coarse_yes hG hD hG3 ⟨h3.1, h1.1.2⟩ h1.2.1.differentiableAt.hasDerivAt h2 M)
    (show 0 < ε/2 by positivity)
  have hk1 := hk (k₀+1) (Nat.le_succ _)
  set k := k₀+1
  have hk0 : 0 < k := Nat.succ_pos _
  obtain ⟨η, hη, hηk, hη1⟩ := hM1 k hk0
  refine ⟨η, hη, ?_⟩
  filter_upwards [hk1, hG0] with n h1 h2
  refine le_trans (measureReal_mono ?_) (h1.trans (by linarith))
  rintro X ⟨g₁, B₁, c1, n1, f1, hlt⟩
  obtain ⟨u₁, d1, e1, t1⟩ := fit_tame c1 h2 hM hk0 hη.le hηk n1 f1
  replace t1 := t1.trans (hη1 _ (Nat.cast_nonneg _))
  have h3 : uncut (G n) B₁ ≤ _ := (count_mono (Q := fun i => X ∈ (Yes f M k n (G n) i)ᶜ ∨
      ¬ Tame M k (G n) i (fun y => u₁ y - f y) B₁) fun i _ hne => by
    by_contra h3
    simp only [not_or, not_not] at h3
    exact hne (not_not.1 h3.1 _ _ d1 e1 h3.2)).trans (count_or _ _ _)
  have h4 := (Nat.cast_le (α := ℝ)).2 h3
  push_cast at h4
  rw [mem_ofPred_eq]
  linarith

/-! ### Counts -/

/-- Cells without a point of the sample. -/
def emptyCells (X : Fin n → ℝ) (G : ℕ) : ℕ :=
  count G fun i => ¬ 0 < sampleMass X (gp G i) (gp G (i+1))

theorem empty_few (hD : Dens f f') (hG : Tendsto (fun n : ℕ => (G n:ℝ)) atTop atTop)
    (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/n) atTop (𝓝 0)) (hz : ∀ᵐ x ∂unitVol, f x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      {X | ε * G n ≤ emptyCells X (G n)} ≤ ε := by
  classical
  have := hD.prob
  obtain ⟨k₀, hk⟩ := share_small (μ := fun n => iidLaw (densLaw f) n) (G := G)
    (U := fun _ n i => {X | ¬ 0 < sampleMass X (gp (G n) i) (gp (G n) (i+1))}) (coarse_pos hG) (by
      filter_upwards [ae_point hD hz] with x hx ε hε
      exact ⟨0, fun _ _ => (empty_small hG hD hG1 hx.1 hx.2.2 hε).mono fun n h => h.le⟩) hε
  exact hk k₀ le_rfl

end

theorem card_knots (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) :
    B.card = count G fun i => IsKnot B (gp G i) := by
  classical
  rw [count_eq, ← Finset.card_image_of_injOn (left_inj hB),
    ← Finset.card_image_of_injective _ fun i j h => (gp_inj hG).1 h]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, j, hij, hj, rfl⟩ := bin_index hG hB he
    exact ⟨i, ⟨by omega, knot_left hB he⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hK⟩, rfl⟩
    obtain ⟨j, hij, -, hj⟩ := bin_after hG hB hK hi
    exact ⟨_, hj, rfl⟩

/-- Almost all bins are occupied. -/
theorem occ_ge (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) (X : Fin n → ℝ) :
    (count G fun i => IsKnot B (gp G i)) ≤ occupied X B + emptyCells X G := by
  classical
  have h1 : (count G fun i => IsKnot B (gp G i) ∧ 0 < sampleMass X (gp G i) (gp G (i+1))) ≤
      occupied X B := by
    have h0 : ((Finset.range G).filter fun i => IsKnot B (gp G i) ∧
        0 < sampleMass X (gp G i) (gp G (i+1))).image (gp G) ⊆
        (B.filter fun e => 0 < sampleMass X e.1 e.2).image Prod.fst := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hi, h2, h3⟩ := Finset.mem_filter.1 hi
      obtain ⟨j, hij, -, hj⟩ := bin_after hG hB h2 (Finset.mem_range.1 hi)
      refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hj, ?_⟩, rfl⟩
      have h4 := sampleMass_split X ((gp_lt hG).2 (Nat.lt_succ_self i)).le
        ((gp_le hG).2 (Nat.succ_le_iff.2 hij))
      have h5 := (sampleMass_mem X (gp G (i+1)) (gp G j)).1
      dsimp only
      rw [← h4]
      exact add_pos_of_pos_of_nonneg h3 h5
    have h2 := (Finset.card_le_card h0).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ fun i j h => (gp_inj hG).1 h] at h2
    rw [count_eq]
    exact h2
  refine ((count_mono fun i _ h2 => ?_).trans (count_or G _ _)).trans (Nat.add_le_add_right h1 _)
  by_cases h3 : 0 < sampleMass X (gp G i) (gp G (i+1))
  · exact Or.inl ⟨h2, h3⟩
  · exact Or.inr h3

theorem occ_le_card (X : Fin n → ℝ) (B : Bins) : occupied X B ≤ B.card :=
  Finset.card_filter_le _ _

/-- The two counts differ by at most the number of different cuts and of empty cells. -/
theorem occ_sub (hG : 0 < G) {C : Bins} (hB : PartitionOn (OnGrid G) B)
    (hC : PartitionOn (OnGrid G) C) (X : Fin n → ℝ) :
    |(occupied X B:ℝ) - occupied X C| ≤ cutDiff G B C + emptyCells X G := by
  classical
  have key (B C : Bins) (hB : PartitionOn (OnGrid G) B) (hC : PartitionOn (OnGrid G) C) :
      occupied X B ≤ occupied X C + cutDiff G B C + emptyCells X G := by
    have h1 := (occ_le_card X B).trans_eq (card_knots hG hB)
    have h2 := occ_ge hG hC X
    have h3 : (count G fun i => IsKnot B (gp G i)) ≤
        (count G fun i => IsKnot C (gp G i)) + cutDiff G B C := by
      refine (count_mono fun i _ h2 => ?_).trans (count_or G _ _)
      by_cases h3 : IsKnot C (gp G i)
      · exact Or.inl h3
      · exact Or.inr fun h => h3 (h.1 h2)
    omega
  have h1 : (occupied X B:ℝ) ≤ occupied X C + cutDiff G B C + emptyCells X G := by
    exact_mod_cast key B C hB hC
  have h2 : (occupied X C:ℝ) ≤ occupied X B + cutDiff G B C + emptyCells X G := by
    have h3 : cutDiff G C B = cutDiff G B C := by unfold cutDiff; simp only [iff_comm]
    have := key C B hC hB
    rw [h3] at this
    exact_mod_cast this
  rw [abs_le]; constructor <;> linarith

/-- The number of occupied bins lies between G - uncut - emptyCells and G. -/
theorem occ_full (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) (X : Fin n → ℝ) :
    occupied X B ≤ G ∧ G ≤ occupied X B + uncut G B + emptyCells X G := by
  have h1 := occ_ge hG hB X
  have h2 := count_not G fun i => IsKnot B (gp G i)
  have h3 := (occ_le_card X B).trans_eq (card_knots hG hB)
  have h4 := count_le G fun i => IsKnot B (gp G i)
  unfold uncut
  omega

end OracleCount.GridPilot
