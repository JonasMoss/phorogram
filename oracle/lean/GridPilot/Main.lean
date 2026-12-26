module

public import GridPilot.Share

/-! # A pilot with a consistent slope finds the cuts of the oracle

Theorem 1 of the note. First for a density on the line, then for f in H¹[0,1]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral
variable {f f' : ℝ → ℝ} {G : ℕ → ℕ} {l : ℝ}

/-- The slope of the pilot p is consistent: the total variation of p - f on [0,1] tends to zero in
probability. The pilot may depend on the sample in any way. -/
structure SlopeConsistent (f : ℝ → ℝ) (p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop where
  cont : ∀ n X, ContinuousOn (p n X) (Icc 0 1)
  var : ∀ ε > 0, Tendsto (fun n => sampleLaw f n {X | ENNReal.ofReal ε <
    eVariationOn (fun y => p n X y - f y) (Icc 0 1)}) atTop (𝓝 0)

/-- For some best fits B to g and C to f, the cuts or the counts differ by more than ε times the
count of the oracle. -/
def Off {n : ℕ} (f g : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) (ε : ℝ) : Prop :=
  ∃ B C, GridFit g X G B ∧ GridFit f X G C ∧ ¬ ((cutDiff G B C : ℝ) ≤ ε * occupied X C ∧
    |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)

/-! ### Rare events -/

/-- The (outer) probability tends to zero. -/
def Rare (f : ℝ → ℝ) (S : ∀ n : ℕ, Set (Fin n → ℝ)) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real (S n) ≤ ε

section rare
variable {S S' : ∀ n : ℕ, Set (Fin n → ℝ)}

theorem Rare.union (h : Rare f S) (h' : Rare f S') : Rare f fun n => S n ∪ S' n := fun ε hε => by
  filter_upwards [h (ε/2) (half_pos hε), h' (ε/2) (half_pos hε)] with n h1 h2
  linarith [measureReal_union_le (μ := iidLaw (densLaw f) n) (S n) (S' n)]

variable (hD : Dens f f')
include hD

theorem Rare.mono (h : Rare f S) (hS : ∀ᶠ n in atTop, S' n ⊆ S n) : Rare f S' := fun ε hε => by
  have := hD.prob
  filter_upwards [h ε hε, hS] with n h1 h2
  exact (measureReal_mono h2).trans h1

theorem rare_iff : Rare f S ↔ Tendsto (fun n => iidLaw (densLaw f) n (S n)) atTop (𝓝 0) := by
  have := hD.prob
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h δ hδ
    rcases eq_or_ne δ ∞ with rfl | hδ'
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [h δ.toReal (ENNReal.toReal_pos hδ.ne' hδ')] with n hn
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hδ').1 hn
  · intro h ε hε
    filter_upwards [h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)] with n hn
    exact ENNReal.toReal_le_of_le_ofReal hε.le hn

end rare

/-! ### The theorem for a density on the line -/

section line
variable (hD : Dens f f') {p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hp : ∀ n X, Continuous (p n X))
  (hv : ∀ η > 0, Rare f fun n => {X | ¬ Near f (p n X) η})
include hD hp hv

/-- The share of cuts that differ tends to zero. -/
theorem cuts_rare (hG : ∀ᶠ n in atTop, 0 < G n) (hU : ∀ᵐ x ∂unitVol, Decided f G x) {ε : ℝ}
    (hε : 0 < ε) : Rare f fun n => {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ε * G n < cutDiff (G n) B C} := by
  intro δ hδ
  have hm : 0 < min ε (δ/2) := lt_min hε (half_pos hδ)
  obtain ⟨η, hη, h1⟩ := cuts_same hD hG hU hm
  filter_upwards [h1, hv η hη (δ/2) (half_pos hδ)] with n h2 h3
  have := hD.prob
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h3 h2).trans ?_))
  · rintro X ⟨B, C, f1, f2, h4⟩
    by_cases h5 : Near f (p n X) η
    · refine Or.inr ⟨p n X, f, B, C, hp n X, hD.cont, h5, near_self f η, f1, f2, lt_of_le_of_lt ?_ h4⟩
      gcongr; exact min_le_left _ _
    · exact Or.inl h5
  · linarith [min_le_right ε (δ/2)]

theorem full_rare (hG : Tendsto (fun n : ℕ => (G n:ℝ)) atTop atTop)
    (hG3 : Tendsto (fun n : ℕ => (G n:ℝ)^3/n) atTop (𝓝 0)) (hs : ∀ᵐ x ∂unitVol, deriv f x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : Rare f fun n => {X | ∃ B, GridFit (p n X) X (G n) B ∧
      ε * G n < uncut (G n) B} := by
  intro δ hδ
  have hm : 0 < min ε (δ/2) := lt_min hε (half_pos hδ)
  obtain ⟨η, hη, h1⟩ := cuts_full hD hG hG3 hs hm
  filter_upwards [h1, hv η hη (δ/2) (half_pos hδ)] with n h2 h3
  have := hD.prob
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h3 h2).trans ?_))
  · rintro X ⟨B, f1, h4⟩
    by_cases h5 : Near f (p n X) η
    · refine Or.inr ⟨p n X, B, hp n X, h5, f1, lt_of_le_of_lt ?_ h4⟩
      gcongr; exact min_le_left _ _
    · exact Or.inl h5
  · linarith [min_le_right ε (δ/2)]

end line

theorem empty_rare (hD : Dens f f') (hG : Tendsto (fun n : ℕ => (G n:ℝ)) atTop atTop)
    (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/n) atTop (𝓝 0)) (hz : ∀ᵐ x ∂unitVol, f x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : Rare f fun n => {X | ε * G n < emptyCells X (G n)} := by
  intro δ hδ
  have hm : 0 < min ε δ := lt_min hε hδ
  filter_upwards [empty_few hD hG hG1 hz hm] with n h1
  have := hD.prob
  refine (measureReal_mono fun X hX => ?_).trans (h1.trans (min_le_right _ _))
  have h2 : ε * G n < emptyCells X (G n) := hX
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans h2.le

/-! ### The count of the oracle on a critical grid -/

theorem fit_between {n G : ℕ} {X : Fin n → ℝ} {B : Bins} (hB : GridFit f X G B) :
    gridMinOf f G X ≤ occupied X B ∧ (occupied X B : ℝ) ≤ gridMaxOf f G X := by
  classical
  constructor
  · refine (ciInf_le (Set.finite_range _).bddBelow ⟨B, mem_gridPartitions.2 hB.1⟩).trans_eq ?_
    simp only [ite_eq_left hB]
  · refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove
      ⟨B, mem_gridPartitions.2 hB.1⟩)
    simp only [ite_eq_left hB]

section crit
variable (hD : Dens f f') (hz : ∀ᵐ x ∂unitVol, f x ≠ 0) (hl : 0 < l)
  (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
include hD hl hG

omit hD hl in
theorem crit_div : Tendsto (fun n : ℕ => (G n:ℝ)/n) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine (hG.div_atTop h3).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_div, ← Real.rpow_add hn']; norm_num

include hz

theorem all_decided : ∀ᵐ x ∂unitVol, Decided f G x := by
  filter_upwards [ae_point hD hz] with x hx
  exact point_decided hD hl hG hx.1 hx.2.1 hx.2.2

theorem between_rare (Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (hY : ∀ n, Measurable (Y n))
    (h1 : ∀ᶠ n in atTop, ∀ X, gridMinOf f (G n) X ≤ Y n X)
    (h2 : ∀ᶠ n in atTop, ∀ X, Y n X ≤ gridMaxOf f (G n) X) {ε : ℝ} (hε : 0 < ε) :
    Rare f fun n => {X | ε ≤ |Y n X / (n:ℝ)^(1/3:ℝ) - l * knotShare f l|} := by
  intro δ hδ
  have := hD.prob
  filter_upwards [(count_limit hD hz hl hG Y hY h1 h2).eventually_le_const
    (show 0 < ε*δ by positivity), h1, h2, crit_pos hl hG, eventually_gt_atTop 0]
    with n h3 h4 h5 h6 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have hb (X) : |Y n X| ≤ 3*G n + 1 := by
    classical
    have a1 : 0 ≤ Y n X := le_trans (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
      ((le_gridMin (f := f) h6 X).trans (h4 X))
    have a2 := (h5 X).trans (gridMax_le (f := f) h6 one_pos X)
    have a3 : ∑ i ∈ Finset.range (G n), (if X ∈ ShortAt f n (G n) 1 i then (1:ℝ) else 0) ≤ G n := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
      split_ifs <;> norm_num
    rw [abs_of_nonneg a1]
    rw [Nat.cast_one, div_one] at a2
    linarith
  have hi : Integrable (fun X => |Y n X / (n:ℝ)^(1/3:ℝ) - l * knotShare f l|)
      (iidLaw (densLaw f) n) := by
    refine (((Integrable.of_bound (hY n).aestronglyMeasurable (3*G n + 1)
      (ae_of_all _ hb)).div_const _).sub (integrable_const _)).abs
  have h7 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => abs_nonneg _) hi ε
  exact le_of_mul_le_mul_left (h7.trans h3) hε

/-- (Number of bins)/G tends to the limit constant, for all fits to f at once. -/
theorem oracle_rare {ε : ℝ} (hε : 0 < ε) : Rare f fun n => {X | ∃ C, GridFit f X (G n) C ∧
    ε < |(occupied X C : ℝ) / G n - knotShare f l|} := by
  set I := knotShare f l
  have hδ : 0 < ε*l/4 := by positivity
  have hpos := crit_pos hl hG
  have r1 := between_rare hD hz hl hG (fun n => gridMinOf f (G n))
    (fun n => gridMin_measurable hD.cont n (G n)) (Eventually.of_forall fun n X => le_rfl)
    (hpos.mono fun n h X => gridMin_le_max h X) hδ
  have r2 := between_rare hD hz hl hG (fun n => gridMaxOf f (G n))
    (fun n => gridMax_measurable hD.cont n (G n)) (hpos.mono fun n h X => gridMin_le_max h X)
    (Eventually.of_forall fun n X => le_rfl) hδ
  have h3 := ((hG.sub_const l).abs.mul_const |I|)
  rw [sub_self, abs_zero, zero_mul] at h3
  refine (r1.union r2).mono hD ?_
  filter_upwards [hpos, eventually_gt_atTop 0, hG.eventually_const_lt (show l/2 < l by linarith),
    h3.eventually_lt_const hδ] with n h4 hn h5 h6
  have hG' : (0:ℝ) < G n := by exact_mod_cast h4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rintro X ⟨C, hC, h7⟩
  by_contra h8
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h8
  obtain ⟨b1, b2⟩ := fit_between hC
  set c := (n:ℝ)^(1/3:ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hn' _
  set m := (occupied X C : ℝ)
  have b1' : gridMinOf f (G n) X / c ≤ m / c := by gcongr
  have b2' : m / c ≤ gridMaxOf f (G n) X / c := by gcongr
  have h9 : |m/c - l*I| < ε*l/4 := by
    rw [abs_lt] at h8 ⊢
    rw [abs_lt] at h8
    constructor <;> linarith [h8.1.1, h8.1.2, h8.2.1, h8.2.2]
  have h10 : (m/G n - I) * (G n/c) = (m/c - l*I) - (G n/c - l)*I := by field_simp; ring
  have h11 : |m/G n - I| * (G n/c) < ε*l/2 := by
    rw [← abs_of_pos (show 0 < G n/c by positivity), ← abs_mul, h10]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul]; linarith
  have h12 : ε * (l/2) ≤ |m/G n - I| * (G n/c) := by gcongr
  linarith

omit hG in
theorem knotShare_pos (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : 0 < knotShare f l := by
  have h0 : ∀ᵐ x ∂slopeVol f, 0 < knotProb f l x := by
    filter_upwards [ae_slope hD hz] with x hx
    exact (knotProb_mem hl hx.2.2.1 hx.2.2.2).1
  refine (integral_pos_iff_support_of_nonneg_ae (h0.mono fun x h => h.le)
    (knotProb_integrable hD hz hl)).2 ?_
  have h1 : Function.support (knotProb f l) =ᵐ[slopeVol f] univ :=
    eventuallyEqSet_univ.2 (h0.mono fun x h => h.ne')
  rw [measure_congr h1]
  refine pos_iff_ne_zero.2 fun h2 => ?_
  have h3 : ∀ᵐ x ∂unitVol, deriv f x = 0 := by
    rw [ae_iff]
    rwa [slopeVol, Measure.restrict_apply_univ] at h2
  have h4 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f x = f 0 := by
    have h5 := hD.ftc 0 x
    rw [intervalIntegral.integral_of_le hx.1, integral_eq_zero_of_ae, sub_eq_zero] at h5
    · exact h5
    · have h6 := (ae_hasDeriv hD).and h3
      have h7 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2) h6
      filter_upwards [h7] with y hy
      rw [Pi.zero_apply, ← hy.1.2.1.deriv, hy.2]
  have h5 : f 0 = 1 := by
    rw [← hD.mass, intervalIntegral.integral_congr (g := fun _ => f 0) fun x hx => h4 x (by
      rwa [uIcc_of_le zero_le_one] at hx)]
    simp
  obtain ⟨x, hx, h6⟩ := hne
  exact h6 ((h4 x hx).trans h5)

/-- **Critical grids, with G as the unit.** -/
theorem crit_share {p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hp : ∀ n X, Continuous (p n X))
    (hv : ∀ η > 0, Rare f fun n => {X | ¬ Near f (p n X) η}) {ε : ℝ} (hε : 0 < ε) :
    Rare f fun n => {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((cutDiff (G n) B C : ℝ) ≤ ε * G n ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * G n ∧
        |(occupied X B : ℝ) / G n - knotShare f l| ≤ ε ∧
        |(occupied X C : ℝ) / G n - knotShare f l| ≤ ε)} := by
  have hε4 : 0 < ε/4 := by positivity
  refine (((cuts_rare hD hp hv (crit_pos hl hG) (all_decided hD hz hl hG) hε4).union
    (empty_rare hD (crit_atTop hl hG) (crit_div hG) hz hε4)).union
    (oracle_rare hD hz hl hG hε4)).mono hD ?_
  filter_upwards [crit_pos hl hG] with n h1
  have hG' : (0:ℝ) < G n := by exact_mod_cast h1
  rintro X ⟨B, C, fB, fC, h2⟩
  by_contra h3
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at h3
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3
  have a1 := h4 B C fB fC
  have a2 := h6 C fC
  have a3 := occ_sub h1 fB.1 fC.1 X
  have a4 : |(occupied X B : ℝ) - occupied X C| ≤ ε/2 * G n := by linarith
  have a5 : |(occupied X B : ℝ)/G n - occupied X C / G n| ≤ ε/2 := by
    rwa [← sub_div, abs_div, abs_of_pos hG', div_le_iff₀ hG']
  have a6 := abs_sub_le ((occupied X B : ℝ)/G n) (occupied X C / G n) (knotShare f l)
  have a7 : 0 < ε * G n := by positivity
  exact h2 ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Critical grids, with the count of the oracle as the unit.** -/
theorem crit_off {p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hp : ∀ n X, Continuous (p n X))
    (hv : ∀ η > 0, Rare f fun n => {X | ¬ Near f (p n X) η}) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {ε : ℝ} (hε : 0 < ε) : Rare f fun n => {X | Off f (p n X) X (G n) ε} := by
  have hI := knotShare_pos hD hz hl hne
  set I := knotShare f l with hIe
  have hm : 0 < min (I/2) (ε*(I/2)) := by positivity
  refine (crit_share hD hz hl hG hp hv hm).mono hD ?_
  filter_upwards [crit_pos hl hG] with n h1
  have hG' : (0:ℝ) < G n := by exact_mod_cast h1
  rintro X ⟨B, C, fB, fC, h2⟩
  refine ⟨B, C, fB, fC, fun ⟨a1, a2, _, a4⟩ => h2 ?_⟩
  have b1 : I/2 * G n ≤ occupied X C := by
    have := (abs_le.1 (a4.trans (min_le_left _ _))).1
    rw [← le_div_iff₀ hG']; linarith
  have b2 : min (I/2) (ε*(I/2)) * G n ≤ ε * occupied X C := by
    calc _ ≤ ε*(I/2) * G n := by gcongr; exact min_le_right _ _
      _ = ε * (I/2 * G n) := by ring
      _ ≤ _ := by gcongr
  exact ⟨a1.trans b2, a2.trans b2⟩

end crit

/-- **Coarse grids.** -/
theorem coarse_off (hD : Dens f f') (hG : Tendsto (fun n : ℕ => (G n:ℝ)) atTop atTop)
    (hG3 : Tendsto (fun n : ℕ => (G n:ℝ)^3/n) atTop (𝓝 0)) (hs : ∀ᵐ x ∂unitVol, deriv f x ≠ 0)
    {p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hp : ∀ n X, Continuous (p n X))
    (hv : ∀ η > 0, Rare f fun n => {X | ¬ Near f (p n X) η}) {ε : ℝ} (hε : 0 < ε) :
    Rare f fun n => {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((uncut (G n) B : ℝ) ≤ ε * G n ∧ (uncut (G n) C : ℝ) ≤ ε * G n ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)} := by
  have hz : ∀ᵐ x ∂unitVol, f x ≠ 0 := by
    filter_upwards [hs] with x hx h0
    exact hx (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [h0]; exact hD.nonneg y))
  set δ := min (1/4) (ε/4)
  have hδ : 0 < δ := by positivity
  have d1 : δ ≤ 1/4 := min_le_left _ _
  have d2 : δ ≤ ε/4 := min_le_right _ _
  refine (((full_rare hD hp hv hG hG3 hs hδ).union
    (empty_rare hD hG (coarse_div hG hG3) hz hδ)).union
    (full_rare hD (p := fun _ _ => f) (fun _ _ => hD.cont) (fun η _ ε hε =>
      Eventually.of_forall fun n => by
        simp only [near_self, not_true_eq_false, ofPred_false, measureReal_empty]; exact hε.le)
      hG hG3 hs hδ)).mono hD ?_
  filter_upwards [coarse_pos hG] with n h1
  have hG' : (0:ℝ) < G n := by exact_mod_cast h1
  rintro X ⟨B, C, fB, fC, h2⟩
  by_contra h3
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at h3
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3
  have a1 := h4 B fB
  have a2 := h6 C fC
  obtain ⟨b1, b2⟩ := occ_full h1 fB.1 X
  obtain ⟨c1, c2⟩ := occ_full h1 fC.1 X
  have b1' : (occupied X B:ℝ) ≤ G n := by exact_mod_cast b1
  have c1' : (occupied X C:ℝ) ≤ G n := by exact_mod_cast c1
  have b2' : (G n:ℝ) ≤ occupied X B + uncut (G n) B + emptyCells X (G n) := by exact_mod_cast b2
  have c2' : (G n:ℝ) ≤ occupied X C + uncut (G n) C + emptyCells X (G n) := by exact_mod_cast c2
  have e1 : δ * G n ≤ ε/4 * G n := by gcongr
  have e2 : δ * G n ≤ 1/4 * G n := by gcongr
  have e3 : 0 < ε * G n := by positivity
  have e4 : ε * (G n/2) ≤ ε * occupied X C := by gcongr; linarith
  refine h2 ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]; constructor <;> linarith

/-! ### All grids between two multiples of n^(1/3) -/

/-- What holds along every critical sequence of grids holds uniformly. -/
theorem compact_grids {φ : ℕ → ℕ → Prop}
    (h : ∀ l : ℝ, 0 < l → ∀ G : ℕ → ℕ,
      Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l) → ∀ᶠ n in atTop, φ n (G n))
    {K : ℝ} (hK : 0 < K) : ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ)/K ≤ G →
      (G:ℝ) ≤ K*(n:ℝ)^(1/3:ℝ) → φ n G := by
  classical
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨u, hu, h1⟩ := extraction_of_frequently_atTop (hne.and_eventually (eventually_gt_atTop 0))
  have h2 (k : ℕ) : ∃ G : ℕ, ((u k:ℕ):ℝ)^(1/3:ℝ)/K ≤ G ∧ (G:ℝ) ≤ K*((u k:ℕ):ℝ)^(1/3:ℝ) ∧
      ¬ φ (u k) G := by
    have := (h1 k).1
    push Not at this
    exact this
  choose g g1 g2 g3 using h2
  have hc (k : ℕ) : 0 < ((u k:ℕ):ℝ)^(1/3:ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (h1 k).2) _
  have hmem (k : ℕ) : (g k:ℝ)/((u k:ℕ):ℝ)^(1/3:ℝ) ∈ Icc (1/K) K := by
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ hK (hc k), one_mul]
      have := g1 k
      rwa [div_le_iff₀ hK] at this
    · rw [div_le_iff₀ (hc k)]; exact g2 k
  obtain ⟨l, hl, v, hv, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl.1
  have hw : StrictMono (u ∘ v) := hu.comp hv
  let G (n : ℕ) : ℕ := if e : ∃ k, (u ∘ v) k = n then g (v e.choose) else ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊
  have hGw (k : ℕ) : G ((u ∘ v) k) = g (v k) := by
    have e : ∃ j, (u ∘ v) j = (u ∘ v) k := ⟨k, rfl⟩
    simp only [G, dite_eq_left e]
    rw [hw.injective e.choose_spec]
  have hfl : Tendsto (fun n : ℕ => (⌊l*(n:ℝ)^(1/3:ℝ)⌋₊:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl0.le).comp cbrt_tendsto
  have hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l) := by
    intro s hs
    rw [mem_map]
    obtain ⟨k₀, hk⟩ := eventually_atTop.1 (hlim hs)
    filter_upwards [hfl hs, eventually_ge_atTop ((u ∘ v) k₀)] with n h3 h4
    by_cases e : ∃ k, (u ∘ v) k = n
    · obtain ⟨k, rfl⟩ := e
      rw [mem_preimage, hGw]
      exact hk k (hw.le_iff_le.1 h4)
    · simp only [mem_preimage, G, dite_eq_right e]; exact h3
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 (h l hl0 G hG)
  have h5 := hn _ (hw.le_apply (x := n₀))
  rw [hGw] at h5
  exact g3 (v n₀) h5

theorem diagonal {Q : ℕ → ℕ → Prop} (h : ∀ m, ∀ᶠ n in atTop, Q m n) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ᶠ n in atTop, Q (a n) n := by
  classical
  choose N hN using fun m => eventually_atTop.1 (h m)
  let P (n m : ℕ) : Prop := ∀ j ≤ m, N j ≤ n
  refine ⟨fun n => Nat.findGreatest (P n) n, tendsto_atTop.2 fun m => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop m, (Finset.range (m+1)).eventually_all.2
      fun j _ => eventually_ge_atTop (N j)] with n h1 h2
    exact Nat.le_findGreatest h1 fun j hj => h2 j (Finset.mem_range.2 (by omega))
  · filter_upwards [eventually_ge_atTop (N 0)] with n h1
    have h2 : P n 0 := fun j hj => by rw [Nat.le_zero.1 hj]; exact h1
    exact hN _ n (Nat.findGreatest_spec (Nat.zero_le n) h2 _ le_rfl)

/-! ### Densities in H¹[0,1] -/

section h1
variable (h : H1Density f) {p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hp : SlopeConsistent f p)

theorem near_ext (g : ℝ → ℝ) (η : ℝ) : Near (ext f) (ext g) η ↔ Near f g η := by
  unfold Near
  rw [eVariationOn.eq_of_eqOn (f' := fun y => g y - f y) fun y hy => by
    simp only [ext_eq hy]]

theorem ext_cont {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) : Continuous (ext g) :=
  hg.comp_continuous (by fun_prop) clip_mem

theorem ext_nonzero (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0) : ∀ᵐ x ∂unitVol, ext f x ≠ 0 := by
  unfold unitVol
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hz)] with x hx h1 h2
  have hx' := Ioc_subset_Icc_self hx
  exact h1 ⟨hx', (ext_eq (f := f) hx').symm.trans h2⟩

include h hp

theorem ext_near (η : ℝ) (hη : 0 < η) :
    Rare (ext f) fun n => {X | ¬ Near (ext f) (ext (p n X)) η} := by
  rw [rare_iff h.dens]
  simp only [near_ext, h.law_ext]
  simp only [Near, not_le]
  exact hp.var η hη

/-- **Theorem 1(a).** On a critical grid, with probability tending to one, for all best fits B to the
pilot and C to f at once: the cuts agree up to ε times the number of bins, and so do the counts. -/
theorem pilot_critical (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((cutDiff (G n) B C : ℝ) ≤ ε * occupied X C ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) := by
  have h1 := (rare_iff h.dens).1 (crit_off h.dens (ext_nonzero hz) hl hG
    (fun n X => ext_cont (hp.cont n X)) (ext_near h hp) (by
      obtain ⟨x, hx, h2⟩ := hne
      exact ⟨x, hx, by rwa [ext_eq hx]⟩) hε)
  simpa only [Off, gridFit_ext, h.law_ext] using h1

/-- **Theorem 1(a), the limit.** The counts divided by G tend to ∫ψ(θ), for the pilot and for f. Here
f may be uniform. -/
theorem pilot_critical_limit (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    let Ψ := ∫ x in (0:ℝ)..1, {x | deriv f x ≠ 0}.indicator
      (fun x => psi (deriv f x ^ 2 / (l^3 * f x))) x
    Tendsto (fun n => sampleLaw f n {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((cutDiff (G n) B C : ℝ) ≤ ε * G n ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * G n ∧
        |(occupied X B : ℝ) / G n - Ψ| ≤ ε ∧ |(occupied X C : ℝ) / G n - Ψ| ≤ ε)}) atTop (𝓝 0) := by
  dsimp only
  have h1 := (rare_iff h.dens).1 (crit_share h.dens (ext_nonzero hz) hl hG
    (fun n X => ext_cont (hp.cont n X)) (ext_near h hp) hε)
  simpa only [knotShare_ext, gridFit_ext, h.law_ext] using h1

/-- **Theorem 1(b).** On coarser grids, if f' ≠ 0 almost everywhere, almost all grid points are knots
of every best fit to the pilot and to f, and the ratio of the counts tends to one. -/
theorem pilot_coarse (hs : volume {x ∈ Icc (0:ℝ) 1 | deriv f x = 0} = 0)
    (hG : Tendsto G atTop atTop)
    (hG0 : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((uncut (G n) B : ℝ) ≤ ε * G n ∧ (uncut (G n) C : ℝ) ≤ ε * G n ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) := by
  have h3 := crit_cube hG0
  rw [zero_pow three_ne_zero] at h3
  have hs' : ∀ᵐ x ∂unitVol, deriv (ext f) x ≠ 0 := by
    unfold unitVol
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume 1),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hs)] with x hx hne h1 h2
    have h4 : ext f =ᶠ[𝓝 x] f := by
      filter_upwards [Ioo_mem_nhds hx.1 (hx.2.lt_of_ne hne)] with y hy
      exact ext_eq (Ioo_subset_Icc_self hy)
    exact h1 ⟨Ioc_subset_Icc_self hx, h4.deriv_eq.symm.trans h2⟩
  have h1 := (rare_iff h.dens).1 (coarse_off h.dens (tendsto_natCast_atTop_atTop.comp hG) h3 hs'
    (fun n X => ext_cont (hp.cont n X)) (ext_near h hp) hε)
  simpa only [gridFit_ext, h.law_ext] using h1

/-- **Theorem 1(c).** The statement of (a) is uniform over the grids with
n^(1/3)/Λ ≤ G ≤ Λ n^(1/3), for some Λ → ∞. The grid may not depend on the sample. -/
theorem pilot_uniform (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ Λ : ℕ → ℝ, Tendsto Λ atTop atTop ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) / Λ n ≤ G → (G:ℝ) ≤ Λ n * (n:ℝ)^(1/3:ℝ) →
      sampleLaw f n {X | ∃ B C, GridFit (p n X) X G B ∧ GridFit f X G C ∧
        ¬ ((cutDiff G B C : ℝ) ≤ ε * occupied X C ∧
          |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)} ≤ ENNReal.ofReal ε := by
  have h1 (m : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ)/((m:ℝ)+1) ≤ G →
      (G:ℝ) ≤ ((m:ℝ)+1)*(n:ℝ)^(1/3:ℝ) → sampleLaw f n {X | Off f (p n X) X G (1/((m:ℝ)+1))} ≤
        ENNReal.ofReal (1/((m:ℝ)+1)) :=
    compact_grids (φ := fun n G => sampleLaw f n {X | Off f (p n X) X G (1/((m:ℝ)+1))} ≤
      ENNReal.ofReal (1/((m:ℝ)+1))) (fun l hl G hG =>
        (ENNReal.tendsto_nhds_zero.1 (pilot_critical h hp hz hne hl hG
          (show 0 < 1/((m:ℝ)+1) by positivity))) _ (ENNReal.ofReal_pos.2 (by positivity)))
      (by positivity)
  obtain ⟨a, ha, h2⟩ := diagonal h1
  refine ⟨fun n => (a n:ℝ)+1, tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.comp ha), fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h2, ha.eventually_ge_atTop m] with n h3 h4 G g1 g2
  have h5 : 1/((a n:ℝ)+1) ≤ ε := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ h4)).trans hm.le
  refine le_trans (measure_mono ?_) ((h3 G g1 g2).trans (ENNReal.ofReal_le_ofReal h5))
  rintro X ⟨B, C, fB, fC, h6⟩
  refine ⟨B, C, fB, fC, fun ⟨h7, h8⟩ => h6 ⟨h7.trans ?_, h8.trans ?_⟩⟩ <;> gcongr

end h1

end OracleCount.GridPilot
