module

public import RegularSecond.Shared.BestLoss
public import RegularSecond.Select.Unit
public import RegularSecond.LineGap.Interface

/-! # A unit interval on which f is not constant

The conditional density g on it is in H¹[0,1], so everything known on [0,1] applies to the
observations in it. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {f f' : ℝ → ℝ} {Ω : Set ℝ}

theorem line_continuous (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') : ContinuousOn f Ω := by
  have h0 : (0:ℝ) ∈ Ω := by rcases hΩ with rfl | rfl <;> simp
  have h1 : ContinuousOn (fun y => f 0 + ∫ t in (0:ℝ)..y, f' t) Ω := by
    refine continuousOn_const.add (Continuous.continuousOn
      (intervalIntegral.continuous_primitive (fun u v => ?_) 0))
    exact ((hf.slope.locallyIntegrable one_le_two).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  exact h1.congr fun y hy => by
    beta_reduce; rw [← hf.ftc 0 h0 y hy]; ring

theorem line_measurableSet (hΩ : Ω ∈ lineDomains) : MeasurableSet Ω := by
  rcases hΩ with rfl | rfl
  exacts [.univ, measurableSet_Ici]

theorem line_weak (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') : WeakDensity f := by
  have hc := line_continuous hΩ hf
  have hm := line_measurableSet hΩ
  refine ⟨hf.nonneg, hf.integrable, hf.mass, hf.sq, ?_, fun l r => ?_⟩
  · have : f = Ω.indicator f := by
      ext x; by_cases h : x ∈ Ω
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, (hf.outside x h).1]
    rw [this]
    classical
    have e : Ω.indicator f = Ω.piecewise f fun _ => 0 := by
      ext x; by_cases h : x ∈ Ω <;> simp [h]
    rw [e]
    exact hc.measurable_piecewise continuousOn_const hm
  · have hcl : IsClosed Ω := by
      rcases hΩ with rfl | rfl
      exacts [isClosed_univ, isClosed_Ici]
    obtain ⟨B, hB⟩ := (isCompact_Icc.inter_left hcl).bddAbove_image
      (hc.mono (inter_subset_left (t := Icc l r)))
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ Ω
    · exact (hB (mem_image_of_mem f ⟨h, hx⟩)).trans (le_max_left _ _)
    · rw [(hf.outside x h).1]; exact le_max_right _ _

/-- f' is not zero. -/
theorem slope_pos (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') : 0 < ∫ x, f' x ^ 2 := by
  have h0 : (0:ℝ) ∈ Ω := by rcases hΩ with rfl | rfl <;> simp
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.slope.integrable_sq).1 h.symm
  have h2 : f' =ᵐ[volume] 0 := by
    filter_upwards [h1] with x hx
    simpa using hx
  have h3 (y) (hy : y ∈ Ω) : f y = f 0 := by
    have := hf.ftc 0 h0 y hy
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)
      (h2.mono fun x hx _ => hx), intervalIntegral.integral_zero] at this
    linarith
  have h4 : Ici (0:ℝ) ⊆ Ω := by rcases hΩ with rfl | rfl <;> simp
  have h5 : IntegrableOn (fun _ : ℝ => f 0) (Ici 0) :=
    hf.integrable.integrableOn.congr_fun (fun y hy => h3 y (h4 hy)) measurableSet_Ici
  rw [integrableOn_const_iff] at h5
  simp only [Real.volume_Ici, lt_self_iff_false, or_false] at h5
  have h7 : ∀ x, f x = 0 := fun x => by
    by_cases hx : x ∈ Ω
    · rw [h3 x hx]; simpa using h5
    · exact (hf.outside x hx).1
  have := hf.mass
  simp [h7] at this

/-- The probability of the unit interval. -/
def pj (f : ℝ → ℝ) (j : ℤ) : ℝ := ∫ x in Ioc (j:ℝ) (j + 1), f x

/-- The conditional density. -/
def bar (f : ℝ → ℝ) (j : ℤ) (p : ℝ) (x : ℝ) : ℝ := if x ∈ Icc (0:ℝ) 1 then f (j + x) / p else 0

theorem interval_shift (u : ℝ → ℝ) (j : ℤ) (x y : ℝ) :
    ∫ t in x..y, u (j + t) = ∫ t in (j + x)..(j + y), u t :=
  intervalIntegral.integral_comp_add_left u (j:ℝ)

theorem exists_unit (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') : ∃ j : ℤ,
    Icc (j:ℝ) (j + 1) ⊆ Ω ∧ 0 < pj f j ∧ UnitH1 (bar f j (pj f j)) (fun x => f' (j + x) / pj f j) := by
  have hw := line_weak hΩ hf
  obtain ⟨j, hj⟩ : ∃ j : ℤ, 0 < ∫ x in cell 1 0 j, f' x ^ 2 := by
    by_contra h
    push Not at h
    have h1 := (hasSum_cells (h := 1) (a := 0) one_pos hf.slope.integrable_sq)
    have h2 := h1.tsum_eq
    have h3 : ∀ j : ℤ, ∫ x in cell 1 0 j, f' x ^ 2 = 0 := fun j =>
      le_antisymm (h j) (integral_nonneg fun _ => sq_nonneg _)
    simp only [h3, tsum_zero] at h2
    exact (slope_pos hΩ hf).ne h2
  have hcell : cell 1 0 j = Ioc (j:ℝ) (j + 1) := by simp [cell]
  rw [hcell] at hj
  have hsub : Icc (j:ℝ) (j + 1) ⊆ Ω := by
    rcases hΩ with rfl | rfl
    · exact subset_univ _
    · by_contra h
      have hj0 : j < 0 := by
        by_contra h0
        refine h fun x hx => ?_
        have : (0:ℝ) ≤ j := by exact_mod_cast not_lt.1 h0
        exact this.trans hx.1
      have hj1 : (j:ℝ) + 1 ≤ 0 := by exact_mod_cast hj0
      have : ∫ x in Ioc (j:ℝ) (j + 1), f' x ^ 2 = 0 := by
        rw [setIntegral_congr_ae (g := fun _ => 0) measurableSet_Ioc, integral_zero]
        have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
        filter_upwards [h0] with x hx0 hx
        have : x ∉ Ici (0:ℝ) := fun h2 => hx0 (le_antisymm (hx.2.trans hj1) h2)
        rw [(hf.outside x this).2]; norm_num
      linarith
  have hcont := (line_continuous hΩ hf).mono hsub
  have hp0 : 0 ≤ pj f j := integral_nonneg fun _ => hf.nonneg _
  have hle : (j:ℝ) ≤ j + 1 := by linarith
  have hp : 0 < pj f j := by
    refine lt_of_le_of_ne hp0 fun h => ?_
    -- f = 0 on the interval, so f' = 0 almost everywhere on it
    have h1 : ∫ x in (j:ℝ)..(j + 1), f x = 0 := by
      rw [intervalIntegral.integral_of_le hle]; exact h.symm
    have h2 : ∀ x ∈ Icc (j:ℝ) (j + 1), f x = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨c, hc, hc0⟩ := hne
      have := intervalIntegral.integral_pos (by linarith : (j:ℝ) < j + 1) hcont
        (fun x _ => hf.nonneg x) ⟨c, hc, lt_of_le_of_ne (hf.nonneg c) hc0.symm⟩
      linarith
    have h3 : ∀ x ∈ Icc (j:ℝ) (j + 1), ∀ y ∈ Icc (j:ℝ) (j + 1), ∫ t in x..y, f' t = 0 :=
      fun x hx y hy => by rw [← hf.ftc x (hsub hx) y (hsub hy), h2 x hx, h2 y hy, sub_zero]
    have hi : IntegrableOn f' (Ioc (j:ℝ) (j + 1)) :=
      ((hf.slope.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    let u : ℝ → ℝ := (Ioc (j:ℝ) (j + 1)).indicator f'
    have hu : Integrable u := hi.integrable_indicator measurableSet_Ioc
    have h4 : ∀ x y : ℝ, x ≤ y → ∫ t in Ioc x y, u t = 0 := fun x y hxy => by
      rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc]
      rcases le_or_gt (min y (j + 1)) (max x j) with h5 | h5
      · rw [show x ⊔ (j:ℝ) = max x j from rfl, show y ⊓ ((j:ℝ) + 1) = min y (j + 1) from rfl,
          Ioc_eq_empty (not_lt.2 h5)]; simp
      · change ∫ t in Ioc (max x j) (min y (j + 1)), f' t = 0
        rw [← intervalIntegral.integral_of_le h5.le]
        exact h3 _ ⟨le_max_right _ _, h5.le.trans (min_le_right _ _)⟩ _
          ⟨(le_max_right _ _).trans h5.le, min_le_right _ _⟩
    have h5 : u =ᵐ[volume] 0 := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq u 0 hu (integrable_zero _ _ _) ?_
      have hfin : ∀ s, MeasurableSet s → ∫ t in s, u t = 0 := by
        intro s hs
        have h6 := MeasurableSpace.induction_on_inter
          (C := fun s _ => ∫ t in s, u t = 0) (borel_eq_generateFrom_Ioc ℝ ▸ BorelSpace.measurable_eq)
          (isPiSystem_Ioc (id : ℝ → ℝ) id) (by simp) (by
            rintro _ ⟨x, y, hxy, rfl⟩; exact h4 x y hxy.le) (by
            intro t ht h7
            have h8 := integral_add_compl ht hu
            have h9 : ∫ t, u t = 0 := by
              have := h4 j (j + 1) hle
              rwa [setIntegral_indicator measurableSet_Ioc, inter_self,
                ← integral_indicator measurableSet_Ioc] at this
            linarith) (by
            intro t hd hm h7
            rw [integral_iUnion hm hd hu.integrableOn]; simp [h7]) s hs
        exact h6
      intro s hs _
      rw [hfin s hs]; simp
    have : ∫ x in Ioc (j:ℝ) (j + 1), f' x ^ 2 = 0 := by
      rw [setIntegral_congr_ae (g := fun _ => 0) measurableSet_Ioc, integral_zero]
      filter_upwards [h5] with x hx hx'
      have : f' x = 0 := by simpa [u, hx'] using hx
      rw [this]; norm_num
    linarith
  refine ⟨j, hsub, hp, ?_, fun x => ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · intro x hx; exact ite_eq_right hx
  · unfold bar; split_ifs; exacts [div_nonneg (hf.nonneg _) hp0, le_rfl]
  · have : ∫ x in (0:ℝ)..1, bar f j (pj f j) x = ∫ x in (0:ℝ)..1, f (j + x) / pj f j := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact ite_eq_left hx
    rw [this, intervalIntegral.integral_div, interval_shift, add_zero,
      intervalIntegral.integral_of_le hle]
    exact div_self hp.ne'
  · have h1 : MemLp (fun x => f' (j + x)) 2 volume :=
      hf.slope.comp_measurePreserving (measurePreserving_add_left volume (j:ℝ))
    have h2 := h1.restrict (Icc 0 1)
    simpa only [div_eq_inv_mul] using h2.const_mul (pj f j)⁻¹
  · have h1 : (j:ℝ) + x ∈ Icc (j:ℝ) (j + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : (j:ℝ) ∈ Icc (j:ℝ) (j + 1) := ⟨le_rfl, hle⟩
    have h3 := hf.ftc _ (hsub h2) _ (hsub h1)
    rw [bar, bar, ite_eq_left hx, ite_eq_left (by simp), intervalIntegral.integral_div,
      interval_shift, add_zero, ← h3]
    ring
  · have : ∫ x in (0:ℝ)..1, (f' (j + x) / pj f j) ^ 2 =
        (∫ x in Ioc (j:ℝ) (j + 1), f' x ^ 2) / pj f j ^ 2 := by
      simp only [div_pow]
      rw [intervalIntegral.integral_div, interval_shift (fun x => f' x ^ 2), add_zero,
        intervalIntegral.integral_of_le hle]
    rw [this]; positivity

end OracleCount.RegularSecond.LineGap
