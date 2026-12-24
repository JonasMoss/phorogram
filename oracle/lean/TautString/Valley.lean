module

public import TautString.Slope
public import Count.Energy

/-! # The critical zones of a density

The deterministic part of Lemma 3 (`valley_zone`). At a valley q of f, for small ε, there are points
d ≤ q ≤ d' where the area between f and the level f(d) or f(d') is 3ε. The rise of f in the
zone [d, d'] is o(ε^{1/3}). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {f : ℝ → ℝ} {p q q' x ε δ : ℝ}

/-- f moves by o(√t) at a distance t below z, for z in (p,q]. -/
def SlowLeft (f : ℝ → ℝ) (p q : ℝ) : Prop :=
  ∀ η > 0, ∀ z ∈ Ioc p q, ∃ r ∈ Ico p z, ∀ y ∈ Icc r z, (f y - f z)^2 ≤ η*(z-y)

/-- **The left half of a zone.** -/
theorem left_zone (hpq : p < q) (hc : ContinuousOn f (Icc p q)) (hf : AntitoneOn f (Icc p q))
    (hne : f q < f p) (hs : SlowLeft f p q) (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ d ∈ Icc p q,
      3*ε ≤ (∫ s in d..q, (f d - f s)) ∧ (f d - f q)^3 ≤ δ*ε ∧
      ∀ x ∈ Icc p q, (∫ s in x..q, (f x - f s)) < 3*ε → d ≤ x := by
  have hqm : q ∈ Icc p q := ⟨hpq.le, le_rfl⟩
  have hint {y z : ℝ} (h1 : p ≤ y) (h2 : y ≤ z) (h3 : z ≤ q) (c : ℝ) :
      IntervalIntegrable (fun s => c - f s) volume y z := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h2]
    exact continuousOn_const.sub (hc.mono (Icc_subset_Icc h1 h3))
  -- the start z of the flat stretch
  let K := Icc p q ∩ f ⁻¹' {f q}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z, ⟨hz, hfz⟩, hzmin⟩ := hK.exists_isLeast ⟨q, hqm, rfl⟩
  have hfz : f z = f q := hfz
  have hpz : p < z := lt_of_le_of_ne hz.1 fun h => by rw [← h] at hfz; exact hne.ne' hfz
  have hbig (y) (hy : p ≤ y) (hyz : y < z) : f q < f y :=
    lt_of_le_of_ne (hf ⟨hy, hyz.le.trans hz.2⟩ hqm (hyz.le.trans hz.2)) fun h =>
      hyz.not_ge (hzmin ⟨⟨hy, hyz.le.trans hz.2⟩, h.symm⟩)
  obtain ⟨r, hr, hslow⟩ := hs (δ/24) (by positivity) z ⟨hpz, hz.2⟩
  have hrq : r < q := hr.2.trans_le hz.2
  have hr0 : 0 < ∫ s in r..q, (f r - f s) := by
    refine intervalIntegral.integral_pos hrq
      (continuousOn_const.sub (hc.mono (Icc_subset_Icc_left hr.1))) (fun s hs => ?_)
      ⟨q, ⟨hrq.le, le_rfl⟩, sub_pos.mpr (hbig r hr.1 hr.2)⟩
    exact sub_nonneg.mpr (hf ⟨hr.1, hrq.le⟩ ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.le)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < (∫ s in r..q, (f r - f s))/3 by positivity)] with ε hε
  have hcont : ContinuousOn (fun x => ∫ s in x..q, (f x - f s)) (Icc r q) := by
    have h1 : ContinuousOn (fun x => ∫ s in x..q, f s) (Icc r q) := by
      have h2 := intervalIntegral.continuousOn_primitive_interval_left (f := f) (μ := volume)
        (a := r) (b := q) (by
          rw [uIcc_of_le hrq.le]
          exact (hc.mono (Icc_subset_Icc_left hr.1)).integrableOn_Icc)
      rwa [uIcc_of_le hrq.le] at h2
    have h3 : ContinuousOn (fun x => f x * (q-x) - ∫ s in x..q, f s) (Icc r q) :=
      ((hc.mono (Icc_subset_Icc_left hr.1)).mul (by fun_prop)).sub h1
    refine h3.congr fun x hx => ?_
    have h4 : IntervalIntegrable f volume x q := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx.2]; exact hc.mono (Icc_subset_Icc_left (hr.1.trans hx.1))
    simp only
    rw [intervalIntegral.integral_sub intervalIntegrable_const h4, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
  obtain ⟨d, hd, hd3⟩ := intermediate_value_Icc' hrq.le hcont
    (show 3*ε ∈ _ from ⟨by simpa using hε.1.le, by linarith [hε.2]⟩)
  simp only at hd3
  have hdm : d ∈ Icc p q := ⟨hr.1.trans hd.1, hd.2⟩
  refine ⟨d, hdm, hd3.ge, ?_, fun x hx hx3 => ?_⟩
  · rcases le_or_gt z d with hzd | hdz
    · have : f d = f q := le_antisymm (hfz ▸ hf hz hdm hzd) (hf hdm hqm hd.2)
      rw [this, sub_self]; simpa using (mul_pos hδ hε.1).le
    set M := f d - f q with hM
    have hM0 : 0 < M := sub_pos.mpr (hbig d hdm.1 hdz)
    let u := z - 6*M^2/δ
    have h1 := hslow d ⟨hd.1, hdz.le⟩
    rw [hfz] at h1
    have h2 : 6*M^2/δ ≤ (z-d)/4 := by
      rw [div_le_iff₀ hδ]; nlinarith
    have h2' : 0 < 6*M^2/δ := by positivity
    have hdu : d ≤ u := by simp only [u]; linarith
    have huz : u ≤ z := by simp only [u]; linarith
    have h3 := hslow u ⟨hd.1.trans hdu, huz⟩
    rw [hfz, show δ/24*(z-u) = (M/2)^2 by simp only [u]; field_simp; ring] at h3
    have h4 : f u - f q ≤ M/2 := (abs_le_of_sq_le_sq' h3 (by linarith)).2
    have hum : u ∈ Icc p q := ⟨hdm.1.trans hdu, huz.trans hz.2⟩
    have h5 : M/2*(z-u) ≤ ∫ s in u..z, (f d - f s) := by
      have := intervalIntegral.integral_mono_on huz (intervalIntegrable_const (c := M/2))
        (hint hum.1 huz hz.2 (f d)) fun s hs => by
          have := hf hum ⟨hum.1.trans hs.1, hs.2.trans hz.2⟩ hs.1
          linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
    have h6 : 0 ≤ ∫ s in d..u, (f d - f s) := intervalIntegral.integral_nonneg hdu fun s hs =>
      sub_nonneg.mpr (hf hdm ⟨hdm.1.trans hs.1, hs.2.trans hum.2⟩ hs.1)
    have h7 : 0 ≤ ∫ s in z..q, (f d - f s) := intervalIntegral.integral_nonneg hz.2 fun s hs =>
      sub_nonneg.mpr (hf hdm ⟨hz.1.trans hs.1, hs.2⟩ (hdz.le.trans hs.1))
    have h8 := intervalIntegral.integral_add_adjacent_intervals (hint hdm.1 hdu hum.2 (f d))
      (hint hum.1 huz hz.2 (f d))
    have h9 := intervalIntegral.integral_add_adjacent_intervals (hint hdm.1 hdz.le hz.2 (f d))
      (hint hz.1 hz.2 le_rfl (f d))
    have h10 : M/2*(z-u) = 3*M^3/δ := by simp only [u]; field_simp; ring
    have h11 : 3*M^3/δ ≤ 3*ε := by linarith
    rw [div_le_iff₀ hδ] at h11; linarith
  · by_contra hxd
    rw [not_le] at hxd
    have h1 : 0 ≤ ∫ s in x..d, (f x - f s) := intervalIntegral.integral_nonneg hxd.le fun s hs =>
      sub_nonneg.mpr (hf hx ⟨hx.1.trans hs.1, hs.2.trans hd.2⟩ hs.1)
    have h2 := intervalIntegral.integral_mono_on hd.2 (hint hdm.1 hd.2 le_rfl (f d))
      (hint hdm.1 hd.2 le_rfl (f x)) fun s _ => sub_le_sub_right (hf hx hdm hxd.le) _
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hint hx.1 hxd.le hd.2 (f x))
      (hint hdm.1 hd.2 le_rfl (f x))
    linarith

/-- f is continuous on [0,1] and moves by o(√t) at a distance t of every point. -/
structure Slow (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  left : ∀ p q, 0 ≤ p → q ≤ 1 → SlowLeft f p q
  right : ∀ p q, 0 ≤ p → q ≤ 1 → SlowLeft (fun x => f (1-x)) p q

theorem Slow.neg (h : Slow f) : Slow fun x => -f x where
  cont := h.cont.neg
  left p q hp hq η hη z hz := by
    simpa only [neg_sub_neg, ← sub_sq_comm] using h.left p q hp hq η hη z hz
  right p q hp hq η hη z hz := by
    simpa only [neg_sub_neg, ← sub_sq_comm] using h.right p q hp hq η hη z hz

theorem Dens.slowLeft {g : ℝ → ℝ} (h : Dens f g) (p q : ℝ) : SlowLeft f p q := by
  intro η hη z hz
  have hc : ContinuousOn (fun x => ∫ s in x..z, g s ^ 2) (Icc p z) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (f := fun s => g s ^ 2)
      (μ := volume) (a := p) (b := z) (by
        rw [uIcc_of_le hz.1.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1.le).mp (h.sq p z))
    rwa [uIcc_of_le hz.1.le] at this
  have h1 := (hc z ⟨hz.1.le, le_rfl⟩).mono_left (nhdsWithin_mono z Ico_subset_Icc_self)
  simp only [intervalIntegral.integral_same] at h1
  have hne : (𝓝[Ico p z] z).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hz.1]; infer_instance
  obtain ⟨r, h2, hr⟩ := ((h1.eventually_lt_const hη).and self_mem_nhdsWithin).exists
  refine ⟨r, hr, fun y hy => ?_⟩
  rcases hy.2.eq_or_lt with rfl | hyz
  · simp
  have h3 := integral_cauchy hyz (h.int y z) (h.sq y z)
  rw [← h.ftc] at h3
  have h4 : ∫ s in y..z, g s ^ 2 ≤ ∫ s in r..z, g s ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.sq r y) (h.sq y z)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hy.1 fun s _ => sq_nonneg (g s)]
  have h5 : (z-y) * ∫ s in y..z, g s ^ 2 ≤ (z-y)*η :=
    mul_le_mul_of_nonneg_left (h4.trans h2.le) (by linarith)
  nlinarith

theorem SlowLeft.congr {f' : ℝ → ℝ} (h : SlowLeft f p q) (he : ∀ x ∈ Icc p q, f x = f' x) :
    SlowLeft f' p q := fun η hη z hz => by
  obtain ⟨r, hr, h1⟩ := h η hη z hz
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [← he y ⟨hr.1.trans hy.1, hy.2.trans hz.2⟩, ← he z ⟨hz.1.le, hz.2⟩]; exact h1 y hy

theorem h1_slow (h : H1Density f) : Slow f where
  cont := by have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  left p q hp hq := (Dens.slowLeft h.dens p q).congr fun x hx => ext_eq ⟨hp.trans hx.1, hx.2.trans hq⟩
  right p q hp hq := by
    have hd := h.dens
    refine SlowLeft.congr (f := fun x => ext f (1-x)) (Dens.slowLeft
      (g := fun x => -(Ioc (0:ℝ) 1).indicator (deriv f) (1-x)) ?_ p q) fun x hx =>
        ext_eq ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨hd.cont.comp (by fun_prop), fun x => hd.nonneg _, fun a b => ?_, fun a b => ?_,
      fun a b => ?_, ?_⟩
    · have := (hd.int (1-a) (1-b)).comp_sub_left 1
      simp only [sub_sub_cancel] at this
      exact this.neg
    · simpa using (hd.sq (1-a) (1-b)).comp_sub_left 1
    · rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
        (fun x => (Ioc (0:ℝ) 1).indicator (deriv f) x) 1, ← hd.ftc]; ring
    · rw [intervalIntegral.integral_comp_sub_left (fun x => ext f x) 1]; simpa using hd.mass

/-- **The zone at a valley.** -/
theorem valley_zone (hs : Slow f) (hq : q ∈ Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hl : q = 0 ∨ 0 ≤ p ∧ p < q ∧ AntitoneOn f (Icc p q) ∧ f q < f p)
    (hr : q = 1 ∨ q' ≤ 1 ∧ q < q' ∧ MonotoneOn f (Icc q q') ∧ f q < f q') :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ d d' M, Valley f ε d q d' ∧ 0 ≤ M ∧ M^3 ≤ δ*ε ∧
      (∀ s ∈ Icc d d', f s ≤ f q + M ∧ f q ≤ f s) ∧
      (q ≠ 0 → ∀ x ∈ Icc p q, (∫ s in x..q, (f x - f s)) < 3*ε → d ≤ x) ∧
      (q ≠ 1 → ∀ x ∈ Icc q q', (∫ s in q..x, (f x - f s)) < 3*ε → x ≤ d') := by
  have HL : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ d, 0 ≤ d ∧ d ≤ q ∧ (q = 0 ∨ ∃ p, 0 ≤ p ∧ p ≤ d ∧
      AntitoneOn f (Icc p q) ∧ 3*ε ≤ ∫ s in d..q, (f d - f s)) ∧ 0 ≤ f d - f q ∧
      (f d - f q)^3 ≤ δ*ε ∧ (∀ s ∈ Icc d q, f s ≤ f d ∧ f q ≤ f s) ∧
      (q ≠ 0 → ∀ x ∈ Icc p q, (∫ s in x..q, (f x - f s)) < 3*ε → d ≤ x) := by
    rcases hl with rfl | ⟨h1, h2, h3, h4⟩
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ⟨0, le_rfl, le_rfl, .inl rfl, by simp, ?_, fun s hs => ?_, fun h => absurd rfl h⟩
      · simpa using (mul_pos hδ hε).le
      · rw [le_antisymm hs.2 hs.1]; exact ⟨le_rfl, le_rfl⟩
    · filter_upwards [left_zone h2 (hs.cont.mono (Icc_subset_Icc h1 hq.2)) h3 h4
        (hs.left p q h1 hq.2) hδ] with ε ⟨d, hd, h5, h6, h7⟩
      have hqm : q ∈ Icc p q := ⟨h2.le, le_rfl⟩
      exact ⟨d, h1.trans hd.1, hd.2, .inr ⟨p, h1, hd.1, h3, h5⟩, sub_nonneg.mpr (h3 hd hqm hd.2), h6,
        fun s hs => ⟨h3 hd ⟨hd.1.trans hs.1, hs.2⟩ hs.1, h3 ⟨hd.1.trans hs.1, hs.2⟩ hqm hs.2⟩, fun _ => h7⟩
  have HR : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ d, q ≤ d ∧ d ≤ 1 ∧ (q = 1 ∨ ∃ q', q' ≤ 1 ∧ d ≤ q' ∧
      MonotoneOn f (Icc q q') ∧ 3*ε ≤ ∫ s in q..d, (f d - f s)) ∧ 0 ≤ f d - f q ∧
      (f d - f q)^3 ≤ δ*ε ∧ (∀ s ∈ Icc q d, f s ≤ f d ∧ f q ≤ f s) ∧
      (q ≠ 1 → ∀ x ∈ Icc q q', (∫ s in q..x, (f x - f s)) < 3*ε → x ≤ d) := by
    rcases hr with rfl | ⟨h1, h2, h3, h4⟩
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ⟨1, le_rfl, le_rfl, .inl rfl, by simp, ?_, fun s hs => ?_, fun h => absurd rfl h⟩
      · simpa using (mul_pos hδ hε).le
      · rw [le_antisymm hs.2 hs.1]; exact ⟨le_rfl, le_rfl⟩
    · have hcomp (y : ℝ) : ∫ s in (1-y)..(1-q), (f y - f (1-s)) = ∫ s in q..y, (f y - f s) := by
        rw [intervalIntegral.integral_comp_sub_left (fun s => f y - f s) 1]; simp
      have hmaps : MapsTo (fun x => 1-x) (Icc (1-q') (1-q)) (Icc q q') := fun x hx =>
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      filter_upwards [left_zone (f := fun x => f (1-x)) (p := 1-q') (q := 1-q) (by linarith)
        ((hs.cont.mono (Icc_subset_Icc hq.1 h1)).comp (by fun_prop) hmaps)
        (fun x hx y hy hxy => h3 (hmaps hy) (hmaps hx) (by linarith)) (by simpa using h4)
        (hs.right _ _ (by linarith) (by linarith [hq.1])) hδ] with ε ⟨d, hd, h5, h6, h7⟩
      have hd' := hmaps hd
      simp only at hd'
      have hqm : q ∈ Icc q q' := ⟨le_rfl, h2.le⟩
      have h8 := hcomp (1-d)
      rw [sub_sub_cancel] at h8
      simp only [sub_sub_cancel] at h6
      refine ⟨1-d, hd'.1, hd'.2.trans h1, .inr ⟨q', h1, hd'.2, h3, h8 ▸ h5⟩,
        sub_nonneg.mpr (h3 hqm hd' hd'.1), h6,
        fun s hs => ⟨h3 ⟨hs.1, hs.2.trans hd'.2⟩ hd' hs.2, h3 hqm ⟨hs.1, hs.2.trans hd'.2⟩ hs.1⟩,
        fun _ x hx hx3 => ?_⟩
      have := h7 (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by
        simp only [sub_sub_cancel]; rw [hcomp]; exact hx3)
      linarith
  filter_upwards [HL, HR] with ε ⟨d, a1, a2, a3, a4, a5, a6, a7⟩ ⟨d', b1, b2, b3, b4, b5, b6, b7⟩
  refine ⟨d, d', max (f d - f q) (f d' - f q), ⟨a1, a2, b1, b2, a3, b3⟩, le_max_of_le_left a4, ?_,
    fun s hs => ?_, a7, b7⟩
  · rcases max_choice (f d - f q) (f d' - f q) with h | h <;> rw [h] <;> assumption
  · have h1 := le_max_left (f d - f q) (f d' - f q)
    have h2 := le_max_right (f d - f q) (f d' - f q)
    rcases le_total s q with h | h
    · have := a6 s ⟨hs.1, h⟩; exact ⟨by linarith [this.1], this.2⟩
    · have := b6 s ⟨h, hs.2⟩; exact ⟨by linarith [this.1], this.2⟩

end OracleCount.TautString
