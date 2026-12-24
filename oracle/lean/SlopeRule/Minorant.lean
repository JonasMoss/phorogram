module

public import SlopeRule.Path

/-! # A very steep slope gives the greatest convex minorant

`IsMinorant X B`: the integral of the histogram with bins B is the greatest convex minorant of the
empirical distribution function. So the histogram is the monotone (Grenander) estimate. It exists for
every sample (`exists_minorant`), and it is the greatest convex function below the empirical
distribution function (`IsMinorant.convexOn`, `IsMinorant.greatest`).
`steep_minorant`: if f' > 0, every minimizer with the slope σ f' over a finite menu that contains B is
this histogram, once σ is large. `le_minorant`: for σ ≥ 1 no minimizer has a larger loss.
`steep_limit` is both for all partitions with knots in a finite set that contains the sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {l r x y : ℝ} {e : ℝ × ℝ}

/-- The integral of the histogram is below the empirical distribution function, and convex. -/
structure IsMinorant {n : ℕ} (X : Fin n → ℝ) (B : Bins) : Prop where
  part : FreePartition B
  below : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ gapF X B x
  mono : ∀ e ∈ B, ∀ g ∈ B, e.2 ≤ g.1 → sampleHeight X e.1 e.2 ≤ sampleHeight X g.1 g.2

theorem IsMinorant.monotoneOn (h : IsMinorant X B) : MonotoneOn (histogram X B) (Ico 0 1) := by
  intro x hx y hy hxy
  obtain ⟨e, he, hxe⟩ := h.part.covers x hx
  obtain ⟨g, hg, hyg⟩ := h.part.covers y hy
  rw [h.part.histogram_eq X he hxe, h.part.histogram_eq X hg hyg]
  rcases h.part.sep e he g hg with rfl | h1 | h1
  · exact le_rfl
  · exact h.mono e he g hg h1
  · exact ((hyg.2.trans_le h1).not_ge (hxe.1.trans hxy)).elim

theorem gap_left (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (he : e ∈ B) :
    gapF X B e.1 = 0 := by
  rw [gap_bin hX hB he ⟨le_rfl, (hB.proper e he).2.1.le⟩, sampleMass_eq X le_rfl]; ring

theorem gap_right (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (he : e ∈ B) :
    gapF X B e.2 = 0 := by
  have h := (hB.proper e he).2.1
  rw [gap_bin hX hB he ⟨h.le, le_rfl⟩, sampleHeight, div_mul_cancel₀ _ (sub_pos.mpr h).ne', sub_self]

/-- The path of a minorant grows at most at its last rate before y, and at least so after y. -/
theorem IsMinorant.rates (h : IsMinorant X B) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) {z : ℝ}
    (hyz : y ≤ z) (hz : z ≤ 1) :
    (∫ t in (0:ℝ)..y, histogram X B t) - ∫ t in (0:ℝ)..x, histogram X B t ≤
      (y - x) * histogram X B y ∧
    (z - y) * histogram X B y ≤
      (∫ t in (0:ℝ)..z, histogram X B t) - ∫ t in (0:ℝ)..y, histogram X B t := by
  have hm : y ∈ Ico (0:ℝ) 1 := ⟨hx.trans hxy, hy⟩
  rw [path_sub h.part X hx hxy hy.le, path_sub h.part X hm.1 hyz hz]
  constructor
  · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hxy (hist_int h.part X hx hxy hy.le)
      intervalIntegrable_const fun t ht =>
        h.monotoneOn ⟨hx.trans ht.1, ht.2.trans_lt hy⟩ hm ht.2
  · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hyz intervalIntegrable_const
      (hist_int h.part X hm.1 hyz hz) fun t ht =>
        h.monotoneOn hm ⟨hm.1.trans ht.1.le, ht.2.trans_le hz⟩ ht.1.le

theorem IsMinorant.convexOn (h : IsMinorant X B) :
    ConvexOn ℝ (Icc 0 1) fun x => ∫ t in (0:ℝ)..x, histogram X B t := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc 0 1) fun {x y z} hx hz hxy hyz => ?_
  obtain ⟨h1, h2⟩ := h.rates hx.1 hxy.le (hyz.trans_le hz.2) hyz.le hz.2
  rw [mul_comm] at h1 h2
  exact ((div_le_iff₀ (sub_pos.mpr hxy)).mpr h1).trans ((le_div_iff₀ (sub_pos.mpr hyz)).mpr h2)

/-- **The path is the greatest convex minorant** of the empirical distribution function (the version
that is continuous from the left). -/
theorem IsMinorant.greatest (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (h : IsMinorant X B) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Icc 0 1) g) (hle : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ leftCDF X x)
    (hx : x ∈ Ico (0:ℝ) 1) : g x ≤ ∫ t in (0:ℝ)..x, histogram X B t := by
  obtain ⟨e, he, hxe⟩ := h.part.covers x hx
  obtain ⟨e0, e1, e2⟩ := h.part.proper e he
  have m1 : e.1 ∈ Icc (0:ℝ) 1 := ⟨e0, e1.le.trans e2⟩
  have m2 : e.2 ∈ Icc (0:ℝ) 1 := ⟨e0.trans e1.le, e2⟩
  have d : 0 < e.2 - e.1 := sub_pos.mpr e1
  have k := hg.2 m1 m2 (div_nonneg (sub_nonneg.mpr hxe.2.le) d.le)
    (div_nonneg (sub_nonneg.mpr hxe.1) d.le) (by field_simp; ring)
  simp only [smul_eq_mul] at k
  have hxx : (e.2 - x) / (e.2 - e.1) * e.1 + (x - e.1) / (e.2 - e.1) * e.2 = x := by
    field_simp; ring
  rw [hxx] at k
  refine k.trans ?_
  have k1 := mul_le_mul_of_nonneg_left (hle _ m1) (div_nonneg (sub_nonneg.mpr hxe.2.le) d.le)
  have k2 := mul_le_mul_of_nonneg_left (hle _ m2) (div_nonneg (sub_nonneg.mpr hxe.1) d.le)
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  rw [h.part.integral_eq_fittedCDF (fun i => (hX i).1) he (Ico_subset_Icc_self hxe), fittedCDF,
    sampleHeight, sampleMass_eq X e1.le]
  field_simp; ring

/-- **The greatest minorant.** The path of the minorant is below the path of every histogram. -/
theorem minorant_gap (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (h : IsMinorant X B) (hC : FreePartition C)
    (hx : x ∈ Ico (0:ℝ) 1) : gapF X C x ≤ gapF X B x := by
  obtain ⟨c, hc, hxc⟩ := hC.covers x hx
  obtain ⟨c0, c1, c2⟩ := hC.proper c hc
  have hl := h.below c.1 ⟨c0, c1.le.trans c2⟩
  have hr := h.below c.2 ⟨c0.trans c1.le, c2⟩
  have gl := gap_left hX hC hc
  have gr := gap_right hX hC hc
  have gx := gap_bin hX hC hc (Ico_subset_Icc_self hxc)
  have gr' := gap_bin hX hC hc ⟨c1.le, le_rfl⟩
  rw [sampleMass_eq X hxc.1] at gx
  rw [sampleMass_eq X c1.le, gr] at gr'
  obtain ⟨m1, m2⟩ := h.rates c0 hxc.1 hx.2 hxc.2.le c2
  rw [gapF] at hl hr
  have e1 : gapF X B x = leftCDF X x - ∫ t in (0:ℝ)..x, histogram X B t := rfl
  set H := sampleHeight X c.1 c.2
  set k := histogram X B x
  set Pl := ∫ t in (0:ℝ)..c.1, histogram X B t
  set Px := ∫ t in (0:ℝ)..x, histogram X B t
  set Pr := ∫ t in (0:ℝ)..c.2, histogram X B t
  have a1 : 0 ≤ x - c.1 := by linarith [hxc.1]
  have a2 : 0 < c.2 - x := by linarith [hxc.2]
  have q1 := mul_le_mul_of_nonneg_left (show Px - Pl ≤ (x - c.1) * k from m1) a2.le
  have q2 := mul_le_mul_of_nonneg_left (show (c.2 - x) * k ≤ Pr - Px from m2) a1
  have q3 := mul_nonneg a2.le hl
  have q4 := mul_nonneg a1 hr
  have q5 : 0 ≤ (c.2 - c.1) * (leftCDF X c.1 + H * (x - c.1) - Px) := by
    have : leftCDF X c.2 = leftCDF X c.1 + H * (c.2 - c.1) := by linarith
    rw [this] at q4
    linarith [q1, q2, q3, q4,
      (by ring : (c.2 - x) * (Px - Pl) = c.2*Px - c.2*Pl - x*Px + x*Pl),
      (by ring : (c.2 - x) * ((x - c.1) * k) = (x - c.1) * ((c.2 - x) * k)),
      (by ring : (x - c.1) * (Pr - Px) = x*Pr - x*Px - c.1*Pr + c.1*Px),
      (by ring : (c.2 - x) * (leftCDF X c.1 - Pl) + (x - c.1) * (leftCDF X c.1 + H * (c.2 - c.1) - Pr)
        = (c.2 - c.1) * (leftCDF X c.1 + H * (x - c.1)) - (c.2*Pl - x*Pl) - (x*Pr - c.1*Pr)),
      (by ring : (c.2 - c.1) * (leftCDF X c.1 + H * (x - c.1) - Px) =
        (c.2 - c.1) * (leftCDF X c.1 + H * (x - c.1)) - (c.2*Px - c.1*Px))]
  have q6 := nonneg_of_mul_nonneg_right q5 (sub_pos.mpr c1)
  rw [e1, gx]; linarith

/-- Histograms with equal paths are equal. -/
theorem hist_of_gap (hB : FreePartition B) (hC : FreePartition C)
    (h : ∀ x ∈ Icc (0:ℝ) 1, gapF X B x = gapF X C x) (hx : x ∈ Ico (0:ℝ) 1) :
    histogram X B x = histogram X C x := by
  obtain ⟨e, he, hxe⟩ := hB.covers x hx
  obtain ⟨g, hg, hxg⟩ := hC.covers x hx
  have e2 := (hB.proper e he).2.2
  set y := min e.2 g.2
  have hxy : x < y := lt_min hxe.2 hxg.2
  have hy : y ≤ 1 := (min_le_left _ _).trans e2
  have key {A : Bins} (hA : FreePartition A) {a : ℝ × ℝ} (ha : a ∈ A) (hxa : x ∈ Ico a.1 a.2)
      (hya : y ≤ a.2) : ∫ t in x..y, histogram X A t = (y - x) * histogram X A x := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const, intervalIntegral.integral_of_le hxy.le,
      intervalIntegral.integral_of_le hxy.le, ← integral_Ico_eq_integral_Ioc,
      ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    rw [hA.histogram_eq X ha hxa, hA.histogram_eq X ha ⟨hxa.1.trans ht.1, ht.2.trans_le hya⟩]
  have k1 := key hB he hxe (min_le_left _ _)
  have k2 := key hC hg hxg (min_le_right _ _)
  rw [← path_sub hB X hx.1 hxy.le hy] at k1
  rw [← path_sub hC X hx.1 hxy.le hy] at k2
  have h1 := h x (Ico_subset_Icc_self hx)
  have h2 := h y ⟨hx.1.trans hxy.le, hy⟩
  rw [gapF, gapF] at h1 h2
  have h3 : (y - x) * histogram X B x = (y - x) * histogram X C x := by linarith
  exact mul_left_cancel₀ (sub_pos.mpr hxy).ne' h3

/-- The minorant has the largest integral against f'. With equality the histograms are equal. -/
theorem minorant_pairing (h : H1Density f) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hf : ∀ᵐ x ∂unitVol, 0 < deriv f x) (hB : IsMinorant X B) (hC : FreePartition C) :
    (∫ x in (0:ℝ)..1, gapF X C x * deriv f x) ≤ (∫ x in (0:ℝ)..1, gapF X B x * deriv f x) ∧
    ((∫ x in (0:ℝ)..1, gapF X C x * deriv f x) = (∫ x in (0:ℝ)..1, gapF X B x * deriv f x) →
      ∀ x ∈ Icc (0:ℝ) 1, gapF X C x = gapF X B x) := by
  have hd := deriv_memLp h
  have i1 := (gap_memLp hC X).integrable_mul hd
  have i2 := (gap_memLp hB.part X).integrable_mul hd
  have hlt : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 := by
    have h1 : ∀ᵐ x : ℝ ∂unitVol, x ≠ 1 := ae_restrict_of_ae (Measure.ae_ne volume 1)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with x h1 h2
    exact ⟨h2.1.le, lt_of_le_of_ne h2.2 h1⟩
  have hle : ∀ᵐ x ∂unitVol, gapF X C x * deriv f x ≤ gapF X B x * deriv f x := by
    filter_upwards [hf, hlt] with x h1 h2
    exact mul_le_mul_of_nonneg_right (minorant_gap hX hB hC h2) h1.le
  rw [unit_int, unit_int]
  refine ⟨integral_mono_ae i1 i2 hle, fun heq => ?_⟩
  have h1 := (integral_eq_iff_of_ae_le i1 i2 hle).mp heq
  have h2 : ∀ᵐ x ∂unitVol, gapF X C x = gapF X B x := by
    filter_upwards [h1, hf] with x h1 h2
    exact mul_right_cancel₀ h2.ne' h1
  have hc {A : Bins} (hA : FreePartition A) :
      ContinuousOn (fun x => ∫ t in (0:ℝ)..x, histogram X A t) (Icc 0 1) := by
    have := ((hA.histogram_integrable X).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)).continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have h3 : (fun x => ∫ t in (0:ℝ)..x, histogram X C t) =ᵐ[volume.restrict (Icc 0 1)]
      fun x => ∫ t in (0:ℝ)..x, histogram X B t := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [h2] with x hx
    rw [gapF, gapF] at hx; linarith
  intro x hx
  have := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h3 (hc hC) (hc hB.part) hx
  simp only at this
  rw [gapF, gapF, this]

/-- For large σ the minorant is a minimizer, and every other minimizer is the same histogram. -/
theorem steep_eventually (h : H1Density f) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hf : ∀ᵐ x ∂unitVol, 0 < deriv f x) {M : Set Bins} (hM : M.Finite)
    (hMp : ∀ C ∈ M, FreePartition C) (hB : IsMinorant X B) :
    ∀ᶠ σ : ℝ in atTop, ∀ C ∈ M,
      slopeCrit X (fun x => σ * deriv f x) B ≤ slopeCrit X (fun x => σ * deriv f x) C ∧
      (slopeCrit X (fun x => σ * deriv f x) C ≤ slopeCrit X (fun x => σ * deriv f x) B →
        ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) := by
  refine hM.eventually_all.mpr fun C hC => ?_
  obtain ⟨h1, h2⟩ := minorant_pairing h hX hf hB (hMp C hC)
  rcases h1.lt_or_eq with h3 | h3
  · set a := ∫ x in (0:ℝ)..1, gapF X C x * deriv f x
    set b := ∫ x in (0:ℝ)..1, gapF X B x * deriv f x
    filter_upwards [eventually_gt_atTop (1 + (slopeCrit X (deriv f) B -
      slopeCrit X (deriv f) C) / (2 * (b - a)))] with σ hσ
    have h4 : 0 < 2 * (b - a) := by linarith
    have h5 : (slopeCrit X (deriv f) B - slopeCrit X (deriv f) C) / (2 * (b - a)) < σ - 1 := by
      linarith
    rw [div_lt_iff₀ h4] at h5
    have h6 : slopeCrit X (fun x => σ * deriv f x) B < slopeCrit X (fun x => σ * deriv f x) C := by
      rw [slopeCrit_mul, slopeCrit_mul]; linarith
    exact ⟨h6.le, fun h7 => (h7.not_gt h6).elim⟩
  · have h4 := h2 h3
    have h5 : ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x := fun x hx =>
      hist_of_gap (hMp C hC) hB.part h4 hx
    refine Eventually.of_forall fun σ => ⟨?_, fun _ => h5⟩
    have h6 : ∫ x in (0:ℝ)..1, histogram X C x ^ 2 = ∫ x in (0:ℝ)..1, histogram X B x ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [h5 x hx]
    have h7 : slopeCrit X (deriv f) B = slopeCrit X (deriv f) C := by
      rw [slopeCrit, slopeCrit, h6, h3]
    rw [slopeCrit_mul, slopeCrit_mul, h7, h3]

/-- **A very steep slope gives the greatest convex minorant.** -/
theorem steep_minorant (h : H1Density f) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hf : ∀ᵐ x ∂unitVol, 0 < deriv f x) {M : Set Bins} (hM : M.Finite)
    (hMp : ∀ C ∈ M, FreePartition C) (hB : IsMinorant X B) (hBM : B ∈ M) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ C ∈ M, (∀ A ∈ M,
      slopeCrit X (fun x => σ * deriv f x) C ≤ slopeCrit X (fun x => σ * deriv f x) A) →
        ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x := by
  obtain ⟨σ₀, H⟩ := eventually_atTop.mp (steep_eventually h hX hf hM hMp hB)
  exact ⟨σ₀, fun σ hσ C hC hmin => (H σ hσ C hC).2 (hmin B hBM)⟩

/-- **The monotone estimate is the worst of the steep slopes.** -/
theorem le_minorant (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hf : ∀ᵐ x ∂unitVol, 0 < deriv f x) {M : Set Bins} (hM : M.Finite)
    (hMp : ∀ C ∈ M, FreePartition C) (hB : IsMinorant X B) (hBM : B ∈ M) {σ : ℝ} (hσ : 1 ≤ σ)
    (hC : C ∈ M) (hmin : ∀ A ∈ M,
      slopeCrit X (fun x => σ * deriv f x) C ≤ slopeCrit X (fun x => σ * deriv f x) A) :
    histLoss f X C ≤ histLoss f X B := by
  obtain ⟨ρ, h1, h2⟩ := ((steep_eventually h hX hf hM hMp hB).and (eventually_gt_atTop σ)).exists
  exact slope_steep h hn hX hMp hσ h2 hC hBM (hmin B hBM) (h1 C hC).1

/-! ### Existence -/

/-- Splitting a bin at x moves the path to the sample at x, and in proportion on the bin. -/
theorem split_gap (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (he : (l, r) ∈ B)
    (hlx : l < x) (hxr : x < r) (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ (y = x → θ = 1) ∧
      gapF X (splitBin B l x r) y = gapF X B y - θ * gapF X B x := by
  have hS : FreePartition (splitBin B l x r) := hB.split he hlx hxr trivial
  have hlr := hlx.trans hxr
  have m1 : (l, x) ∈ splitBin B l x r := Finset.mem_insert_self _ _
  have m2 : (x, r) ∈ splitBin B l x r := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have gx := gap_bin hX hB he ⟨hlx.le, hxr.le⟩
  have d1 : x - l ≠ 0 := (sub_pos.mpr hlx).ne'
  have d2 : r - x ≠ 0 := (sub_pos.mpr hxr).ne'
  have d3 : r - l ≠ 0 := (sub_pos.mpr hlr).ne'
  simp only at gx
  by_cases h1 : y ∈ Icc l r
  · have gy := gap_bin hX hB he h1
    simp only at gy
    rcases le_total y x with h2 | h2
    · refine ⟨(y-l)/(x-l), div_nonneg (by linarith [h1.1]) (by linarith), ?_, ?_⟩
      · rintro rfl; exact div_self d1
      · have := gap_bin hX hS m1 ⟨h1.1, h2⟩
        simp only at this
        rw [this, gy, gx, sampleHeight, sampleHeight]
        field_simp; ring
    · refine ⟨(r-y)/(r-x), div_nonneg (by linarith [h1.2]) (by linarith), ?_, ?_⟩
      · rintro rfl; exact div_self d2
      · have := gap_bin hX hS m2 ⟨h2, h1.2⟩
        simp only at this
        have s1 := sampleMass_split X hlx.le h2
        have s2 := sampleMass_split X hlx.le hxr.le
        rw [this, gy, gx, sampleHeight, sampleHeight, ← s1, ← s2]
        field_simp; ring
  · refine ⟨0, le_rfl, fun h => (h1 (h ▸ ⟨hlx.le, hxr.le⟩)).elim, ?_⟩
    rw [zero_mul, sub_zero]
    rcases hy.2.eq_or_lt with rfl | hy1
    · have hz {A : Bins} (hA : FreePartition A) : gapF X A 1 = leftCDF X 1 - leftCDF X 1 := by
        rw [gapF, histogram_int hA X zero_le_one, leftCDF_bins hX hA]
        congr 1
        refine Finset.sum_congr rfl fun g hg => ?_
        obtain ⟨-, g1, g2⟩ := hA.proper g hg
        rw [min_eq_right g2, min_eq_right (g1.le.trans g2), sampleHeight,
          div_mul_cancel₀ _ (sub_pos.mpr g1).ne']
      rw [hz hS, hz hB]
    · obtain ⟨g, hg, hyg⟩ := hB.covers y ⟨hy.1, hy1⟩
      have hne : g ≠ (l, r) := by rintro rfl; exact h1 (Ico_subset_Icc_self hyg)
      have hg' : g ∈ splitBin B l x r := by simp [splitBin, hne, hg]
      rw [gap_bin hX hS hg' (Ico_subset_Icc_self hyg), gap_bin hX hB hg (Ico_subset_Icc_self hyg)]

theorem split_merge (hB : FreePartition B) (h1 : (l, x) ∈ B) (h2 : (x, r) ∈ B) :
    splitBin (mergeBin B l x r) l x r = B := by
  have p1 : l < x := (hB.proper _ h1).2.1
  have p2 : x < r := (hB.proper _ h2).2.1
  have hn : (l, r) ∉ B := by
    intro hb
    rcases hB.sep _ hb _ h1 with h | h | h
    · simp only [Prod.mk.injEq, true_and] at h; linarith
    · simp only at h; linarith
    · simp only at h; linarith
  ext g
  simp only [splitBin, mergeBin, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | rfl | ⟨h3, h4 | h4⟩)
    · exact h1
    · exact h2
    · exact (h3 h4).elim
    · exact h4.2.2
  · intro hg
    by_cases h3 : g = (l, x)
    · exact .inl h3
    by_cases h4 : g = (x, r)
    · exact .inr (.inl h4)
    · exact .inr (.inr ⟨fun h => hn (h ▸ hg), .inr ⟨h4, h3, hg⟩⟩)

/-- Heights that increase from bin to bin increase over all bins. -/
theorem heights_mono (hB : FreePartition B) {v : ℝ × ℝ → ℝ}
    (h : ∀ e ∈ B, ∀ g ∈ B, e.2 = g.1 → v e ≤ v g) :
    ∀ e ∈ B, ∀ g ∈ B, e.2 ≤ g.1 → v e ≤ v g := by
  intro e he g hg heg
  induction hN : (B.filter fun a => e.2 ≤ a.1).card using Nat.strong_induction_on generalizing e with
  | _ N ih =>
  rcases heg.eq_or_lt with h1 | h1
  · exact h e he g hg h1
  have pe := hB.proper e he
  have pg := hB.proper g hg
  obtain ⟨a, ha, hea⟩ := hB.covers e.2 ⟨pe.1.trans pe.2.1.le, h1.trans (pg.2.1.trans_le pg.2.2)⟩
  have h2 : e.2 = a.1 := by
    rcases hB.sep e he a ha with rfl | h3 | h3
    · exact (lt_irrefl _ hea.2).elim
    · exact le_antisymm h3 hea.1
    · exact (h3.not_gt (pe.2.1.trans hea.2)).elim
  have h4 : a.2 ≤ g.1 := by
    rcases hB.sep a ha g hg with rfl | h3 | h3
    · linarith
    · exact h3
    · linarith [pg.2.1]
  refine (h e he a ha h2).trans (ih _ ?_ a ha h4 rfl)
  rw [← hN]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun hb => ?_⟩)
  · rw [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, by linarith [hb.2, (hB.proper a ha).2.1]⟩
  · have : a ∈ B.filter fun b => a.2 ≤ b.1 := by
      rw [hb]; exact Finset.mem_filter.mpr ⟨ha, h2.le⟩
    linarith [(Finset.mem_filter.mp this).2, (hB.proper a ha).2.1]

/-- **Every sample has a greatest convex minorant** of this form, with knots in any finite set that
contains 0, 1 and the sample. -/
theorem exists_minorant (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {V : Finset ℝ}
    (hV : ∀ v ∈ V, v ∈ Icc (0:ℝ) 1) (hV0 : 0 ∈ V) (hV1 : 1 ∈ V) (hVX : ∀ i, X i ∈ V) :
    ∃ B, IsMinorant X B ∧ ∀ e ∈ B, e.1 ∈ V ∧ e.2 ∈ V := by
  classical
  let Q : Finset Bins := (V ×ˢ V).powerset.filter fun B => FreePartition B
  have hQ {B : Bins} : B ∈ Q ↔ (∀ e ∈ B, e.1 ∈ V ∧ e.2 ∈ V) ∧ FreePartition B := by
    simp only [Q, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_product]
  have h0 : ({(0,1)} : Bins) ∈ Q := by
    refine hQ.mpr ⟨by simp [hV0, hV1], ⟨by simp, by simp, by simp, fun t ht => ⟨(0,1), by simp, ht⟩⟩⟩
  -- The partition with knots in V and the lowest path.
  obtain ⟨B, hB, hmax⟩ := Q.exists_max_image (fun B => ∑ v ∈ V, gapF X B v) ⟨_, h0⟩
  obtain ⟨hBV, hP⟩ := hQ.mp hB
  have hno {A : Bins} (hA : A ∈ Q) (h1 : ∀ v ∈ V, gapF X B v ≤ gapF X A v) {x : ℝ} (hx : x ∈ V)
      (h2 : gapF X B x < gapF X A x) : False :=
    (hmax A hA).not_gt (Finset.sum_lt_sum h1 ⟨x, hx, h2⟩)
  refine ⟨B, ⟨hP, fun x hx => ?_, heights_mono hP ?_⟩, hBV⟩
  · by_contra hneg
    rw [not_le] at hneg
    have hx1 : x < 1 := by
      refine lt_of_le_of_ne hx.2 ?_
      rintro rfl
      obtain ⟨g, hg, hg1⟩ : ∃ g ∈ B, g.2 = 1 := by
        by_contra hc
        push Not at hc
        have hne : B.Nonempty := by
          obtain ⟨g, hg, -⟩ := hP.covers 0 (by simp); exact ⟨g, hg⟩
        obtain ⟨g, hg, hgm⟩ := B.exists_max_image Prod.snd hne
        have pg := hP.proper g hg
        obtain ⟨a, ha, h3⟩ := hP.covers g.2 ⟨pg.1.trans pg.2.1.le, lt_of_le_of_ne pg.2.2 (hc g hg)⟩
        exact (hgm a ha).not_gt h3.2
      have := gap_right hX hP hg
      rw [hg1] at this; linarith
    obtain ⟨⟨l, r⟩, he, hxe⟩ := hP.covers x ⟨hx.1, hx1⟩
    obtain ⟨p0, p1, p2⟩ := hP.proper _ he
    have hrV := (hBV _ he).2
    simp only at hxe p0 p1 p2 hrV
    -- The first point of V from x on.
    obtain ⟨v, hv, hvm⟩ := (V.filter fun v => x ≤ v).exists_min_image id
      ⟨r, Finset.mem_filter.mpr ⟨hrV, hxe.2.le⟩⟩
    obtain ⟨hvV, hxv⟩ := Finset.mem_filter.mp hv
    have hvr : v ≤ r := hvm r (Finset.mem_filter.mpr ⟨hrV, hxe.2.le⟩)
    have hF : leftCDF X v = leftCDF X x := by
      unfold leftCDF
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : X i < v ↔ X i < x := by
        refine ⟨fun h => ?_, fun h => h.trans_le hxv⟩
        by_contra hc
        have := hvm (X i) (Finset.mem_filter.mpr ⟨hVX i, not_lt.mp hc⟩)
        exact this.not_gt h
      simp only [this]
    have hgv : gapF X B v < 0 := by
      refine lt_of_le_of_lt ?_ hneg
      rw [gapF, gapF, hF]
      linarith [path_mono hP X hx.1 hxv (hvr.trans p2)]
    have hv1 : v < r := lt_of_le_of_ne hvr fun h => by
      have := gap_right hX hP he
      simp only at this
      rw [h, this] at hgv; exact lt_irrefl _ hgv
    have hv0 : l < v := lt_of_le_of_ne (hxe.1.trans hxv) fun h => by
      have := gap_left hX hP he
      simp only at this
      rw [← h, this] at hgv; exact lt_irrefl _ hgv
    refine hno (A := splitBin B l v r) (hQ.mpr ⟨?_, hP.split he hv0 hv1 trivial⟩) (fun y hy => ?_)
      hvV ?_
    · intro g hg
      simp only [splitBin, Finset.mem_insert, Finset.mem_erase] at hg
      rcases hg with rfl | rfl | hg
      · exact ⟨(hBV _ he).1, hvV⟩
      · exact ⟨hvV, hrV⟩
      · exact hBV g hg.2
    · obtain ⟨θ, h1, -, h2⟩ := split_gap hX hP he hv0 hv1 (hV y hy)
      rw [h2]; nlinarith
    · obtain ⟨θ, -, h1, h2⟩ := split_gap hX hP he hv0 hv1 (hV v hvV)
      rw [h2, h1 rfl]; linarith
  · rintro ⟨l, x⟩ he ⟨x', r⟩ hg hxx
    simp only at hxx
    subst hxx
    by_contra hc
    simp only [not_le] at hc
    have p1 := hP.proper _ he
    have p2 := hP.proper _ hg
    simp only at p1 p2
    have hA : FreePartition (mergeBin B l x r) := hP.merge he hg
    have hm : (l, r) ∈ mergeBin B l x r := Finset.mem_insert_self _ _
    have hs := split_merge hP he hg
    have hpos : 0 < gapF X (mergeBin B l x r) x := by
      have k := gap_bin hX hA hm (x := x) ⟨p1.2.1.le, p2.2.1.le⟩
      simp only at k
      have d1 := sub_pos.mpr p1.2.1
      have d2 := sub_pos.mpr p2.2.1
      have d3 : 0 < r - l := by linarith
      have e1 : sampleMass X l x = sampleHeight X l x * (x - l) := by
        rw [sampleHeight, div_mul_cancel₀ _ d1.ne']
      have e2 : sampleMass X x r = sampleHeight X x r * (r - x) := by
        rw [sampleHeight, div_mul_cancel₀ _ d2.ne']
      have e3 : gapF X (mergeBin B l x r) x =
          (sampleHeight X l x - sampleHeight X x r) * ((x - l) * (r - x)) / (r - l) := by
        rw [k, sampleHeight, ← sampleMass_split X p1.2.1.le p2.2.1.le, e1, e2]
        field_simp; ring
      rw [e3]
      exact div_pos (mul_pos (sub_pos.mpr hc) (mul_pos d1 d2)) d3
    refine hno (A := mergeBin B l x r) (hQ.mpr ⟨?_, hA⟩) (fun y hy => ?_) (hBV _ he).2 ?_
    · intro g hg'
      simp only [mergeBin, Finset.mem_insert, Finset.mem_erase] at hg'
      rcases hg' with rfl | hg'
      · exact ⟨(hBV _ he).1, (hBV _ hg).2⟩
      · exact hBV g hg'.2.2
    · obtain ⟨θ, h1, -, h2⟩ := split_gap hX hA hm p1.2.1 p2.2.1 (hV y hy)
      rw [hs] at h2
      rw [h2]; nlinarith
    · obtain ⟨θ, -, h1, h2⟩ := split_gap hX hA hm p1.2.1 p2.2.1 (hV x (hBV _ he).2)
      rw [hs, h1 rfl] at h2
      rw [h2]; linarith

/-- **The limit σ → ∞**, over all histograms with knots in a finite set V that contains 0, 1 and the
sample. There is a greatest convex minorant with these knots, every minimizer is that histogram
once σ is large, and no minimizer with σ ≥ 1 has a larger loss. -/
theorem steep_limit (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hf : ∀ᵐ x ∂unitVol, 0 < deriv f x) {V : Finset ℝ} (hV : ∀ v ∈ V, v ∈ Icc (0:ℝ) 1)
    (hV0 : 0 ∈ V) (hV1 : 1 ∈ V) (hVX : ∀ i, X i ∈ V) :
    ∃ B, IsMinorant X B ∧ ∃ σ₀ : ℝ, ∀ σ C, PartitionOn (· ∈ V) C →
      (∀ A, PartitionOn (· ∈ V) A →
        slopeCrit X (fun x => σ * deriv f x) C ≤ slopeCrit X (fun x => σ * deriv f x) A) →
      (σ₀ ≤ σ → ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) ∧
      (1 ≤ σ → histLoss f X C ≤ histLoss f X B) := by
  obtain ⟨B, hB, hBV⟩ := exists_minorant hX hV hV0 hV1 hVX
  have hM : {C : Bins | PartitionOn (· ∈ V) C}.Finite := by
    refine ((V ×ˢ V).powerset.finite_toSet).subset fun C hC => ?_
    simp only [Finset.coe_powerset, mem_preimage, mem_powerset_iff, Finset.coe_subset]
    exact fun e he => Finset.mem_product.mpr (hC.knots e he)
  have hBM : PartitionOn (· ∈ V) B := ⟨hB.part.proper, hBV, hB.part.sep, hB.part.covers⟩
  have hp : ∀ C ∈ {C : Bins | PartitionOn (· ∈ V) C}, FreePartition C := fun C hC =>
    PartitionOn.free hC
  obtain ⟨σ₀, H⟩ := steep_minorant h hX hf hM hp hB hBM
  exact ⟨B, hB, σ₀, fun σ C hC hmin =>
    ⟨fun hσ => H σ hσ C hC hmin, fun hσ => le_minorant h hn hX hf hM hp hB hBM hσ hC hmin⟩⟩

end OracleCount.SlopeRule
