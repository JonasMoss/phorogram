module

public import SharpRisk.GridRisk
public import SharpRisk.Pilot
public import H1Counts.Final

/-! # Few bins are enough, and a rule that finds them

A grid with G cells allows at most G bins. So a grid with ω n^{1/3} cells, ω → ∞ slowly, gives the
sharp risk of the unrestricted oracle with at most ω n^{1/3} bins. When f is not uniform, the least
number of occupied bins in the limit of optimal fits, `loCount`, is at least c n^{2/3} with
probability tending to one. The best fit to an accurate pilot on the grid is an exact minimizer over
a finite set, so no tolerance is needed. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ}

/-- A partition with knots on a grid of G cells has at most G bins. -/
theorem grid_card {C : Bins} (h : PartitionOn (OnGrid G) C) : C.card ≤ G := by
  classical
  have hG (e) (he : e ∈ C) : (0:ℝ) < G := by
    rcases Nat.eq_zero_or_pos G with rfl | h0
    · obtain ⟨⟨i, -, h1⟩, j, -, h2⟩ := h.knots e he
      have := (h.proper e he).2.1
      simp [h1, h2] at this
    · exact_mod_cast h0
  have hk (e) (he : e ∈ C) : ∃ i < G, e.1 = (i:ℝ)/G := by
    obtain ⟨⟨i, -, h1⟩, j, hj, h2⟩ := h.knots e he
    have hlt := (h.proper e he).2.1
    rw [h1, h2, div_lt_div_iff_of_pos_right (hG e he)] at hlt
    exact ⟨i, (by exact_mod_cast hlt : i < j).trans_le hj, h1⟩
  choose! i hi he using hk
  refine (Finset.card_le_card_of_injOn (t := Finset.range G) i
    (fun e h' => Finset.mem_coe.mpr (Finset.mem_range.mpr (hi e h'))) ?_).trans_eq
    (Finset.card_range G)
  intro a ha b hb hab
  have h1 : a.1 = b.1 := by rw [he a ha, he b hb, hab]
  have h2 := (h.proper a ha).2.1
  have h3 := (h.proper b hb).2.1
  rcases h.sep a ha b hb with h | h | h
  · exact h
  · linarith
  · linarith

/-- B is a best fit to g among the histograms with knots on the grid. -/
def GridFit {n : ℕ} (g : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) (B : Bins) : Prop :=
  PartitionOn (OnGrid G) B ∧ ∀ C, PartitionOn (OnGrid G) C → histLoss g X B ≤ histLoss g X C

/-- A best fit to g is almost as close to f as the best histogram on the grid. -/
theorem GridFit.attain {g : ℝ → ℝ} {B : Bins} (h : GridFit g X G B) (hf : MemLp f 2 unitVol)
    (hg : MemLp g 2 unitVol) :
    √(histLoss f X B) ≤ √(gridLoss f X G) + 2 * √(sqDist g f) := by
  have hne : (gridPartitions G).Nonempty := ⟨B, mem_gridPartitions.mpr h.1⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image (gridPartitions G) (histLoss f X) hne
  have : Nonempty ↥(gridPartitions G) := ⟨⟨C, hC⟩⟩
  have h0 : histLoss f X C ≤ gridLoss f X G := le_ciInf fun D => hmin D.1 D.2
  have h1 := Real.sqrt_le_sqrt (h.2 C (mem_gridPartitions.mp hC))
  have h2 := sqrt_sqDist_tri (histogram_memLp X B) hg hf
  have h3 := sqrt_sqDist_tri (histogram_memLp X C) hf hg
  rw [sqDist_comm f g] at h3
  simp only [← histLoss_eq_sqDist] at h2 h3
  linarith [Real.sqrt_le_sqrt h0]

/-- **A measurable best fit on the grid.** -/
theorem exists_grid_rule {g : (Fin n → ℝ) → ℝ → ℝ} (hg : L2Pilot g) (hG : 0 < G) :
    ∃ B : (Fin n → ℝ) → Bins, (∀ X, GridFit (g X) X G (B X)) ∧ CountableRule B := by
  classical
  have : Nonempty ↥(gridPartitions G) := ⟨⟨_, mem_gridPartitions.mpr (unit_partition hG)⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat ↥(gridPartitions G)
  have hex (X : Fin n → ℝ) : ∃ k, ∀ C : ↥(gridPartitions G),
      histLoss (g X) X (u k).val ≤ histLoss (g X) X C.val := by
    obtain ⟨C, hC⟩ := Finite.exists_min fun C : ↥(gridPartitions G) => histLoss (g X) X C.val
    obtain ⟨k, rfl⟩ := hu C
    exact ⟨k, hC⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k => by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun C =>
      measurableSet_le (measurable_histLoss hg.meas _) (measurable_histLoss hg.meas _)
  refine ⟨fun X => (u (Nat.find (hex X))).val, fun X =>
    ⟨mem_gridPartitions.mp (u _).2, fun C hC =>
      Nat.find_spec (hex X) ⟨C, mem_gridPartitions.mpr hC⟩⟩, ?_, fun b => ?_⟩
  · refine (countable_range fun k => (u k).val).mono ?_
    rintro _ ⟨X, rfl⟩; exact ⟨_, rfl⟩
  · exact hN (MeasurableSet.of_discrete (s := {k | (u k).val = b}))

/-- **The best fit to an accurate pilot on a fine grid has the sharp risk.** -/
theorem grid_pilot_sharp (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hg : PilotRisk f g) {G : ℕ → ℕ} (hG0 : ∀ n, 0 < G n)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hB : ∀ n X, GridFit (g n X) X (G n) (B n X))
    (hm : ∀ n, Measurable fun X => histLoss f X (B n X)) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  set ℓ := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  have hR := grid_sharp_risk h hG
  have hgap (η : ℝ) (hη : 0 < η) (n : ℕ) (X : Fin n → ℝ) : histLoss f X (B n X) ≤
      (1 + 2*η) * gridLoss f X (G n) + (2/η+4) * sqDist (g n X) f := by
    have := gap_le (histLoss_nonneg _ _ _) (gridLoss_nonneg f X (G n)) (sqDist_nonneg _ _) hη
      ((hB n X).attain (h1_memLp h) ((hg.l2 n).memLp X))
    linarith
  have hint : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) := by
    filter_upwards [hg.int, eventually_gt_atTop 0] with n h1 hn
    refine (((h1_integrable_gridLoss h hn (hG0 n)).const_mul (1+2*1)).add
      (h1.const_mul (2/1+4))).mono' (hm n).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
    exact hgap 1 one_pos n X
  refine ⟨hint, tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · filter_upwards [hR.eventually_const_lt ha, hint, eventually_gt_atTop 0] with n h1 h2 hn
    exact h1.trans_le (mul_le_mul_of_nonneg_left (integral_mono
      (h1_integrable_gridLoss h hn (hG0 n)) h2 fun X => gridLoss_le f X (hB n X).1) (by positivity))
  · have hc : Tendsto (fun η : ℝ => (1+2*η)*ℓ) (𝓝[>] 0) (𝓝 ℓ) := by
      have : Tendsto (fun η : ℝ => (1+2*η)*ℓ) (𝓝 0) (𝓝 ((1+2*0)*ℓ)) :=
        Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨η, he, hη⟩ := ((hc.eventually_lt_const ha).and self_mem_nhdsWithin).exists
    have hη0 : 0 < η := hη
    have hlim := (hR.const_mul (1+2*η)).add (hg.lim.const_mul (2/η+4))
    rw [mul_zero, add_zero] at hlim
    filter_upwards [hlim.eventually_lt_const he, hint, hg.int, eventually_gt_atTop 0]
      with n h1 h2 h3 hn
    have h4 := h1_integrable_gridLoss h hn (hG0 n)
    have h5 : ∫ X, histLoss f X (B n X) ∂sampleLaw f n ≤
        (1+2*η) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n +
          (2/η+4) * ∫ X, sqDist (g n X) f ∂sampleLaw f n := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (h4.const_mul _) (h3.const_mul _)]
      exact integral_mono h2 ((h4.const_mul _).add (h3.const_mul _)) (hgap η hη0 n)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
    refine lt_of_le_of_lt (h6.trans_eq ?_) h1
    ring

/-- **One rule for every density, with ω n^{1/3} bins.** For every ω → ∞, however slowly, a rule
computed from the sample alone has at most ω n^{1/3} bins and the sharp risk of the unrestricted
oracle, for every density in H¹[0,1]. The rule fits a cross-validated linear spline by the best
histogram on a grid that depends only on n and ω. -/
theorem few_bins_sharp {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    ∃ (G : ℕ → ℕ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n X, PartitionOn (OnGrid (G n)) (B n X)) ∧ (∀ n, CountableRule (B n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ X, ((B n X).card : ℝ) ≤ ω n * (n:ℝ)^(1/3:ℝ)) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
        (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
          (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  let G (n : ℕ) : ℕ := max 1 ⌊ω n * (n:ℝ)^(1/3:ℝ)⌋₊
  have hG0 (n) : 0 < G n := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hGr : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) hω)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ht : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    rw [le_div_iff₀ (by linarith)]
    have h1 := (Nat.lt_floor_add_one (ω n * (n:ℝ)^(1/3:ℝ))).le
    have h2 : (⌊ω n * (n:ℝ)^(1/3:ℝ)⌋₊:ℝ) ≤ G n := by exact_mod_cast le_max_right _ _
    linarith
  obtain ⟨s, -, hs, -, -, hmin, -, -⟩ := data_driven_histogram
  have hl2 (n) : L2Pilot (cvSpline n (s n)) := l2Pilot_hatSum fun _ => cvSpline_coef (hs n) _
  choose B hB hR using fun n => exists_grid_rule (hl2 n) (hG0 n)
  refine ⟨G, B, fun n X => (hB n X).1, hR, ?_, fun f h => ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hω.eventually_ge_atTop 1] with n hn hw X
    have ht : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have h1 : 1 ≤ ω n * (n:ℝ)^(1/3:ℝ) := by nlinarith
    have h2 : (G n:ℝ) ≤ ω n * (n:ℝ)^(1/3:ℝ) := by
      simp only [G, Nat.cast_max, Nat.cast_one]
      exact max_le h1 (Nat.floor_le (by linarith))
    exact le_trans (by exact_mod_cast grid_card (hB n X).1) h2
  · have hc : ContinuousOn f (Icc 0 1) := by
      have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
    have hm (n) : Measurable fun X => histLoss f X (B n X) :=
      (hR n).measurable_comp (measurable_histLoss_fixed hc)
    exact ⟨hm, grid_pilot_sharp h (cvSpline_risk h hs hmin) hG0 hGr hB hm⟩

/-! ### The number of bins that are needed for a given tolerance -/

/-- The smallest number of bins of a histogram within τ of the smallest loss at this sample. -/
def binsNeeded {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) : ℕ :=
  sInf {k | ∃ C, FreePartition C ∧ C.card = k ∧ histLoss f X C ≤ oracleLoss f X + τ}

/-- **Few bins are enough at any fixed relative tolerance.** The oracle loss has order n^{-2/3}.
With probability tending to one, at most ω n^{1/3} bins come within δ n^{-2/3} of it. -/
theorem binsNeeded_small (h : H1Density f) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | (binsNeeded f X (δ * (n:ℝ)^(-(2/3):ℝ)) : ℝ) ≤ ω n * (n:ℝ)^(1/3:ℝ)}) atTop (𝓝 1) := by
  have hp := sampleLaw_prob h
  obtain ⟨G, B, hP, -, hcard, H⟩ := few_bins_sharp hω
  obtain ⟨hm, hi, hl⟩ := H f h
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have h0 := (hl.sub (oracle_tendsto h)).div_const δ
  rw [sub_self, zero_div] at h0
  have h1 := h0.const_sub 1
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun n => measureReal_le_one)
  filter_upwards [hi, hcard, eventually_gt_atTop 0] with n h2 h3 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ho := (hC n hn).1
  set v := δ * (n:ℝ)^(-(2/3):ℝ) with hv
  have hv0 : 0 < v := by positivity
  let e (X : Fin n → ℝ) : ℝ := histLoss f X (B n X) - oracleLoss f X
  have he (X) : 0 ≤ e X := sub_nonneg.mpr (oracleLoss_le f X (hP n X).free)
  have hem : Measurable e := (hm n).sub (measurable_oracleLoss h n)
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall he) (h2.sub ho) v
  have hE : MeasurableSet {X | v ≤ e X} := measurableSet_le measurable_const hem
  have hsub : {X | v ≤ e X}ᶜ ⊆
      {X | (binsNeeded f X v : ℝ) ≤ ω n * (n:ℝ)^(1/3:ℝ)} := fun X hX => by
    have hX' : e X < v := not_le.mp hX
    refine le_trans ?_ (h3 X)
    have : histLoss f X (B n X) ≤ oracleLoss f X + v := by
      have : histLoss f X (B n X) - oracleLoss f X < v := hX'
      linarith
    have hk : binsNeeded f X v ≤ (B n X).card := Nat.sInf_le ⟨B n X, (hP n X).free, rfl, this⟩
    exact_mod_cast hk
  refine le_trans ?_ (measureReal_mono hsub)
  rw [probReal_compl_eq_one_sub hE]
  have h4 : (sampleLaw f n).real {X | v ≤ e X} ≤ (∫ X, e X ∂sampleLaw f n) / v := by
    rw [le_div_iff₀ hv0, mul_comm]; exact hM
  have h5 : (∫ X, e X ∂sampleLaw f n) / v =
      ((n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n -
        (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) / δ := by
    have : ∫ X, e X ∂sampleLaw f n = ∫ X, histLoss f X (B n X) ∂sampleLaw f n -
      ∫ X, oracleLoss f X ∂sampleLaw f n := integral_sub h2 ho
    rw [this, hv, Real.rpow_neg hn'.le]
    field_simp
  linarith

/-- **Optimal and sufficient counts differ.** For a nonuniform density the least number of occupied
bins in the limit of optimal fits, `loCount`, is at least c n^{2/3}, while at most ω n^{1/3} bins,
for any ω → ∞, come within δ n^{-2/3} of the smallest loss. Both hold with probability tending to
one. -/
theorem optimal_and_sufficient (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    (∃ c > 0, Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | c * (n:ℝ)^(2/3:ℝ) ≤ loCount f X}) atTop (𝓝 1)) ∧
    ∀ ω : ℕ → ℝ, Tendsto ω atTop atTop → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ => (sampleLaw f n).real
        {X | (binsNeeded f X (δ * (n:ℝ)^(-(2/3):ℝ)) : ℝ) ≤ ω n * (n:ℝ)^(1/3:ℝ)}) atTop (𝓝 1) :=
  ⟨h1_lower_probability h hne, fun _ hω _ hδ => binsNeeded_small h hω hδ⟩

end OracleCount.SharpRisk
