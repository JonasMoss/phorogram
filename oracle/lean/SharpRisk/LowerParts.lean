module

public import SharpRisk.Compare

/-! # Parts of the lower bound

Three facts for the lower bound: the energy in the end zones of the blocks is small, the block
comparison can be summed over the blocks, and the parameters can be chosen. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f g : ℝ → ℝ}

/-! ### End zones -/

/-- The energy on a small set is small. -/
theorem energy_small (hD : Dens f g) {ς : ℝ} (hς : 0 < ς) : ∃ δ : ℝ, 0 < δ ∧
    ∀ s ⊆ Ioc (0:ℝ) 1, volume s ≤ ENNReal.ofReal δ → ∫ x in s, g x ^ 2 ≤ ς := by
  have hi : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) := (hD.sq 0 1).1
  obtain ⟨δ, hδ, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (f := fun x => ENNReal.ofReal (g x ^ 2))
    (Integrable.lintegral_lt_top hi).ne (ENNReal.ofReal_pos.mpr hς).ne'
  obtain ⟨d, hd, hdδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hd0 : 0 < d := ENNReal.ofReal_pos.mp hdδ.1
  refine ⟨d, hd0, fun s hs hv => ?_⟩
  have h1 := h s ((Measure.restrict_apply_le _ _).trans_lt (hv.trans_lt hdδ.2))
  rw [Measure.restrict_restrict_of_subset hs] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (hi.mono_set hs).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hς.le h1.le

/-- The energy in N disjoint windows of small total length is small. -/
theorem windows_small (hD : Dens f g) {ς : ℝ} (hς : 0 < ς) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w → N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) →
      (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς := by
  obtain ⟨δ, hδ, h⟩ := energy_small hD hς
  refine ⟨δ, hδ, fun N a w hw hN ha hs => ?_⟩
  have hsub : ∀ J ∈ Finset.range N, Ioc (a J) (a J + w) ⊆ Ioc (0:ℝ) 1 := fun J hJ =>
    Ioc_subset_Ioc (ha J (Finset.mem_range.mp hJ)).1 (ha J (Finset.mem_range.mp hJ)).2
  have hdis : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) fun J => Ioc (a J) (a J + w) := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact hy.1.not_ge (hx.2.trans (hs i j h1 (by simpa using hj)))
    · exact hx.1.not_ge (hy.2.trans (hs j i h1 (by simpa using hi)))
  have hi : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) := (hD.sq 0 1).1
  have h1 := h (⋃ J ∈ Finset.range N, Ioc (a J) (a J + w)) (iUnion₂_subset hsub) (by
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp only [Real.volume_Ioc, add_sub_cancel_left, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hN)
  rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdis
    fun J hJ => hi.mono_set (hsub J hJ)] at h1
  refine le_of_eq_of_le (Finset.sum_congr rfl fun J _ => ?_) h1
  rw [intervalIntegral.integral_of_le (by linarith)]

/-! ### The sum over the blocks -/

theorem sum_blocks {N : ℕ} (hN : 0 < N) {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) :
    ∑ J ∈ Finset.range N, ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, u x = ∫ x in (0:ℝ)..1, u x := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := u)
    (a := fun J : ℕ => (J:ℝ)/N) (n := N) fun J hJ => hu.mono_set (by
      have h1 : ((J+1:ℕ):ℝ) ≤ N := by exact_mod_cast hJ
      have h2 : (J:ℝ)/N ≤ ((J+1:ℕ):ℝ)/N := by gcongr; simp
      rw [uIcc_of_le h2, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by positivity) ((div_le_one hN').mpr h1))
  simpa [div_self hN'.ne'] using h

/-- The block comparison summed over all blocks. The partition is arbitrary. -/
theorem compare_sum (hD : Dens f g) {ς δ : ℝ} (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {N T k : ℕ} (hN : 0 < N)
    (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hk : 0 < k) {ω R : ℕ → ℝ}
    (hb : ∀ J < N, BlockBounds f X N T k J (ω J) (R J)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) {B : Bins} (hB : FreePartition B) :
    ∑ J ∈ Finset.range N, blockOpt f X N (T*k) J ≤
      (1+3*ε) * (n * histLoss f X B) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h3 := Finset.sum_le_sum fun J (hJ : J ∈ Finset.range N) =>
    block_compare hD hn hX hB hT hk (Finset.mem_range.mp hJ) (hb J (Finset.mem_range.mp hJ))
      hε hε1 hη hkη
  have h4 := sum_blocks hN (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
  have h5 := sum_blocks hN (hD.sq 0 1)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5] at h3
  refine h3.trans ?_
  have h6 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6
  change _ ≤ (1+3*ε) * (n * ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) + _ + _ + _ + _
  linarith

/-! ### The choice of the parameters -/

theorem params {S γ M ε ς δ : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (hς : 0 < ς) (hδ : 0 < δ) :
    ∃ (T k : ℕ) (η : ℝ), 5 ≤ T ∧ 0 < k ∧ 0 < η ∧ η ≤ 1 ∧ 1 ≤ ε*η*k ∧ 3/T ≤ δ ∧
      8/(ε*η^2) * (√(M*T*k) * (S/k)) ≤ ς ∧ 16*√M*(3*S*√T)/T ≤ ς ∧ 2*η*γ*T ≤ ς := by
  have hinv : Tendsto (fun k : ℕ => (√k)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  obtain ⟨T, hT5, hT1, hT2⟩ : ∃ T : ℕ, 5 ≤ T ∧ 3/(T:ℝ) ≤ δ ∧ 16*√M*(3*S*√T)/T ≤ ς := by
    have h1 : Tendsto (fun T : ℕ => 3/(T:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := hinv.const_mul (16*√M*(3*S))
    rw [mul_zero] at h2
    obtain ⟨T, h3, h4, h5⟩ := ((h1.eventually_lt_const hδ).and
      ((h2.eventually_lt_const hς).and (eventually_ge_atTop 5))).exists
    refine ⟨T, h5, h3.le, le_of_eq_of_le ?_ h4.le⟩
    have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have := Real.sqrt_pos.mpr hT
    field_simp
    rw [Real.sq_sqrt hT.le]
  have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  let η := min 1 (ς/(2*γ*T+1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : 2*η*γ*T ≤ ς := by
    have h1 : η ≤ ς/(2*γ*T+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have h1 := hinv.const_mul (8/(ε*η^2) * (√(M*T) * S))
  rw [mul_zero] at h1
  have h2 : Tendsto (fun k : ℕ => ε*η*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨k, h3, h4, h5⟩ := ((h1.eventually_lt_const hς).and
    ((h2.eventually_ge_atTop 1).and (eventually_gt_atTop 0))).exists
  refine ⟨T, k, η, hT5, h5, hη, min_le_left _ _, h4, hT1, le_of_eq_of_le ?_ h3.le, hT2, hη1⟩
  have hk : (0:ℝ) < k := by exact_mod_cast h5
  have := Real.sqrt_pos.mpr hk
  rw [Real.sqrt_mul' _ hk.le]
  field_simp
  rw [Real.sq_sqrt hk.le]
  ring

end OracleCount.SharpRisk
