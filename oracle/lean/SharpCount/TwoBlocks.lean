module

public import SharpCount.TwoBlocksMean
public import SharpCount.PerturbedSum
public import SharpCount.PerturbedExt

/-! # The sum of the gains of the blocks

Lemma 17 of the note. The sum of the gains over the blocks inside a fixed set, divided by n^{1/3},
converges in L² to the integral of the model gain per unit of length. First and second moments are
integrals of step functions, and they converge by dominated convergence. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {n N m T k J : ℕ} {f g : ℝ → ℝ} {a η : ℝ}

/-- Limit of the gain per unit of length at slope a₁ and density b. -/
def gainRate (a η : ℝ) (T k : ℕ) (a₁ b : ℝ) : ℝ := gainRisk a |a₁| b (1/k) η (T*k) / T

/-- The blocks in 𝒥 are asymptotically those in Γ. -/
def Fills (T : ℕ) (Γ : Set ℝ) (𝒥 : ℕ → Finset ℕ) : Prop :=
  (∀ n, 𝒥 n ⊆ Finset.range (blocks T n)) ∧
    ∀ᵐ x ∂unitVol, ∀ᶠ n in atTop, (⌊(blocks T n:ℝ)*x⌋₊ ∈ 𝒥 n ↔ x ∈ Γ)

/-- Double averages of a function on pairs of blocks. -/
theorem double_step (G : ℕ → ℕ → ℝ) (hN : 0 < N) :
    ∫ x, ∫ y, G ⌊(N:ℝ)*x⌋₊ ⌊(N:ℝ)*y⌋₊ ∂unitVol ∂unitVol =
      (∑ J ∈ Finset.range N, ∑ K ∈ Finset.range N, G J K) / N / N := by
  simp only [fun x : ℝ => step_integral (G ⌊(N:ℝ)*x⌋₊) hN]
  rw [step_integral (fun J => (∑ K ∈ Finset.range N, G J K) / N) hN, ← Finset.sum_div]

theorem dens_tilt_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (ha : 0 < a) (hη : η ≠ 0)
    {Γ : Set ℝ} (hΓ : MeasurableSet Γ) {𝒥 : ℕ → Finset ℕ} (h𝒥 : Fills T Γ 𝒥) :
    Tendsto (fun n : ℕ => ∫ X, ((∑ J ∈ 𝒥 n, (tiltOpt a η f X (blocks T n) (T*k) J -
      blockOpt f X (blocks T n) (T*k) J) / η) / (n:ℝ)^(1/3:ℝ) -
        ∫ x in Γ, gainRate a η T k (g x) (f x) ∂unitVol)^2 ∂iidLaw (densLaw f) n)
      atTop (𝓝 0) := by
  classical
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  let P (n : ℕ) := iidLaw (densLaw f) n
  let S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  set C := ((steps (T*k)).card : ℝ) * ((T*k:ℕ) * (S*T*(1/a)))
  let A (n J : ℕ) (X : Fin n → ℝ) : ℝ :=
    if J ∈ 𝒥 n then blockGain a η f X (blocks T n) (T*k) J else 0
  let d (x : ℝ) : ℝ := gainRisk a |g x| (f x) (1/k) η (T*k)
  let D := ∫ x in Γ, d x ∂unitVol
  have hS0 : 0 ≤ S := (hD.nonneg 0).trans (dens_sup hD ⟨le_rfl, zero_le_one⟩)
  have hC : 0 ≤ C := by positivity
  have hA (n J : ℕ) (X) : |A n J X| ≤ C := by
    simp only [A]
    split_ifs with h
    · exact blockGain_bound hD (fun x hx => dens_sup hD hx) hT hm
        (Finset.mem_range.mp (h𝒥.1 n h)) ha hη X
    · rwa [abs_zero]
  have hAm (n J : ℕ) : Measurable (A n J) := by
    simp only [A]
    split_ifs with h
    · exact blockGain_measurable hD.cont a η n
        ((Nat.zero_le J).trans_lt (Finset.mem_range.mp (h𝒥.1 n h))) hm J
    · exact measurable_const
  have hA2 (n J : ℕ) : MemLp (A n J) 2 (P n) :=
    MemLp.of_bound (hAm n J).aestronglyMeasurable C (ae_of_all _ (hA n J))
  have hAi (n J : ℕ) : Integrable (A n J) (P n) := (hA2 n J).integrable one_le_two
  have hAA (n J K : ℕ) : Integrable (fun X => A n J X * A n K X) (P n) :=
    (hA2 n J).integrable_mul (hA2 n K)
  have hpt : ∀ᵐ x ∂unitVol, (x ∈ Ico (0:ℝ) 1 ∧ HasDerivAt f (g x) x) ∧
      ∀ᶠ n in atTop, (⌊(blocks T n:ℝ)*x⌋₊ ∈ 𝒥 n ↔ x ∈ Γ) := by
    filter_upwards [ae_hasDeriv hD, h𝒥.2] with x hx h using ⟨⟨hx.1, hx.2.1⟩, h⟩
  have hbd {n : ℕ} {F : (Fin n → ℝ) → ℝ} {c : ℝ} (h : ∀ X, |F X| ≤ c) : ‖∫ X, F X ∂P n‖ ≤ c :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans_eq (by simp)
  have : IsProbabilityMeasure unitVol := ⟨by unfold unitVol; simp⟩
  have hbd' {F : ℝ → ℝ} {c : ℝ} (h : ∀ x, ‖F x‖ ≤ c) : ‖∫ x, F x ∂unitVol‖ ≤ c :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans_eq (by simp)
  -- first moments
  have m1 : Tendsto (fun n : ℕ => ∫ x, ∫ X, A n ⌊(blocks T n:ℝ)*x⌋₊ X ∂P n ∂unitVol) atTop
      (𝓝 D) := by
    have e : D = ∫ x, Γ.indicator d x ∂unitVol := (integral_indicator hΓ).symm
    rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (step_measurable (fun J => ∫ X, A n J X ∂P n) _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => hbd (hA n _)) ?_
    filter_upwards [hpt] with x hx
    by_cases h : x ∈ Γ
    · rw [indicator_of_mem h]
      refine (gain_limit hD hT hk ha hη hx.1.1 hx.1.2).congr' ?_
      filter_upwards [hx.2] with n hn
      simp only [A, ite_eq_left (hn.mpr h)]; rfl
    · rw [indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx.2] with n hn
      simp only [A, ite_eq_right (fun h' => h (hn.mp h')), integral_zero]
  -- second moments
  have m2 : Tendsto (fun n : ℕ => ∫ x, ∫ y, ∫ X, A n ⌊(blocks T n:ℝ)*x⌋₊ X *
      A n ⌊(blocks T n:ℝ)*y⌋₊ X ∂P n ∂unitVol ∂unitVol) atTop (𝓝 (D*D)) := by
    have hCC (n J K : ℕ) (X) : |A n J X * A n K X| ≤ C*C := by
      rw [abs_mul]; exact mul_le_mul (hA n J X) (hA n K X) (abs_nonneg _) hC
    have e : D * D = ∫ x, Γ.indicator d x * D ∂unitVol := by
      rw [integral_mul_const, integral_indicator hΓ]
    rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => C*C)
      (fun n => (step_measurable (fun J => ∫ y, ∫ X, A n J X * A n ⌊(blocks T n:ℝ)*y⌋₊ X ∂P n
        ∂unitVol) _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x =>
        hbd' fun y => hbd (hCC n _ _)) ?_
    filter_upwards [hpt] with x hx
    have e : Γ.indicator d x * D = ∫ y, Γ.indicator d x * Γ.indicator d y ∂unitVol := by
      rw [integral_const_mul, integral_indicator hΓ]
    rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => C*C)
      (fun n => (step_measurable (fun K => ∫ X, A n ⌊(blocks T n:ℝ)*x⌋₊ X * A n K X ∂P n)
        _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun y => hbd (hCC n _ _)) ?_
    filter_upwards [hpt, ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
    by_cases h : x ∈ Γ ∧ y ∈ Γ
    · rw [indicator_of_mem h.1, indicator_of_mem h.2]
      refine (pair_limit hD hT hk ha hη hx.1.1 hy.1.1 hne.symm hx.1.2 hy.1.2).congr' ?_
      filter_upwards [hx.2, hy.2] with n hn hn'
      simp only [A, ite_eq_left (hn.mpr h.1), ite_eq_left (hn'.mpr h.2)]; rfl
    · have h0 : Γ.indicator d x * Γ.indicator d y = 0 := by
        rcases not_and_or.mp h with h | h <;> simp [indicator_of_notMem h]
      rw [h0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx.2, hy.2] with n hn hn'
      rcases not_and_or.mp h with h | h
      · simp only [A, ite_eq_right (fun h' => h (hn.mp h')), zero_mul, integral_zero]
      · simp only [A, ite_eq_right (fun h' => h (hn'.mp h')), mul_zero, integral_zero]
  -- the square
  let r (n : ℕ) : ℝ := (blocks T n:ℝ) / (n:ℝ)^(1/3:ℝ)
  have hr : Tendsto r atTop (𝓝 (1/T)) := blocks_ratio T
  have hE : ∫ x in Γ, gainRate a η T k (g x) (f x) ∂unitVol = D/T := integral_div _ _
  rw [hE]
  have hlim := (((hr.pow 2).mul m2).sub (((hr.mul m1).mul_const (D/T)).const_mul 2)).add_const
    ((D/T)^2)
  have e0 : (1/(T:ℝ))^2 * (D*D) - 2*(1/T*D*(D/T)) + (D/T)^2 = 0 := by ring
  rw [e0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  let Ψ (X : Fin n → ℝ) : ℝ := ∑ J ∈ Finset.range (blocks T n), A n J X
  have hΨ (X : Fin n → ℝ) : ∑ J ∈ 𝒥 n, (tiltOpt a η f X (blocks T n) (T*k) J -
      blockOpt f X (blocks T n) (T*k) J) / η = Ψ X := by
    simp only [Ψ, A]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (h𝒥.1 n)]; rfl
  have hΨi : Integrable Ψ (P n) := integrable_finsetSum _ fun J _ => hAi n J
  have hΨ2 (X) : Ψ X ^ 2 = ∑ J ∈ Finset.range (blocks T n), ∑ K ∈ Finset.range (blocks T n),
      A n J X * A n K X := by simp only [Ψ, pow_two, Finset.sum_mul_sum]
  have hΨ2i : Integrable (fun X => Ψ X ^ 2) (P n) := by
    simp only [hΨ2]
    exact integrable_finsetSum _ fun J _ => integrable_finsetSum _ fun K _ => hAA n J K
  have q1 : ∫ x, ∫ X, A n ⌊(blocks T n:ℝ)*x⌋₊ X ∂P n ∂unitVol =
      (∫ X, Ψ X ∂P n) / blocks T n := by
    rw [step_integral (fun J => ∫ X, A n J X ∂P n) hN]
    simp only [Ψ]
    rw [integral_finsetSum _ fun J _ => hAi n J]
  have q2 : ∫ x, ∫ y, ∫ X, A n ⌊(blocks T n:ℝ)*x⌋₊ X * A n ⌊(blocks T n:ℝ)*y⌋₊ X ∂P n
      ∂unitVol ∂unitVol = (∫ X, Ψ X ^ 2 ∂P n) / blocks T n / blocks T n := by
    rw [double_step (fun J K => ∫ X, A n J X * A n K X ∂P n) hN]
    simp only [hΨ2]
    rw [integral_finsetSum _ fun J _ => integrable_finsetSum _ fun K _ => hAA n J K]
    simp only [fun J => integral_finsetSum (Finset.range (blocks T n)) fun K _ => hAA n J K]
  rw [q1, q2]
  simp only [hΨ]
  have e1 (X) : (Ψ X / (n:ℝ)^(1/3:ℝ) - D/T)^2 = (1/((n:ℝ)^(1/3:ℝ))^2 * Ψ X ^ 2 -
      2/(n:ℝ)^(1/3:ℝ)*(D/T) * Ψ X) + (D/T)^2 := by field_simp; ring
  simp only [e1]
  have i1 := hΨ2i.const_mul (1/((n:ℝ)^(1/3:ℝ))^2)
  have i2 := hΨi.const_mul (2/(n:ℝ)^(1/3:ℝ)*(D/T))
  have i3 : Integrable (fun X => 1/((n:ℝ)^(1/3:ℝ))^2 * Ψ X ^ 2 -
      2/(n:ℝ)^(1/3:ℝ)*(D/T) * Ψ X) (P n) := i1.sub i2
  change _ = ∫ X, _ ∂P n
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  simp only [r]
  field_simp

/-! ### Blocks inside an atlas -/

/-- The union of the intervals of an atlas. -/
def region (I : Finset (ℝ × ℝ × ℝ)) : Set ℝ := ⋃ e ∈ I, Icc e.1 e.2.1

theorem region_measurable (I : Finset (ℝ × ℝ × ℝ)) : MeasurableSet (region I) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

open Classical in
/-- The blocks that lie in one interval of I. -/
def insideBlocks (I : Finset (ℝ × ℝ × ℝ)) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (Inside I N)

theorem mem_insideBlocks {I : Finset (ℝ × ℝ × ℝ)} :
    J ∈ insideBlocks I N ↔ J < N ∧ Inside I N J := by
  classical
  rw [insideBlocks, Finset.mem_filter, Finset.mem_range]

theorem fills_inside (hT : 0 < T) (I : Finset (ℝ × ℝ × ℝ)) :
    Fills T (region I) fun n => insideBlocks I (blocks T n) := by
  refine ⟨fun n J hJ => Finset.mem_range.mpr (mem_insideBlocks.mp hJ).1, ?_⟩
  have h0 : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 := by
    unfold unitVol
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume 1)] with x hx hne
    exact ⟨hx.1.le, hx.2.lt_of_ne hne⟩
  have h1 : ∀ᵐ x ∂unitVol, ∀ e ∈ I, x ≠ e.1 ∧ x ≠ e.2.1 := by
    unfold unitVol
    exact ae_restrict_of_ae ((Finset.eventually_all I).mpr fun e _ =>
      (Measure.ae_ne volume e.1).and (Measure.ae_ne volume e.2.1))
  filter_upwards [h0, h1] with x hx hne
  by_cases h : x ∈ region I
  · simp only [region, mem_iUnion, exists_prop] at h
    obtain ⟨e, he, h2, h3⟩ := h
    have h2' := sub_pos.mpr (h2.lt_of_ne (hne e he).1.symm)
    have h3' := sub_pos.mpr (h3.lt_of_ne (hne e he).2)
    filter_upwards [(inv_blocks_tendsto hT).eventually_lt_const h2',
      (inv_blocks_tendsto hT).eventually_lt_const h3', eventually_gt_atTop 0] with n h4 h5 hn
    have hN := blocks_pos hT hn
    refine iff_of_true (mem_insideBlocks.mpr ⟨floor_lt hx hN, e, he, ?_, ?_⟩) ?_
    · have h6 := (abs_le.mp (block_dist hx.1 hN (y := (⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n)
        ⟨le_rfl, by gcongr; linarith⟩)).1
      linarith
    · have h6 := (abs_le.mp (block_dist hx.1 hN (y := ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n)
        ⟨by gcongr; linarith, le_rfl⟩)).2
      linarith
    · simp only [region, mem_iUnion, exists_prop]
      exact ⟨e, he, h2, h3⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hN := blocks_pos hT hn
    refine iff_of_false (fun h' => h ?_) h
    obtain ⟨-, e, he, h2, h3⟩ := mem_insideBlocks.mp h'
    simp only [region, mem_iUnion, exists_prop]
    exact ⟨e, he, h2.trans (floor_left hx.1 hN), (floor_right x hN).le.trans h3⟩

/-- **Lemma 17.** For fixed block length T, mesh 1/k, tube width a and penalty η ≠ 0. The limit is
expressed with `tiltRisk` and `modelRisk` through `gainRate`. -/
theorem tilt_limit {f : ℝ → ℝ} (h : H1Density f) (hT : 0 < T) (hk : 0 < k) (ha : 0 < a)
    (hη : η ≠ 0) (I : Finset (ℝ × ℝ × ℝ)) (h01 : ∀ e ∈ I, 0 ≤ e.1 ∧ e.2.1 ≤ 1) :
    Tendsto (fun n : ℕ => ∫ X, ((∑ J ∈ insideBlocks I (blocks T n),
      (tiltOpt a η f X (blocks T n) (T*k) J - blockOpt f X (blocks T n) (T*k) J) / η) /
        (n:ℝ)^(1/3:ℝ) - ∫ x in region I, gainRate a η T k (deriv f x) (f x))^2 ∂sampleLaw f n)
      atTop (𝓝 0) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have key := dens_tilt_limit h.dens hT hk ha hη (region_measurable I) (fills_inside hT I)
  rw [h.law_ext] at key
  have hsub : region I ⊆ Icc 0 1 := iUnion₂_subset fun e he =>
    Icc_subset_Icc (h01 e he).1 (h01 e he).2
  have e : ∫ x in region I, gainRate a η T k ((Ioc (0:ℝ) 1).indicator (deriv f) x) (ext f x)
      ∂unitVol = ∫ x in region I, gainRate a η T k (deriv f x) (f x) := by
    unfold unitVol
    rw [Measure.restrict_restrict (region_measurable I)]
    have h1 : (region I ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] region I := by
      filter_upwards [Measure.ae_ne volume 0] with x hx
      exact ⟨fun h => h.1, fun h => ⟨h, (hsub h).1.lt_of_ne hx.symm, (hsub h).2⟩⟩
    refine (setIntegral_congr_fun ((region_measurable I).inter measurableSet_Ioc)
      fun x hx => ?_).trans (setIntegral_congr_set h1)
    simp only [indicator_of_mem hx.2, ext_eq (Ioc_subset_Icc_self hx.2)]
  rw [e] at key
  refine key.congr fun n => integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only
  rw [Finset.sum_congr rfl fun J hJ => by
    rw [Ext.tiltOpt_ext a η X (mem_insideBlocks.mp hJ).1 hm,
      Ext.blockOpt_ext X (mem_insideBlocks.mp hJ).1 hm]]

end OracleCount.SharpCount
