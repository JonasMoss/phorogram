module

public import SharpRisk.Main
public import SharpCount.Basic

/-! # Blocks outside a closed set

The average of the block risks and the block comparison of `SharpRisk`, for the blocks that do not
meet a fixed closed set Z. They give the part of the oracle risk outside Z. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {Z : Set ℝ}

/-- The blocks that do not meet Z, when [0,1] has N blocks. -/
def outside (Z : Set ℝ) (N : ℕ) : Finset ℕ :=
  open Classical in (Finset.range N).filter fun J => Disjoint (Icc ((J:ℝ)/N) (((J:ℝ)+1)/N)) Z

theorem mem_outside {N J : ℕ} :
    J ∈ outside Z N ↔ J < N ∧ Disjoint (Icc ((J:ℝ)/N) (((J:ℝ)+1)/N)) Z := by
  classical
  simp only [outside, Finset.mem_filter, Finset.mem_range]

theorem outside_sub (Z : Set ℝ) (N : ℕ) : outside Z N ⊆ Finset.range N := fun _ h =>
  Finset.mem_range.mpr (mem_outside.mp h).1

/-- The block of a point is eventually outside Z if and only if the point is. -/
theorem eventually_outside (hZ : IsClosed Z) {T : ℕ} (hT : 0 < T) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (hxZ : x ∉ Z) : ∀ᶠ n : ℕ in atTop, ⌊(blocks T n:ℝ) * x⌋₊ ∈ outside Z (blocks T n) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hZ.isOpen_compl x hxZ
  filter_upwards [(inv_blocks_tendsto hT).eventually_lt_const hε, eventually_gt_atTop 0]
    with n h1 hn
  have hN := blocks_pos hT hn
  refine mem_outside.mpr ⟨floor_lt hx hN, Set.disjoint_left.mpr fun y hy => hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact (block_dist hx.1 hN hy).trans_lt h1

theorem not_outside {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) (hxZ : x ∈ Z) :
    ⌊(N:ℝ) * x⌋₊ ∉ outside Z N := fun h =>
  Set.disjoint_left.mp (mem_outside.mp h).2 ⟨floor_left hx hN, (floor_right x hN).le⟩ hxZ

/-- `average_limit` for the blocks outside Z. -/
theorem average_outside (hD : Dens f g) (hZ : IsClosed Z) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ outside Z (blocks T n), ∫ X, blockOpt f X (blocks T n) (T*k) J
      ∂iidLaw (densLaw f) n) / blocks T n) atTop
        (𝓝 (∫ x, Zᶜ.indicator (fun x => modelRisk |g x| (f x) (1/k) (T*k)) x ∂unitVol)) := by
  classical
  have hm : 0 < T*k := Nat.mul_pos hT hk
  let V (n J : ℕ) : ℝ := if J ∈ outside Z (blocks T n) then
    ∫ X, blockOpt f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n else 0
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have h0 (n J : ℕ) : 0 ≤ ∫ X, blockOpt f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n :=
    integral_nonneg fun X => blockOpt_nonneg _ _ _ _ _
  have hf : Integrable f unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((T:ℝ)^3 * g x ^ 2 + f x) ∂unitVol =
      (T:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg _ h1
  have h := pratt (μ := unitVol) (φ := fun n x => V (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (φ' := Zᶜ.indicator fun x => modelRisk |g x| (f x) (1/k) (T*k))
    (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x)
    (fun n => (step_measurable _ _).aestronglyMeasurable) (fun n => step_integrable _ _)
    ((hg.const_mul _).add hf)
    (fun n => ae_of_all _ fun x => by dsimp only [V]; split_ifs; exacts [h0 _ _, le_rfl])
    (fun n => (ae_hasDeriv hD).mono fun x hx => by
      have h1 := integral_blockOpt_le hD n.succ_pos hm (floor_lt hx.1 (hN n))
      dsimp only [V]; split_ifs
      · exact h1
      · exact (h0 _ _).trans h1)
    (by
      filter_upwards [block_limit hD hT hk, ae_hasDeriv hD] with x hx hx1
      refine Tendsto.comp (g := fun n : ℕ => V n ⌊(blocks T n:ℝ) * x⌋₊) ?_
        (tendsto_add_atTop_nat 1)
      by_cases hxZ : x ∈ Z
      · rw [indicator_of_notMem (by simpa using hxZ)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact (ite_eq_right (not_outside (blocks_pos hT hn) hx1.1.1 hxZ)).symm
      · rw [indicator_of_mem (by simpa using hxZ)]
        refine hx.congr' ?_
        filter_upwards [eventually_outside hZ hT hx1.1 hxZ] with n hn
        exact (ite_eq_left hn).symm)
    ((ae_hasDeriv hD).mono fun x hx =>
      (oneBin_tendsto hD hT hx.1 hx.2.2).comp (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((scale_cube_tendsto hT).mul_const _).add_const 1).comp (tendsto_add_atTop_nat 1))
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  rw [step_integral (V (n+1)) (hN n), Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (outside_sub _ _)]

/-- The blocks outside Z together are a part of [0,1] outside Z. -/
theorem outside_integral {h : ℝ → ℝ} (h0 : ∀ x, 0 ≤ h x) (hi : IntervalIntegrable h volume 0 1)
    (hZ : IsClosed Z) (hZ1 : Z ⊆ Icc 0 1) {N : ℕ} (hN : 0 < N) :
    (∑ J ∈ outside Z N, ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, h x) + (∫ x in Z, h x) ≤
      ∫ x in (0:ℝ)..1, h x := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hI : IntegrableOn h (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hi.1
  have hle (J : ℕ) : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
  have hsub (J) (hJ : J ∈ outside Z N) : Ioc ((J:ℝ)/N) (((J:ℝ)+1)/N) ⊆ Icc 0 1 \ Z := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_outside.mp hJ
    have h3 : ((J:ℝ)+1)/N ≤ 1 := by rw [div_le_one hN']; exact_mod_cast h1
    exact ⟨⟨(by positivity : (0:ℝ) ≤ (J:ℝ)/N).trans hx.1.le, hx.2.trans h3⟩,
      Set.disjoint_left.mp h2 (Ioc_subset_Icc_self hx)⟩
  have hdis : Set.PairwiseDisjoint (↑(outside Z N) : Set ℕ)
      fun J : ℕ => Ioc ((J:ℝ)/N) (((J:ℝ)+1)/N) := by
    have key {i j : ℕ} (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
      gcongr; exact_mod_cast hij
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact hy.1.not_ge (hx.2.trans (key h1))
    · exact hx.1.not_ge (hy.2.trans (key h1))
  have hId : IntegrableOn h (Icc 0 1 \ Z) := hI.mono_set sdiff_subset
  have h1 : (∑ J ∈ outside Z N, ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, h x) ≤ ∫ x in Icc 0 1 \ Z, h x := by
    calc _ = ∑ J ∈ outside Z N, ∫ x in Ioc ((J:ℝ)/N) (((J:ℝ)+1)/N), h x :=
          Finset.sum_congr rfl fun J _ => intervalIntegral.integral_of_le (hle J)
      _ = ∫ x in ⋃ J ∈ outside Z N, Ioc ((J:ℝ)/N) (((J:ℝ)+1)/N), h x :=
          (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdis
            fun J hJ => hId.mono_set (hsub J hJ)).symm
      _ ≤ _ := setIntegral_mono_set hId (ae_of_all _ h0) (ae_of_all _ fun x hx =>
          iUnion₂_subset hsub hx)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_sdiff hZ.measurableSet hI hZ1] at h1
  linarith

end OracleCount.SharpCount
