module

public import SampleMenu.Phases

/-! # Sums over the good blocks

The fraction of the other blocks is small, the windows have at most G cells in total, and the mean
costs have a sum of order n^(1/3), with a constant that does not depend on the blocks. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g r : ℝ → ℝ} {c l R w : ℝ} {T K : ℕ} {G : ℕ → ℕ}

/-- **The fraction of the blocks that are not good.** -/
theorem bad_fraction (hD : Dens f g) (hr : Placement r c)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l)) (hl : 0 < l) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ T : ℕ, 0 < T → ∀ θ ϑ : ℝ, 0 < θ → 0 < ϑ → ∀ᶠ n in atTop,
      ((Finset.range (blocks T n) \
        goodSet f r R (ϑ/cb n) θ (blocks T n) (G n)).card : ℝ) ≤ δ * blocks T n := by
  have ir : Integrable (fun x => |r x|) unitVol := hr.int.1.abs
  have ig : Integrable (fun x => |g x|) unitVol := (hD.int 0 1).1.abs
  let I : ℝ := ∫ x, (|r x| + |g x|) ∂unitVol
  have hI : 0 ≤ I := integral_nonneg fun x => by positivity
  refine ⟨2*(I+1)/δ, by positivity, fun T hT θ ϑ hθ hϑ => ?_⟩
  set R := 2*(I+1)/δ
  have hR : 0 < R := by positivity
  have hG0 : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [(crit_atTop hl hG).eventually_gt_atTop 0] with n h
    exact_mod_cast h
  let A (n : ℕ) : Finset ℕ := Finset.range (blocks T n) \
    goodSet f r R (ϑ/cb n) θ (blocks T n) (G n)
  let ψ (n : ℕ) : ℝ → ℝ := blockFn (fun J => (J:ℝ)/blocks T n) (A n) fun _ => 1
  let φ (n : ℕ) (x : ℝ) : ℝ := max (ψ n x - (|r x| + |g x|)/R) 0
  have hψ (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ ψ n x ∧ ψ n x ≤ 1 := by
    classical
    simp only [ψ]
    rw [avg_at (blocks_pos hT hn) Finset.sdiff_subset _ hx]
    split_ifs <;> norm_num
  have hae : ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 ∧ HasDerivAt f (g x) x ∧
      HasDerivAt (prim r) (r x) x := by
    have hdr : ∀ᵐ x ∂unitVol, HasDerivAt (prim r) (r x) x := by
      unfold unitVol
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hr.int.ae_hasDerivAt_integral] with x hx h1
      have hx' : x ∈ uIcc (0:ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx
      exact h1 hx' 0 left_mem_uIcc
    filter_upwards [ae_hasDeriv hD, hdr] with x h1 h2 using ⟨h1.1, h1.2.1, h2⟩
  have irg : Integrable (fun x => (|r x| + |g x|)/R) unitVol := (ir.add ig).div_const _
  have hφi (n : ℕ) : Integrable (φ n) unitVol :=
    ((blockFn_integrable _ _ _).sub irg).pos_part
  have h1 : Tendsto (fun n => ∫ x, φ n x ∂unitVol) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := unitVol) (l := atTop)
      (F := φ) (f := fun _ => 0) (fun _ => 1)
      (Eventually.of_forall fun n => (hφi n).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · simpa using h
    · filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards [hae] with x hx
      have : 0 ≤ (|r x| + |g x|)/R := by positivity
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(hψ n hn x hx.1).2]) zero_le_one
    · filter_upwards [hae] with x hx
      refine tendsto_const_nhds.congr' ?_
      by_cases hs : r x < R ∧ |g x| < R
      · filter_upwards [idx_good hT hG hG0 hl hθ hϑ hx.1 hx.2.2 hx.2.1 hs.1 hs.2,
          eventually_gt_atTop 0] with n h2 hn
        classical
        have h3 : ψ n x = 0 := by
          simp only [ψ]
          rw [avg_at (blocks_pos hT hn) Finset.sdiff_subset _ hx.1]
          exact ite_eq_right fun h => (Finset.mem_sdiff.1 h).2 h2
        have : 0 ≤ (|r x| + |g x|)/R := by positivity
        refine (max_eq_right ?_).symm
        rw [h3]; linarith
      · filter_upwards [eventually_gt_atTop 0] with n hn
        refine (max_eq_right ?_).symm
        have h3 : 1 ≤ (|r x| + |g x|)/R := by
          rw [le_div_iff₀ hR, one_mul]
          have a1 := abs_nonneg (r x)
          have a2 := abs_nonneg (g x)
          have a3 := le_abs_self (r x)
          by_contra h4
          exact hs ⟨by linarith, by linarith⟩
        linarith [(hψ n hn x hx.1).2]
  filter_upwards [h1.eventually_le_const (half_pos hδ), eventually_gt_atTop 0] with n h2 hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  have h3 := avg_eq (blocks_pos hT hn) (A := A n) Finset.sdiff_subset fun _ => 1
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 : ∫ x, ψ n x ∂unitVol ≤ ∫ x, (φ n x + (|r x| + |g x|)/R) ∂unitVol :=
    integral_mono (blockFn_integrable _ _ _) ((hφi n).add irg) fun x => by
      have := le_max_left (ψ n x - (|r x| + |g x|)/R) 0
      simp only [φ]; linarith
  rw [integral_add (hφi n) irg, integral_div] at h4
  have h5 : I / R ≤ δ/2 := by
    rw [div_le_iff₀ hR]
    simp only [R]
    have : δ/2 * (2*(I+1)/δ) = I+1 := by field_simp
    linarith
  rw [← div_le_iff₀ hN]
  simp only [ψ] at h4
  rw [h3] at h4
  linarith

/-- The number of cells of all windows. -/
theorem sum_rho (hr : Placement r c) (hc : 0 < c) {N : ℕ} (hN : 0 < N) {A : Finset ℕ}
    (hA : A ⊆ Finset.range N) (G : ℕ) : ∑ J ∈ A, (G:ℝ)/N * blockRho r N J ≤ G := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine (Finset.sum_le_sum_of_subset_of_nonneg hA fun J hJ _ => mul_nonneg (by positivity)
    (hc.le.trans (rho_ge hr hc hN (Finset.mem_range.1 hJ)))).trans_eq ?_
  have e (J : ℕ) : (G:ℝ)/N * blockRho r N J =
      G * (prim r (((J+1:ℕ):ℝ)/N) - prim r ((J:ℝ)/N)) := by
    rw [blockRho]; push_cast; field_simp
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_range_sub fun J : ℕ => prim r ((J:ℝ)/N), div_self hN'.ne',
    show prim r 1 = 1 from hr.mass]
  simp [prim_zero]

/-- One bin per cell. -/
theorem mean_cells (hD : Dens f g) {n m : ℕ} (hn : 0 < n) {q : ℕ → ℝ} (hq : Win q m)
    (hw : ∀ i < m, q (i+1) - q i ≤ w) : ∫ X, opt (meshCost f X q) m ∂iidLaw (densLaw f) n ≤
      supBd g * m + n * w^2 * ∫ t in (q 0)..(q m), g t ^ 2 := by
  have hcell (i : ℕ) (hi : i < m) := charge_mean hD hn (hq.mem hi.le).1
    (hq.lt i (i+1) (Nat.lt_succ_self i) hi) (hq.mem hi).2
  let F (i : ℕ) (X : Fin n → ℝ) : ℝ := n * massErr f X (q i) (q (i+1)) ^ 2 / (q (i+1) - q i)
  have h1 (X : Fin n → ℝ) : ∀ k ≤ m, opt (meshCost f X q) k ≤
      ∑ i ∈ Finset.range k, F i X + n * w^2 * ∫ t in (q 0)..(q k), g t ^ 2 := by
    intro k hk
    induction k with
    | zero => simp [opt_zero]
    | succ k ih =>
      have hlt := hq.lt k (k+1) (Nat.lt_succ_self k) hk
      refine (opt_le _ (Nat.lt_succ_self k)).trans ?_
      rw [Finset.sum_range_succ, meshCost_split hD.cont X hlt,
        ← intervalIntegral.integral_add_adjacent_intervals (hD.sq (q 0) (q k))
          (hD.sq (q k) (q (k+1)))]
      have h2 := bias_le_energy hD hlt.le
      have h3 : 0 ≤ ∫ t in (q k)..(q (k+1)), g t ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall hlt.le fun _ => sq_nonneg _
      have h4 : (q (k+1) - q k)^2 ≤ w^2 :=
        pow_le_pow_left₀ (sub_pos.2 hlt).le (hw k hk) 2
      have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h4 h3))
        n.cast_nonneg (α := ℝ)
      have h6 := ih (by omega)
      simp only [F]
      linarith
  have := hD.prob
  have hi : Integrable (fun X => ∑ i ∈ Finset.range m, F i X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => (hcell i (Finset.mem_range.1 hi)).1
  refine (integral_mono (meshOpt_integrable hD hn hq) (hi.add (integrable_const _))
    fun X => h1 X m le_rfl).trans ?_
  have e := integral_add hi (integrable_const (μ := iidLaw (densLaw f) n)
    (n * w^2 * ∫ t in (q 0)..(q m), g t ^ 2))
  rw [integral_const, probReal_univ, one_smul] at e
  refine e.trans_le (add_le_add ?_ le_rfl)
  rw [integral_finsetSum _ fun i hi => (hcell i (Finset.mem_range.1 hi)).1]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => (hcell i (Finset.mem_range.1 hi)).2).trans_eq
    ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_comm]

/-- **The mean costs of the windows.** -/
theorem sum_means (hD : Dens f g) (hr : Placement r c) (hc : 0 < c) (hK : 0 < K) {n N G : ℕ}
    (hG : 0 < G) (hN : 0 < N) (hn : 0 < n) (hw : w = 1/(c*G)) (h10 : 10*w ≤ 1/N) {A : Finset ℕ}
    (hA : A ⊆ Finset.range N) {j : ℕ} (hj : j ≤ K) :
    ∑ J ∈ A, phaseMean f n ((J:ℝ)/N) (blockD r N G J) K (blockM r w N G J) j ≤
      supBd g * G + n * w^2 * supBd g := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hS := supBd_pos g
  have h1 : ∀ J ∈ A, phaseMean f n ((J:ℝ)/N) (blockD r N G J) K (blockM r w N G J) j ≤
      supBd g * ((G:ℝ)/N * blockRho r N J) + n * w^2 *
        ∫ t in ((J:ℝ)/N)..(((J+1:ℕ):ℝ)/N), g t ^ 2 := fun J hJ => by
    have hJ2 := Finset.mem_range.1 (hA hJ)
    obtain ⟨hd, hdw, hm, -, hh, hm2⟩ := block_fit hr hc hG hN hJ2 hw h10
    have e : ((J+1:ℕ):ℝ)/N = (J:ℝ)/N + 1/N := by push_cast; exact add_div _ _ _
    have hu1 : (J:ℝ)/N + 1/N ≤ 1 := by
      rw [← e]; exact (div_le_one hN').2 (by exact_mod_cast hJ2)
    obtain ⟨w1, w2, w3⟩ := phase_win (show 0 ≤ (J:ℝ)/N by positivity) hu1 hd hK hh hj
    refine (mean_cells hD hn w1 (w := w) fun i _ => by
      rw [phase, pt_succ, add_sub_cancel_left]; exact hdw).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left hm2 hS.le) (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    exact intervalIntegral.integral_mono_interval w2 (w1.le (Nat.zero_le _) le_rfl)
      (by rw [e]; linarith) (ae_of_all _ fun _ => sq_nonneg _) (hD.sq _ _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := supBd g), ← Finset.mul_sum (a := (n:ℝ) * w^2)]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_rho hr hc hN hA G) hS.le)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hA fun J _ _ =>
    intervalIntegral.integral_nonneg_of_forall (by gcongr; omega) fun _ => sq_nonneg _).trans ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun J : ℕ => (J:ℝ)/N)
    fun J _ => hD.sq _ _]
  simp only [Nat.cast_zero, zero_div, div_self hN'.ne']
  unfold supBd; linarith

end OracleCount.SampleMenu
