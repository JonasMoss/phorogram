import Information.BestFixed
import FewKnots.Main
import BinNumber.Cuts
import Mathlib.Tactic

/-! # Bins fixed before the data, with a given density

The bins are placed by a density r on [0,1]: each of the K bins holds the share 1/K of ∫ r. If
K/n^(1/3) → x > 0, then n^(2/3) times the mean loss tends to
∫ f'^2/(12 x² r²) + x ∫ f r (`placed_limit`). The first part is bias and the second is noise. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FixedPlaces
open GeneralPilot SharpRisk GridGeneral FewKnots BinNumber
variable {f r : ℝ → ℝ} {p : ℕ → ℝ} {K n : ℕ} {c x : ℝ}

/-- The K bins between the points p 0, …, p K. -/
def binsOf (p : ℕ → ℝ) (K : ℕ) : Bins := cutBins fun j : Fin (K+1) => p j

theorem mesh_cuts (hp : Mesh p K) : BinNumber.Cuts fun j : Fin (K+1) => p j :=
  ⟨hp.first, by simpa using hp.last, fun i j h => hp.lt i j h (Nat.lt_succ_iff.mp j.2)⟩

/-- The mass of the bin J. -/
def cellMass (f : ℝ → ℝ) (p : ℕ → ℝ) (J : ℕ) : ℝ := prim (ext f) (p (J+1)) - prim (ext f) (p J)

/-- The mean loss is bias plus noise. -/
theorem mean_mesh (h : H1Density f) (hp : Mesh p K) (hn : 0 < n) :
    ∫ X, histLoss f X (binsOf p K) ∂sampleLaw f n = cellBias f p K +
      (∑ J ∈ Finset.range K, cellMass f p J / (p (J+1) - p J) -
        ∑ J ∈ Finset.range K, cellMass f p J ^ 2 / (p (J+1) - p J)) / n := by
  unfold binsOf
  rw [(Information.mean_hist h (mesh_cuts hp).free hn).2, (mesh_cuts hp).sum]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun J => SharpRisk.bias (ext f) (p J) (p (J+1)) +
    (prim (ext f) (p (J+1)) - prim (ext f) (p J)) *
      (1 - (prim (ext f) (p (J+1)) - prim (ext f) (p J))) / n / (p (J+1) - p J)),
    Finset.sum_add_distrib, ← cellBias_ext f hp, cellBias, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold cellMass; ring

/-- A bound for f on the line. -/
theorem ext_bound (h : H1Density f) : ∃ M, 0 < M ∧ ∀ y, ext f y ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  refine ⟨max M 1, by positivity, fun y => ?_⟩
  have h1 : max 0 (min y 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have e : ext f y = ext f (max 0 (min y 1)) := by
    simp only [ext, min_eq_left h1, max_eq_right (le_max_left (0:ℝ) (min y 1))]
  rw [e]
  exact (hM ⟨_, ⟨le_max_left _ _, h1⟩, rfl⟩).trans (le_max_left _ _)

theorem mass_eq (h : H1Density f) (a b : ℝ) :
    prim (ext f) b - prim (ext f) a = ∫ t in a..b, ext f t :=
  intervalIntegral.integral_interval_sub_left (μ := volume) (h.dens.cont.intervalIntegrable _ _)
    (h.dens.cont.intervalIntegrable _ _)

theorem mass_bounds (h : H1Density f) {M : ℝ} (hM : ∀ y, ext f y ≤ M) (hp : Mesh p K) {J : ℕ}
    (hJ : J < K) : 0 ≤ cellMass f p J ∧ cellMass f p J ≤ M * (p (J+1) - p J) := by
  have hlt := hp.lt J (J+1) (Nat.lt_succ_self J) hJ
  rw [cellMass, mass_eq h]
  refine ⟨intervalIntegral.integral_nonneg hlt.le fun y _ => h.dens.nonneg y, ?_⟩
  have := intervalIntegral.integral_mono_on (μ := volume) hlt.le (h.dens.cont.intervalIntegrable _ _)
    (intervalIntegrable_const (c := M)) fun y _ => hM y
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  exact this

theorem mass_total (h : H1Density f) (hp : Mesh p K) : ∑ J ∈ Finset.range K, cellMass f p J = 1 := by
  unfold cellMass
  rw [Finset.sum_range_sub fun J => prim (ext f) (p J), hp.first, hp.last, h.dens.prim_one, prim_zero,
    sub_zero]

/-- The squares of the masses matter little. -/
theorem square_part (h : H1Density f) {M : ℝ} (hM : ∀ y, ext f y ≤ M) (hp : Mesh p K) :
    0 ≤ ∑ J ∈ Finset.range K, cellMass f p J ^ 2 / (p (J+1) - p J) ∧
      ∑ J ∈ Finset.range K, cellMass f p J ^ 2 / (p (J+1) - p J) ≤ M := by
  have hg {J} (hJ : J ∈ Finset.range K) : 0 < p (J+1) - p J :=
    sub_pos.2 (hp.lt J (J+1) (Nat.lt_succ_self J) (Finset.mem_range.1 hJ))
  refine ⟨Finset.sum_nonneg fun J hJ => div_nonneg (sq_nonneg _) (hg hJ).le, ?_⟩
  calc _ ≤ ∑ J ∈ Finset.range K, M * cellMass f p J := Finset.sum_le_sum fun J hJ => by
        obtain ⟨h1, h2⟩ := mass_bounds h hM hp (Finset.mem_range.1 hJ)
        rw [div_le_iff₀ (hg hJ)]; nlinarith
    _ = M := by rw [← Finset.mul_sum, mass_total h hp, mul_one]

/-- **The noise.** The sum of mass over width, divided by K, tends to ∫ f r. -/
theorem noise_limit (h : H1Density f) (hc : 0 < c) (hr : Placement r c) {p : ℕ → ℕ → ℝ}
    (hp : ∀ K, 0 < K → PlacedBy r (p K) K) :
    Tendsto (fun K : ℕ => (∑ J ∈ Finset.range K, cellMass f (p K) J / (p K (J+1) - p K J)) / K) atTop
      (𝓝 (∫ y in (0:ℝ)..1, ext f y * r y)) := by
  have hF := h.dens.cont
  have hu := isCompact_Icc (a := (0:ℝ)) (b := 1) |>.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu (ε/2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1/(c*δ))
  refine ⟨N, fun K hK => ?_⟩
  have hK' : (0:ℝ) < K := lt_trans (by positivity) (hN.trans (by exact_mod_cast hK))
  have hK0 : 0 < K := by exact_mod_cast hK'
  obtain ⟨hm, hq⟩ := hp K hK0
  set q := p K
  have hmem {J} (hJ : J ≤ K) := hm.win_all.mem hJ
  have hlt {J} (hJ : J < K) := hm.lt J (J+1) (Nat.lt_succ_self J) hJ
  have hint {J} (hJ : J < K) : IntervalIntegrable r volume (q J) (q (J+1)) := hr.intOn (hmem hJ.le) (hmem hJ)
  have hFr {J} (hJ : J < K) : IntervalIntegrable (fun y => ext f y * r y) volume (q J) (q (J+1)) :=
    (hint hJ).continuousOn_mul hF.continuousOn
  have hshare {J} (hJ : J < K) : ∫ y in q J..q (J+1), r y = 1/K := by
    rw [← hr.sub (hmem hJ.le) (hmem hJ), hq J hJ.le, hq (J+1) hJ]; push_cast; ring
  have hgap {J} (hJ : J < K) : q (J+1) - q J < δ := by
    have h1 := hr.sub_ge (hmem hJ.le).1 (hlt hJ).le (hmem hJ).2
    rw [hr.sub (hmem hJ.le) (hmem hJ), hshare hJ] at h1
    have h2 : 1 < K*(c*δ) := by
      rw [← div_lt_iff₀ (by positivity)]; exact hN.trans (by exact_mod_cast hK)
    have h3 : (K:ℝ)*(c*(q (J+1) - q J)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hK'.le
      rwa [mul_one_div, div_self hK'.ne'] at this
    by_contra! h4
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (K:ℝ)*c by positivity)
    nlinarith
  have hcell {J} (hJ : J < K) : |cellMass f q J / (q (J+1) - q J) / K - ∫ y in q J..q (J+1), ext f y * r y| ≤
      ε/2 * (1/K) := by
    set A := cellMass f q J / (q (J+1) - q J)
    have hw := sub_pos.2 (hlt hJ)
    have near : ∀ y ∈ Icc (q J) (q (J+1)), |A - ext f y| ≤ ε/2 := fun y hy => by
      have hy' : y ∈ Icc (0:ℝ) 1 := ⟨(hmem hJ.le).1.trans hy.1, hy.2.trans (hmem hJ).2⟩
      have hb : ∀ z ∈ Icc (q J) (q (J+1)), |ext f z - ext f y| ≤ ε/2 := fun z hz => by
        have := hd z ⟨(hmem hJ.le).1.trans hz.1, hz.2.trans (hmem hJ).2⟩ y hy' (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2, hy.1, hy.2, hgap hJ])
        rw [Real.dist_eq] at this; exact this.le
      have hii := hF.intervalIntegrable (μ := volume) (q J) (q (J+1))
      have h1 := intervalIntegral.integral_mono_on (hlt hJ).le hii
        (intervalIntegrable_const (c := ext f y + ε/2)) fun z hz => by linarith [(abs_le.1 (hb z hz)).2]
      have h2 := intervalIntegral.integral_mono_on (hlt hJ).le
        (intervalIntegrable_const (c := ext f y - ε/2)) hii fun z hz => by linarith [(abs_le.1 (hb z hz)).1]
      rw [intervalIntegral.integral_const, smul_eq_mul, ← mass_eq h] at h1 h2
      rw [abs_le]
      constructor
      · have : ext f y - ε/2 ≤ A := by rw [le_div_iff₀ hw]; unfold cellMass; linarith
        linarith
      · have : A ≤ ext f y + ε/2 := by rw [div_le_iff₀ hw]; unfold cellMass; linarith
        linarith
    have e1 : A / K - ∫ y in q J..q (J+1), ext f y * r y = ∫ y in q J..q (J+1), (A - ext f y) * r y := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub ((hint hJ).const_mul A) (hFr hJ), intervalIntegral.integral_const_mul,
        hshare hJ, mul_one_div]
    rw [e1, ← hshare hJ, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (hlt hJ).le ?_ ((hint hJ).const_mul _)
    have hl := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (hmem hJ.le).1 (hmem hJ).2) hr.low
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hl] with y h1 hy
    have h0 : 0 ≤ r y := hc.le.trans (h1 hy)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (near y (Ioc_subset_Icc_self hy)) h0
  have e3 := intervalIntegral.sum_integral_adjacent_intervals (n := K) (μ := volume) (a := q)
    (f := fun y => ext f y * r y) fun J hJ => hFr hJ
  rw [hm.first, hm.last] at e3
  rw [Real.dist_eq, ← e3, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (Finset.sum_le_sum fun J hJ => hcell (Finset.mem_range.1 hJ)).trans_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (K:ℝ) * (ε/2*(1/K)) = ε/2 := by field_simp
  linarith

/-- The limit of the scaled mean loss with x n^(1/3) bins placed by r. -/
def placedCost (f r : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2)/12/x^2 + x * ∫ y in (0:ℝ)..1, f y * r y

/-- **Bins fixed before the data.** Place K bins by the density r ≥ c > 0, with K/n^(1/3) → x > 0.
Then n^(2/3) times the mean loss tends to `placedCost f r x`. -/
theorem placed_limit (h : H1Density f) (hc : 0 < c) (hr : Placement r c) {p : ℕ → ℕ → ℝ}
    (hp : ∀ K, 0 < K → PlacedBy r (p K) K) (hx : 0 < x) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (binsOf (p (K n)) (K n)) ∂sampleLaw f n) atTop (𝓝 (placedCost f r x)) := by
  obtain ⟨M, hM0, hM⟩ := ext_bound h
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hKr : Tendsto (fun n => (K n:ℝ)) atTop atTop := by
    refine (hK.pos_mul_atTop hx ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have hKt : Tendsto K atTop atTop := tendsto_natCast_atTop_iff.1 hKr
  have h1 := ((menu_bias_limit h hc hr hp).comp hKt).div (hK.pow 2) (by positivity)
  have h2 := hK.mul ((noise_limit h hc hr hp).comp hKt)
  have h3 : Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (K n), cellMass f (p (K n)) J ^ 2 /
      (p (K n) (J+1) - p (K n) J)) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.const_div_atTop M) ?_ ?_ <;>
      filter_upwards [hKt.eventually_gt_atTop 0] with n hn
    · exact div_nonneg (square_part h hM (hp _ hn).1).1 (by positivity)
    · exact div_le_div_of_nonneg_right (square_part h hM (hp _ hn).1).2 (by positivity)
  have h4 := (h1.add h2).sub h3
  have e : ∫ y in (0:ℝ)..1, ext f y * r y = ∫ y in (0:ℝ)..1, f y * r y :=
    intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le zero_le_one] at hy; simp only [ext_eq hy]
  rw [sub_zero, e] at h4
  refine h4.congr' ?_
  filter_upwards [hKt.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hk : (0:ℝ) < K n := by exact_mod_cast hn
  rw [mean_mesh h (hp _ hn).1 hn0]
  simp only [Function.comp, Pi.div_apply]
  set t := (n:ℝ)^(1/3:ℝ) with ht'
  have t0 : 0 < t := by positivity
  have e1 : (n:ℝ)^(2/3:ℝ) = t^2 := by
    rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e2 : (n:ℝ) = t^3 := by rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [e1]
  generalize (∑ J ∈ Finset.range (K n), cellMass f (p (K n)) J ^ 2 / (p (K n) (J+1) - p (K n) J)) = A
  generalize (∑ J ∈ Finset.range (K n), cellMass f (p (K n)) J / (p (K n) (J+1) - p (K n) J)) = B
  generalize cellBias f (p (K n)) (K n) = D
  rw [e2]
  field_simp
  ring

end OracleCount.FixedPlaces
