import LossWeight.Loss
import FixedPlaces.Placed

/-! # Bias and noise of fixed bins with a weight

The bins are placed by a density r. Each bin has the weight v at its left end. The weighted sums of
the bias and of the noise have the limits of the unweighted ones with v under the integral. For the
bias the cells near almost every x are close to their limit, and the unweighted sum dominates. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk GridGeneral FewKnots FixedPlaces

variable {v f g r : ℝ → ℝ} {a b c : ℝ} {K : ℕ}

/-- The sum of the squared biases of the bins, with the weight v at the left ends. -/
def biasW (v f : ℝ → ℝ) (p : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ J ∈ Finset.range K, v (p J) * SharpRisk.bias f (p J) (p (J+1))

theorem seq_biasW (hv : Weight v a b) {P : ℕ → ℕ → ℝ} {G : ℕ → ℕ} {δ : ℝ → ℝ} {C l : ℝ}
    (h : MeshSeq P G δ C l) (hD : Dens f g) :
    Tendsto (fun n : ℕ => (n:ℝ) * biasW v f (P n) (G n) / cb n) atTop
      (𝓝 (∫ x, v x * (g x ^ 2 * δ x ^ 2 / 12) ∂unitVol)) := by
  let F (n J : ℕ) : ℝ := (n:ℝ) * SharpRisk.bias f (P n J) (P n (J+1)) /
    (cb n * (P n (J+1) - P n J))
  have hlt : ∀ᶠ n in atTop, ∀ J < G n, P n J < P n (J+1) := by
    filter_upwards [h.mesh] with n h1 J hJ using h1.lt _ _ (by omega) hJ
  have hmon : ∀ᶠ n in atTop, ∀ i j, i ≤ j → j ≤ G n → P n i ≤ P n j :=
    h.mesh.mono fun _ h1 _ _ hij hj => h1.win_all.le hij hj
  have hin : ∀ᶠ n in atTop, ∀ J ∈ Finset.range (G n),
      0 ≤ P n J ∧ P n J ≤ P n (J+1) ∧ P n (J+1) ≤ 1 := by
    filter_upwards [h.mesh, hlt] with n h1 h2 J hJ
    have hJ := Finset.mem_range.1 hJ
    exact ⟨(h1.win_all.mem hJ.le).1, (h2 J hJ).le, (h1.win_all.mem hJ).2⟩
  have hpt : ∀ᵐ x ∂unitVol, ∃ k : ℕ → ℕ, Tendsto (fun n => F n (k n)) atTop (𝓝 (g x^2 * δ x^2/12)) ∧
      Tendsto (fun n => P n (k n)) atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, k n < G n ∧ x ∈ Ico (P n (k n)) (P n (k n + 1)) := by
    filter_upwards [h.fn.bound, ae_hasDeriv hD, h.cells 1 one_pos] with x hd hx ⟨k, hk⟩
    have hw : NearWin x (δ x) 1 (fun n => shiftMesh (P n) (k n)) := by
      simpa only [mul_one] using hk.win
    have hmem : ∀ᶠ n in atTop, k n < G n ∧ x ∈ Ico (P n (k n)) (P n (k n + 1)) := by
      simpa only [mul_one, Nat.div_one] using hk.mem
    have h1 := hw.cost_bias hD.cont hd.1 hx.2.1 (i := 0) (j := 1) one_pos le_rfl
    have h2 := hw.width 1 le_rfl
    simp only [shiftMesh, add_zero, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul] at h1 h2
    refine ⟨k, ?_, ?_, hmem⟩
    · have h3 := h1.div h2 hd.1.ne'
      have hne := hd.1.ne'
      have e : g x ^ 2 * δ x ^ 3 / 12 / δ x = g x ^ 2 * δ x ^ 2 / 12 := by field_simp
      rwa [e] at h3
    · have hw0 : Tendsto (fun n => P n (k n + 1) - P n (k n)) atTop (𝓝 0) := by
        have := h2.mul (cb_atTop.const_div_atTop 1)
        rw [mul_zero] at this
        refine this.congr' ?_
        filter_upwards [cb_eventually] with n hc
        field_simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hw0.const_sub x)
        tendsto_const_nhds (hmem.mono fun n h => ?_) (hmem.mono fun n h => h.2.1)
      linarith [h.2.2]
  have hF0 : ∀ᶠ n in atTop, ∀ J ∈ Finset.range (G n), 0 ≤ F n J := by
    filter_upwards [hlt, cb_eventually] with n h1 hc J hJ
    have hw := sub_pos.2 (h1 J (Finset.mem_range.1 hJ))
    have h3 := SharpRisk.bias_nonneg (f := f) (h1 J (Finset.mem_range.1 hJ)).le
    positivity
  have hsum (u : ℕ → ℕ → ℝ) : ∀ᶠ n in atTop,
      ∫ x, blockFn (P n) (Finset.range (G n)) (fun J => u n J * F n J) x ∂unitVol =
        (n:ℝ) * (∑ J ∈ Finset.range (G n), u n J * SharpRisk.bias f (P n J) (P n (J+1))) / cb n := by
    filter_upwards [hlt, hin, cb_eventually] with n h1 h2 hc
    rw [blockFn_integral h2, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have := sub_pos.2 (h1 J (Finset.mem_range.1 hJ))
    simp only [F]; field_simp
  have hint : Integrable (fun x => g x^2 * δ x^2/12) unitVol := by
    have h1 := ((dens_sq_int hD).const_mul (C^2)).div_const 12
    refine h1.mono' ((((dens_sq_int hD).aestronglyMeasurable.aemeasurable).mul
      (h.fn.meas.pow_const 2)).div_const 12).aestronglyMeasurable ?_
    filter_upwards [h.fn.bound] with x hx
    rw [Real.norm_of_nonneg (by positivity), mul_comm (C^2)]
    have := hx.1.le
    gcongr
    exact hx.2
  have hmain := pratt_eventually
    (φ := fun n => blockFn (P n) (Finset.range (G n)) (fun J => v (P n J) * F n J))
    (H := fun n => blockFn (P n) (Finset.range (G n)) (fun J => b * F n J))
    (φ' := fun x => v x * (g x ^ 2 * δ x ^ 2 / 12)) (H' := fun x => b * (g x ^ 2 * δ x ^ 2 / 12))
    (hint.const_mul _) ?_ ?_ ?_ ?_
  · exact hmain.congr' (hsum fun n J => v (P n J))
  · filter_upwards [hF0] with n h0
    exact ⟨(blockFn_measurable _ _ _).aestronglyMeasurable, blockFn_integrable _ _ _, fun x =>
      ⟨blockFn_nonneg (fun J hJ => mul_nonneg (hv.pos' _).le (h0 J hJ)) x, blockFn_mono subset_rfl
        (fun J hJ => mul_le_mul_of_nonneg_right (hv.le _) (h0 J hJ))
        (fun J hJ => mul_nonneg hv.b_pos.le (h0 J hJ)) x⟩⟩
  · filter_upwards [hpt] with x ⟨k, h1, h2, hmem⟩
    refine (((hv.cont.tendsto x).comp h2).mul h1).congr' ?_
    filter_upwards [hmem, hmon] with n h4 h5
    exact (blockFn_eq (F := fun J => v (P n J) * F n J) h5 subset_rfl (Finset.mem_range.2 h4.1) h4.2).symm
  · filter_upwards [hpt] with x ⟨k, h1, h2, hmem⟩
    refine (h1.const_mul b).congr' ?_
    filter_upwards [hmem, hmon] with n h4 h5
    exact (blockFn_eq (F := fun J => b * F n J) h5 subset_rfl (Finset.mem_range.2 h4.1) h4.2).symm
  · have h1 := (seq_bias h hD).const_mul b
    rw [integral_const_mul]
    refine h1.congr' ((hsum fun _ _ => b).mono fun n hn => ?_)
    refine Eq.trans ?_ hn.symm
    rw [← Finset.mul_sum, cellBias]; ring

/-- **The weighted bias.** -/
theorem biasW_limit (hv : Weight v a b) (hD : Dens f g) (hc : 0 < c) (hr : Placement r c)
    {p : ℕ → ℕ → ℝ} (hp : ∀ K, 0 < K → PlacedBy r (p K) K) :
    Tendsto (fun K : ℕ => (K:ℝ)^2 * biasW v f (p K) K) atTop
      (𝓝 ((∫ x, v x * (g x ^ 2 / r x ^ 2) ∂unitVol) / 12)) := by
  let G (n : ℕ) : ℕ := ⌊cb n⌋₊
  have hG : Tendsto (fun n => (G n:ℝ) / cb n) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp cb_atTop
  have hG0 : ∀ᶠ n in atTop, 0 < G n :=
    (cb_atTop.eventually_ge_atTop 1).mono fun n h => Nat.floor_pos.2 h
  have hs : PlacedSeq r (fun _ => r) G (fun n => p (G n)) c 1 :=
    ⟨hc, one_pos, hr, fun _ => hr, by simp [l1], hG, hG0.mono fun n h => (hp _ h).1,
      hG0.mono fun n h => (hp _ h).2⟩
  have h1 := seq_biasW hv (hs.meshSeq (by simp [l1])) hD
  have hcube : Tendsto (fun K : ℕ => K^3) atTop atTop := tendsto_pow_atTop three_ne_zero
  have e1 : ∫ x, v x * (g x ^ 2 * (1 / (1 * r x)) ^ 2 / 12) ∂unitVol =
      (∫ x, v x * (g x ^ 2 / r x ^ 2) ∂unitVol) / 12 := by
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [one_mul, inv_pow, div_eq_mul_inv]; ring
  rw [e1] at h1
  refine (h1.comp hcube).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have e2 : cb (K^3) = K := by
    rw [cb, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hK'.le]; norm_num
  have e3 : G (K^3) = K := by simp only [G, e2, Nat.floor_natCast]
  simp only [Function.comp, e2, e3]
  push_cast; field_simp

/-! ### Sums over short bins -/

/-- Each bin holds the share 1/K of r. -/
theorem placed_share (hr : Placement r c) {q : ℕ → ℝ} (hq : PlacedBy r q K) {J : ℕ} (hJ : J < K) :
    ∫ y in q J..q (J+1), r y = 1/K := by
  rw [← hr.sub (hq.1.win_all.mem hJ.le) (hq.1.win_all.mem hJ), hq.2 J hJ.le, hq.2 (J+1) hJ]
  push_cast; ring

/-- Many bins are all short. -/
theorem placed_short (hc : 0 < c) (hr : Placement r c) {p : ℕ → ℕ → ℝ}
    (hp : ∀ K, 0 < K → PlacedBy r (p K) K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ K : ℕ in atTop, ∀ J < K, p K (J+1) - p K J ≤ ρ := by
  have h1 : Tendsto (fun K : ℕ => (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (1/(c*ρ)), eventually_gt_atTop 0] with K h2 hK J hJ
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hq := hp K hK
  have h3 := hr.sub_ge (hq.1.win_all.mem hJ.le).1 (hq.1.lt J (J+1) (Nat.lt_succ_self J) hJ).le
    (hq.1.win_all.mem hJ).2
  rw [hr.sub (hq.1.win_all.mem hJ.le) (hq.1.win_all.mem hJ), placed_share hr hq hJ, le_div_iff₀ hK'] at h3
  rw [div_le_iff₀ (by positivity)] at h2
  by_contra! h4
  have h5 := mul_lt_mul_of_pos_left h4 (show 0 < (K:ℝ)*c by positivity)
  nlinarith

/-- If a value for each bin is close to ψ on the bin, the mean of the values tends to ∫ ψ r. -/
theorem riemann_placed {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hc : 0 < c) (hr : Placement r c)
    {p : ℕ → ℕ → ℝ} (hp : ∀ K, 0 < K → PlacedBy r (p K) K) {A : ℕ → ℕ → ℝ}
    (hA : ∀ ε > 0, ∀ᶠ K : ℕ in atTop, ∀ J < K, ∀ y ∈ Icc (p K J) (p K (J+1)), |A K J - ψ y| ≤ ε) :
    Tendsto (fun K : ℕ => (∑ J ∈ Finset.range K, A K J) / K) atTop
      (𝓝 (∫ y in (0:ℝ)..1, ψ y * r y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hA (ε/2) (half_pos hε), eventually_gt_atTop 0] with K h1 hK
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hq := hp K hK
  have hm := hq.1
  set q := p K
  have hmem {J} (hJ : J ≤ K) := hm.win_all.mem hJ
  have hlt {J} (hJ : J < K) := hm.lt J (J+1) (Nat.lt_succ_self J) hJ
  have hint {J} (hJ : J < K) : IntervalIntegrable r volume (q J) (q (J+1)) :=
    hr.intOn (hmem hJ.le) (hmem hJ)
  have hFr {J} (hJ : J < K) : IntervalIntegrable (fun y => ψ y * r y) volume (q J) (q (J+1)) :=
    (hint hJ).continuousOn_mul hψ.continuousOn
  have hcell {J} (hJ : J < K) : |A K J / K - ∫ y in q J..q (J+1), ψ y * r y| ≤ ε/2 * (1/K) := by
    have e1 : A K J / K - ∫ y in q J..q (J+1), ψ y * r y = ∫ y in q J..q (J+1), (A K J - ψ y) * r y := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub ((hint hJ).const_mul _) (hFr hJ),
        intervalIntegral.integral_const_mul, placed_share hr hq hJ, mul_one_div]
    rw [e1, ← placed_share hr hq hJ, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (hlt hJ).le ?_ ((hint hJ).const_mul _)
    have hl := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (hmem hJ.le).1 (hmem hJ).2) hr.low
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hl] with y h2 hy
    have h0 : 0 ≤ r y := hc.le.trans (h2 hy)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (h1 J hJ y (Ioc_subset_Icc_self hy)) h0
  have e3 := intervalIntegral.sum_integral_adjacent_intervals (n := K) (μ := volume) (a := q)
    (f := fun y => ψ y * r y) fun J hJ => hFr hJ
  rw [hm.first, hm.last] at e3
  rw [Real.dist_eq, ← e3, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (Finset.sum_le_sum fun J hJ => hcell (Finset.mem_range.1 hJ)).trans_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (K:ℝ) * (ε/2*(1/K)) = ε/2 := by field_simp
  linarith

/-- **The weighted noise.** -/
theorem noiseW_limit (hv : Weight v a b) (h : H1Density f) (hc : 0 < c) (hr : Placement r c)
    {p : ℕ → ℕ → ℝ} (hp : ∀ K, 0 < K → PlacedBy r (p K) K) :
    Tendsto (fun K : ℕ => (∑ J ∈ Finset.range K,
      v (p K J) * (cellMass f (p K) J / (p K (J+1) - p K J))) / K) atTop
      (𝓝 (∫ y in (0:ℝ)..1, v y * ext f y * r y)) := by
  have hF := h.dens.cont
  obtain ⟨M, hM0, hM⟩ := ext_bound h
  have hb := hv.b_pos
  refine riemann_placed (ψ := fun y => v y * ext f y) (hv.cont.mul hF) hc hr hp fun ε hε => ?_
  have near {φ : ℝ → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ J < K,
      ∀ y ∈ Icc (p K J) (p K (J+1)), ∀ z ∈ Icc (p K J) (p K (J+1)), |φ z - φ y| ≤ ε := by
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc (a := (0:ℝ)) (b := 1)
      |>.uniformContinuousOn_of_continuous hφ.continuousOn) ε hε
    filter_upwards [placed_short hc hr hp (half_pos hδ), eventually_gt_atTop 0] with K h1 hK J hJ y hy z hz
    have hm := (hp K hK).1.win_all
    have h2 := h1 J hJ
    have := hd z ⟨(hm.mem hJ.le).1.trans hz.1, hz.2.trans (hm.mem hJ).2⟩ y
      ⟨(hm.mem hJ.le).1.trans hy.1, hy.2.trans (hm.mem hJ).2⟩ (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2, hy.1, hy.2])
    rw [Real.dist_eq] at this; exact this.le
  filter_upwards [near hF (ε := ε/(2*b)) (by positivity), near hv.cont (ε := ε/(2*M)) (by positivity),
    eventually_gt_atTop 0] with K h1 h2 hK J hJ y hy
  have hlt := (hp K hK).1.lt J (J+1) (Nat.lt_succ_self J) hJ
  have hw := sub_pos.2 hlt
  set A := cellMass f (p K) J / (p K (J+1) - p K J) with hAdef
  have hii := hF.intervalIntegrable (μ := volume) (p K J) (p K (J+1))
  have h3 : |A - ext f y| ≤ ε/(2*b) := by
    have u1 := intervalIntegral.integral_mono_on hlt.le hii
      (intervalIntegrable_const (c := ext f y + ε/(2*b))) fun z hz => by
        linarith [(abs_le.1 (h1 J hJ y hy z hz)).2]
    have u2 := intervalIntegral.integral_mono_on hlt.le
      (intervalIntegrable_const (c := ext f y - ε/(2*b))) hii fun z hz => by
        linarith [(abs_le.1 (h1 J hJ y hy z hz)).1]
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mass_eq h] at u1 u2
    rw [abs_le]
    constructor
    · have : ext f y - ε/(2*b) ≤ A := by rw [le_div_iff₀ hw]; unfold cellMass; linarith
      linarith
    · have : A ≤ ext f y + ε/(2*b) := by rw [div_le_iff₀ hw]; unfold cellMass; linarith
      linarith
  have h4 := h2 J hJ y hy (p K J) ⟨le_rfl, hlt.le⟩
  have h5 := h.dens.nonneg y
  calc |v (p K J) * A - v y * ext f y|
      = |v (p K J) * (A - ext f y) + (v (p K J) - v y) * ext f y| := by congr 1; ring
    _ ≤ v (p K J) * |A - ext f y| + |v (p K J) - v y| * ext f y := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (hv.pos' _), abs_of_nonneg h5]
    _ ≤ b * (ε/(2*b)) + ε/(2*M) * M := by gcongr; exacts [hv.le _, hM y]
    _ = ε := by field_simp; ring

end OracleCount.LossWeight
