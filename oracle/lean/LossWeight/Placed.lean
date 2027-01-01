import LossWeight.PlacedSums
import LossWeight.Main

/-! # Bins fixed before the data, for the loss ∫ v (H - f)²

v is continuous and positive on [0,1], and the K bins are placed by a density r ≥ c > 0: each holds
the share 1/K of ∫ r.

* `placed_weighted`: if K/n^(1/3) → x > 0, then n^(2/3) times the mean loss tends to
  ∫ v f'^2/(12 x² r²) + x ∫ v f r. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk GridGeneral FewKnots FixedPlaces EdgePlaces Information

variable {v f r : ℝ → ℝ} {a b c x δ : ℝ} {n K : ℕ}

/-- The loss with the weight of each bin taken at its left end. -/
def leftLoss (v f : ℝ → ℝ) (p : ℕ → ℝ) (K : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ J ∈ Finset.range K, v (p J) * binLossOf (ext f) X (p J) (p (J+1))

theorem leftLoss_mean (v : ℝ → ℝ) (h : H1Density f) {p : ℕ → ℝ} (hp : Mesh p K) (hn : 0 < n) :
    Integrable (leftLoss v f p K) (sampleLaw f n) ∧
    ∫ X, leftLoss v f p K X ∂sampleLaw f n = biasW v (ext f) p K +
      (∑ J ∈ Finset.range K, v (p J) * (cellMass f p J / (p (J+1) - p J)) -
        ∑ J ∈ Finset.range K, v (p J) * (cellMass f p J ^ 2 / (p (J+1) - p J))) / n := by
  have := h.dens.prob
  have hl : ∀ J ∈ Finset.range K, 0 ≤ p J ∧ p J < p (J+1) ∧ p (J+1) ≤ 1 := fun J hJ => by
    have hJ := Finset.mem_range.1 hJ
    exact ⟨(hp.win_all.mem hJ.le).1, hp.lt J (J+1) (Nat.lt_succ_self J) hJ, (hp.win_all.mem hJ).2⟩
  have hi : ∀ J ∈ Finset.range K, Integrable (fun X : Fin n → ℝ =>
      v (p J) * binLossOf (ext f) X (p J) (p (J+1))) (iidLaw (densLaw (ext f)) n) := fun J hJ =>
    (integrable_binLossOf h.dens hn (hl J hJ).1 (hl J hJ).2.1 (hl J hJ).2.2).const_mul _
  rw [sampleLaw, ← h.law_ext]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold leftLoss
  rw [integral_finsetSum _ hi, biasW, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨h1, h2, h3⟩ := hl J hJ
  simp only [binLossOf_bias h.dens.cont _ h2]
  rw [integral_const_mul, integral_add (integrable_const _)
    ((h.dens.mass_var hn h1 h2.le h3).1.div_const _), integral_const, probReal_univ, one_smul,
    integral_div, mass_var_eq h.dens hn h1 h2.le h3]
  unfold cellMass; ring

/-- If v changes little on each bin, the weight at the left end is good enough. -/
theorem lossW_left (hv : Weight v a b) (h : H1Density f) {p : ℕ → ℝ} (hp : Mesh p K)
    (hs : ∀ J < K, ∀ y ∈ Icc (p J) (p (J+1)),
      v y ≤ (1+δ) * v (p J) ∧ v (p J) ≤ (1+δ) * v y) (X : Fin n → ℝ) :
    lossW v f X (binsOf p K) ≤ (1+δ) * leftLoss v f p K X ∧
      leftLoss v f p K X ≤ (1+δ) * lossW v f X (binsOf p K) := by
  have hf := h.dens.cont
  have hB := (mesh_cuts hp).free
  have e : lossW v f X (binsOf p K) = ∑ J ∈ Finset.range K, ∫ y in p J..p (J+1),
      v y * (sampleHeight X (p J) (p (J+1)) - ext f y)^2 := by
    rw [← lossW_ext, lossW, binsOf, (hB.integrate X (fun c z => v z * (c - ext f z)^2)
      fun c => hv.cont.mul ((continuous_const.sub hf).pow 2)).2, (mesh_cuts hp).sum]
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Fin.sum_univ_eq_sum_range (fun J => ∫ y in p J..p (J+1),
      v y * (sampleHeight X (p J) (p (J+1)) - ext f y)^2)]
  have h1 (J : ℕ) : Continuous fun y => (ext f y - sampleHeight X (p J) (p (J+1)))^2 :=
    (hf.sub continuous_const).pow 2
  have h2 (J : ℕ) : Continuous fun y => v y * (sampleHeight X (p J) (p (J+1)) - ext f y)^2 :=
    hv.cont.mul ((continuous_const.sub hf).pow 2)
  rw [e, leftLoss, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun J hJ => ?_ <;> have hJ := Finset.mem_range.1 hJ <;>
    have hlt := (hp.lt J (J+1) (Nat.lt_succ_self J) hJ).le
  · rw [binLossOf, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlt ((h2 J).intervalIntegrable _ _)
      (((h1 J).const_mul _).intervalIntegrable _ _) fun y hy => ?_
    rw [sub_sq_comm]
    exact mul_le_mul_of_nonneg_right (hs J hJ y hy).1 (sq_nonneg _)
  · rw [binLossOf, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlt (((h1 J).const_mul _).intervalIntegrable _ _)
      (((h2 J).const_mul _).intervalIntegrable _ _) fun y hy => ?_
    rw [sub_sq_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs J hJ y hy).2 (sq_nonneg _)

theorem lossW_int (hv : Weight v a b) (h : H1Density f) (hn : 0 < n) {p : ℕ → ℝ} (hp : Mesh p K) :
    Integrable (fun X => lossW v f X (binsOf p K)) (sampleLaw f n) := by
  have hB := (mesh_cuts hp).free
  have h1 := (measurable_lossW hv h.dens.cont hn hB).aestronglyMeasurable (μ := sampleLaw f n)
  simp only [lossW_ext] at h1
  refine ((mean_hist h hB hn).1.const_mul b).mono' h1 (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (lossW_nonneg hv f X _)]
  have := lossW_le hv h.dens.cont X hB
  rwa [lossW_ext, histLoss_ext] at this

/-- Two sequences whose ratio is close to one have the same limit. -/
theorem same_limit {u m : ℕ → ℝ} {L : ℝ} (hm : Tendsto m atTop (𝓝 L)) (h0 : ∀ᶠ n in atTop, 0 ≤ m n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u n ≤ (1+δ) * m n ∧ m n ≤ (1+δ) * u n) :
    Tendsto u atTop (𝓝 L) := by
  have hL : 0 ≤ L := ge_of_tendsto hm h0
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := min 1 (ε/(8*(L+1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have h2 : δ * (8*(L+1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h3 : δ ≤ 1 := min_le_left _ _
  filter_upwards [h δ hδ, h0, Metric.tendsto_nhds.1 hm (min 1 (ε/2)) (by positivity)] with n h4 h5 h6
  rw [Real.dist_eq, abs_lt] at *
  have h7 : m n ≤ L + 1 := by linarith [min_le_left 1 (ε/2)]
  have h8 := min_le_right 1 (ε/2)
  have h9 : δ * m n ≤ δ * (L+1) := by gcongr
  have h10 : δ * u n ≤ δ * (2 * m n) := by
    refine mul_le_mul_of_nonneg_left (h4.1.trans ?_) hδ.le
    nlinarith
  constructor <;> nlinarith

/-- The limit of the scaled mean loss with x n^(1/3) bins placed by r. -/
def placedCostW (v f r : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in (0:ℝ)..1, v y * ((deriv f y)^2/(r y)^2))/12/x^2 + x * ∫ y in (0:ℝ)..1, v y * f y * r y

theorem placed_clip (hv : Weight v a b) (h : H1Density f) (hc : 0 < c) (hr : Placement r c)
    {p : ℕ → ℕ → ℝ} (hp : ∀ K, 0 < K → PlacedBy r (p K) K) (hx : 0 < x) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, lossW v f X (binsOf (p (K n)) (K n)) ∂sampleLaw f n) atTop (𝓝 (placedCostW v f r x)) := by
  obtain ⟨M, hM0, hM⟩ := ext_bound h
  have hb := hv.b_pos
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hKr : Tendsto (fun n => (K n:ℝ)) atTop atTop := by
    refine (hK.pos_mul_atTop hx ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have hKt : Tendsto K atTop atTop := tendsto_natCast_atTop_iff.1 hKr
  have h1 := ((biasW_limit hv h.dens hc hr hp).comp hKt).div (hK.pow 2) (by positivity)
  have h2 := hK.mul ((noiseW_limit hv h hc hr hp).comp hKt)
  have hsq {k : ℕ} (hk : 0 < k) : 0 ≤ ∑ J ∈ Finset.range k,
        v (p k J) * (cellMass f (p k) J ^ 2 / (p k (J+1) - p k J)) ∧
      ∑ J ∈ Finset.range k, v (p k J) * (cellMass f (p k) J ^ 2 / (p k (J+1) - p k J)) ≤ b*M := by
    have hm := (hp k hk).1
    have h0 : ∀ J ∈ Finset.range k, 0 ≤ cellMass f (p k) J ^ 2 / (p k (J+1) - p k J) := fun J hJ =>
      div_nonneg (sq_nonneg _)
        (sub_pos.2 (hm.lt J (J+1) (Nat.lt_succ_self J) (Finset.mem_range.1 hJ))).le
    refine ⟨Finset.sum_nonneg fun J hJ => mul_nonneg (hv.pos' _).le (h0 J hJ), ?_⟩
    refine (Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right (hv.le _) (h0 J hJ)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (square_part h hM hm).2 hb.le
  have h3 : Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (K n), v (p (K n) J) *
      (cellMass f (p (K n)) J ^ 2 / (p (K n) (J+1) - p (K n) J))) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.const_div_atTop (b*M)) ?_ ?_ <;>
      filter_upwards [hKt.eventually_gt_atTop 0] with n hn
    · exact div_nonneg (hsq hn).1 (by positivity)
    · exact div_le_div_of_nonneg_right (hsq hn).2 (by positivity)
  have h4 := (h1.add h2).sub h3
  have e : ∫ y in (0:ℝ)..1, v y * ext f y * r y = ∫ y in (0:ℝ)..1, v y * f y * r y :=
    intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le zero_le_one] at hy; simp only [ext_eq hy]
  have e' : ∫ y, v y * ((Ioc (0:ℝ) 1).indicator (deriv f) y ^ 2 / r y ^ 2) ∂unitVol =
      ∫ y in (0:ℝ)..1, v y * ((deriv f y)^2/(r y)^2) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((GridGeneral.ext_ae f).mono fun x hx => by simp only [hx.2])
  rw [sub_zero, e, e'] at h4
  have h5 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, leftLoss v f (p (K n)) (K n) X ∂sampleLaw f n) atTop (𝓝 (placedCostW v f r x)) := by
    refine h4.congr' ?_
    filter_upwards [hKt.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    have hk : (0:ℝ) < K n := by exact_mod_cast hn
    rw [(leftLoss_mean v h (hp _ hn).1 hn0).2]
    simp only [Function.comp, Pi.div_apply]
    set t := (n:ℝ)^(1/3:ℝ) with ht'
    have t0 : 0 < t := by positivity
    have e1 : (n:ℝ)^(2/3:ℝ) = t^2 := by
      rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have e2 : (n:ℝ) = t^3 := by rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    rw [e1]
    generalize (∑ J ∈ Finset.range (K n),
      v (p (K n) J) * (cellMass f (p (K n)) J ^ 2 / (p (K n) (J+1) - p (K n) J))) = A
    generalize (∑ J ∈ Finset.range (K n),
      v (p (K n) J) * (cellMass f (p (K n)) J / (p (K n) (J+1) - p (K n) J))) = B
    generalize biasW v (ext f) (p (K n)) (K n) = D
    rw [e2]
    field_simp
    ring
  refine same_limit h5 ?_ fun δ hδ => ?_
  · filter_upwards [hKt.eventually_gt_atTop 0] with n hn
    refine mul_nonneg (by positivity) (integral_nonneg fun X => Finset.sum_nonneg fun J hJ => ?_)
    have hlt := (hp _ hn).1.lt J (J+1) (Nat.lt_succ_self J) (Finset.mem_range.1 hJ)
    exact mul_nonneg (hv.pos' _).le
      (intervalIntegral.integral_nonneg hlt.le fun _ _ => sq_nonneg _)
  obtain ⟨ρ, hρ, hnear⟩ := hv.near hδ
  filter_upwards [hKt.eventually (placed_short hc hr hp hρ), hKt.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hshort hk hn
  have hm := (hp _ hk).1
  have key (X : Fin n → ℝ) := lossW_left hv h hm (X := X) fun J hJ y hy => by
    have h6 := hshort J hJ
    have hmJ := hm.win_all.mem (show J ≤ K n from hJ.le)
    have hmJ' := hm.win_all.mem (show J+1 ≤ K n from hJ)
    have h7 : y ∈ Icc (0:ℝ) 1 := ⟨hmJ.1.trans hy.1, hy.2.trans hmJ'.2⟩
    have h8 : |y - p (K n) J| ≤ ρ := by rw [abs_of_nonneg (sub_nonneg.2 hy.1)]; linarith [hy.2]
    exact ⟨hnear y h7 _ hmJ h8, hnear _ hmJ y h7 (by rwa [abs_sub_comm])⟩
  have i1 := lossW_int hv h hn hm
  have i2 := (leftLoss_mean v h hm hn).1
  have hs : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by positivity
  constructor <;> rw [mul_left_comm (1+δ), ← integral_const_mul (1+δ)] <;>
    refine mul_le_mul_of_nonneg_left ?_ hs
  · exact integral_mono i1 (i2.const_mul _) fun X => (key X).1
  · exact integral_mono i2 (i1.const_mul _) fun X => (key X).2

/-- **Bins fixed before the data, for a weighted loss.** Let f be a density in H¹[0,1], and v
continuous and positive on [0,1]. Place K bins by the density r ≥ c > 0, with K/n^(1/3) → x > 0. Then
n^(2/3) times the mean of ∫ v (H - f)² tends to ∫ v f'^2/(12 x² r²) + x ∫ v f r. -/
theorem placed_weighted (hv : ContinuousOn v (Icc 0 1)) (hpos : ∀ y ∈ Icc (0:ℝ) 1, 0 < v y)
    (h : H1Density f) (hc : 0 < c) (hr : Placement r c)
    {p : ℕ → ℕ → ℝ} (hp : ∀ K, 0 < K → PlacedBy r (p K) K) (hx : 0 < x) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, lossW v f X (binsOf (p (K n)) (K n)) ∂sampleLaw f n) atTop (𝓝 (placedCostW v f r x)) := by
  obtain ⟨a, b, hw⟩ := clipW_weight hv hpos
  have h1 := placed_clip hw h hc hr hp hx hK
  have e : placedCostW (clipW v) f r x = placedCostW v f r x := by
    unfold placedCostW
    congr 2
    · congr 1
      exact intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le zero_le_one] at hy; simp only [clipW_eq hy]
    · exact intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le zero_le_one] at hy; simp only [clipW_eq hy]
  rw [e] at h1
  refine h1.congr fun n => ?_
  simp only [lossW_congr (v' := v) fun y hy => clipW_eq hy]

end OracleCount.LossWeight
