import FixedPlaces.Placed
import FewKnots.Steps

/-! # The best number of bins and the best places

For a density r of bins write A = ∫ f'^2/r² and N = ∫ f r. With the best number of bins the scaled
mean loss tends to r_* (A N²)^(1/3) (`best_number`). Every density of bins costs at least
r_* ∫ (f|f'|)^(2/3), with equality exactly when f'^2 = 6 f (x r)³ (`placedCost_ge`, `placedCost_eq_iff`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FixedPlaces
open GeneralPilot SharpRisk GridGeneral FewKnots BinNumber Information
variable {f r : ℝ → ℝ} {c x : ℝ}

/-- When the classical inequality is an equality. -/
theorem classical_eq {a b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    a^2/12*t^2 + b/t = target a b ↔ a^2*t^3 = 6*b := by
  have h6 : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  have hpow : ((b * |a|)^(2/3:ℝ))^3 = b^2*a^2 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b*|a|)]
    norm_num [mul_pow]
  have hT : 0 ≤ target a b := by unfold target classicalK; positivity
  have he : target a b ^ 3 = 27/4 * (a^2/12*t^2) * (b/t)^2 := by
    rw [target, classicalK, mul_pow, div_pow, mul_pow, h6, hpow]
    field_simp; ring
  rw [← pow_left_inj₀ (by positivity) hT three_ne_zero, he]
  have hx : 0 ≤ a^2/12*t^2 := by positivity
  have hy : 0 ≤ b/t := by positivity
  have e : a^2*t^3 = 6*b ↔ 2*(a^2/12*t^2) = b/t := by
    rw [eq_div_iff ht.ne']; constructor <;> intro h <;> linarith
  rw [e]
  generalize a^2/12*t^2 = u at *
  generalize b/t = v at *
  have key : (u+v)^3 - 27/4*u*v^2 = (2*u-v)^2*(u+4*v)/4 := by ring
  constructor
  · intro h
    have h1 : (2*u-v)^2*(u+4*v) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith [pow_eq_zero_iff two_ne_zero |>.1 h2]
    · linarith
  · intro h; rw [show v = 2*u by linarith]; ring

/-! ### No density of bins beats the classical value -/

/-- The cost at a point. -/
def pointCost (f r : ℝ → ℝ) (x y : ℝ) : ℝ := (deriv f y)^2/12*(1/(x*r y))^2 + f y/(1/(x*r y))

theorem mass_int (h : H1Density f) (hr : Placement r c) : Integrable (fun y => f y * r y) unitVol := by
  have h1 : IntervalIntegrable (fun y => ext f y * r y) volume 0 1 :=
    hr.int.continuousOn_mul h.dens.cont.continuousOn
  exact h1.1.congr ((GridGeneral.ext_ae f).mono fun y hy => by simp only [hy.1])

theorem pointCost_eq (y : ℝ) : pointCost f r x y =
    (deriv f y ^ 2 / r y ^ 2) * (1/12/x^2) + x*(f y * r y) := by
  unfold pointCost
  rw [div_div_eq_mul_div, div_one]
  simp only [div_eq_mul_inv, mul_inv, one_mul, mul_pow, inv_pow]; ring

theorem pointCost_int (h : H1Density f) (hc : 0 < c) (hr : Placement r c) :
    Integrable (pointCost f r x) unitVol := by
  simp_rw [funext pointCost_eq]
  exact ((ratio_int h hc hr).mul_const _).add ((mass_int h hr).const_mul _)

theorem placedCost_integral (h : H1Density f) (hc : 0 < c) (hr : Placement r c) :
    placedCost f r x = ∫ y, pointCost f r x y ∂unitVol := by
  simp_rw [pointCost_eq]
  rw [integral_add ((ratio_int h hc hr).mul_const _) ((mass_int h hr).const_mul _),
    integral_mul_const, integral_const_mul, placedCost, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, unitVol]
  ring

theorem baseline_integral (f : ℝ → ℝ) : baseline f = ∫ y, target (deriv f y) (f y) ∂unitVol := by
  unfold baseline J target
  rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one, unitVol]

theorem target_int (h : H1Density f) : Integrable (fun y => target (deriv f y) (f y)) unitVol :=
  (ScoreWeight.freeW_int h).const_mul _

theorem point_ge (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x) :
    ∀ᵐ y ∂unitVol, target (deriv f y) (f y) ≤ pointCost f r x y := by
  filter_upwards [hr.low, ScoreWeight.h1_ae h] with y h1 h2
  have := hc.trans_le h1
  exact classical_min h2.1 (by positivity)

/-- **No density of bins beats the best fixed partitions.** -/
theorem placedCost_ge (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x) :
    baseline f ≤ placedCost f r x := by
  rw [baseline_integral, placedCost_integral h hc hr]
  exact integral_mono_ae (target_int h) (pointCost_int h hc hr) (point_ge h hc hr hx)

/-- **Only one density of bins is best.** -/
theorem placedCost_eq_iff (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x) :
    placedCost f r x = baseline f ↔ ∀ᵐ y ∂unitVol, (deriv f y)^2 = 6 * f y * (x * r y)^3 := by
  rw [baseline_integral, placedCost_integral h hc hr, eq_comm,
    integral_eq_iff_of_ae_le (target_int h) (pointCost_int h hc hr) (point_ge h hc hr hx)]
  refine eventually_congr ?_
  filter_upwards [hr.low, ScoreWeight.h1_ae h] with y h1 h2
  have h3 : 0 < x * r y := mul_pos hx (hc.trans_le h1)
  rw [eq_comm, pointCost, classical_eq h2.1 (one_div_pos.2 h3), one_div, inv_pow, ← div_eq_mul_inv,
    div_eq_iff (by positivity)]

/-! ### The best number of bins -/

/-- The value with the best number of bins: r_* (A N²)^(1/3). -/
def numberCost (f r : ℝ → ℝ) : ℝ := classicalK *
  ((∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2) * (∫ y in (0:ℝ)..1, f y * r y)^2)^(1/3:ℝ)

theorem ratio_nonneg (f r : ℝ → ℝ) : 0 ≤ ∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2 :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun y => by positivity

theorem mass_pos (h : H1Density f) (hc : 0 < c) (hr : Placement r c) :
    0 < ∫ y in (0:ℝ)..1, f y * r y := by
  have hf1 : ∫ y, f y ∂unitVol = 1 := by
    rw [← h.dens.mass, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae ((GridGeneral.ext_ae f).mono fun y hy => hy.1.symm)
  have hfi : Integrable f unitVol := (h.dens.cont.intervalIntegrable 0 1).1.congr
    ((GridGeneral.ext_ae f).mono fun y hy => hy.1)
  have h1 : ∫ y, c * f y ∂unitVol ≤ ∫ y, f y * r y ∂unitVol := by
    refine integral_mono_ae (hfi.const_mul _) (mass_int h hr) ?_
    filter_upwards [hr.low, ScoreWeight.h1_ae h] with y h1 h2
    nlinarith [h2.1]
  rw [integral_const_mul, hf1, mul_one] at h1
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact hc.trans_le h1

theorem numberCost_target (h : H1Density f) (hc : 0 < c) (hr : Placement r c) : numberCost f r =
    target (√(∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2)) (∫ y in (0:ℝ)..1, f y * r y) := by
  have hA := ratio_nonneg f r
  have hN := mass_pos h hc hr
  unfold numberCost target
  set A := ∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2
  set N := ∫ y in (0:ℝ)..1, f y * r y
  congr 1
  rw [abs_of_nonneg (Real.sqrt_nonneg _), show (2/3:ℝ) = (2:ℕ)*(1/3) by norm_num,
    Real.rpow_mul (by positivity), Real.rpow_natCast, mul_pow, Real.sq_sqrt hA, mul_comm]

theorem placedCost_target (hx : 0 < x) : placedCost f r x =
    (√(∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2))^2/12*(1/x)^2 +
      (∫ y in (0:ℝ)..1, f y * r y)/(1/x) := by
  rw [Real.sq_sqrt (ratio_nonneg f r), placedCost]; field_simp

theorem numberCost_le (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x) :
    numberCost f r ≤ placedCost f r x := by
  rw [numberCost_target h hc hr, placedCost_target hx]
  exact classical_min (mass_pos h hc hr).le (by positivity)

/-- The value is attained at x³ = A/(6N). -/
theorem numberCost_eq_iff (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x) :
    placedCost f r x = numberCost f r ↔
      ∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2 = 6 * (∫ y in (0:ℝ)..1, f y * r y) * x^3 := by
  rw [numberCost_target h hc hr, placedCost_target hx,
    classical_eq (mass_pos h hc hr).le (by positivity), Real.sq_sqrt (ratio_nonneg f r),
    one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity)]

/-- Some number of bins comes close to the value. -/
theorem exists_number (h : H1Density f) (hc : 0 < c) (hr : Placement r c) {ε : ℝ} (hε : 0 < ε) :
    ∃ x > 0, placedCost f r x < numberCost f r + ε := by
  have hN := mass_pos h hc hr
  rcases (ratio_nonneg f r).eq_or_lt with hA | hA
  · refine ⟨ε/2/(∫ y in (0:ℝ)..1, f y * r y), by positivity, ?_⟩
    have h0 : numberCost f r = 0 := by simp [numberCost, ← hA]
    rw [placedCost, ← hA, h0, div_mul_cancel₀ _ hN.ne']; simp [hε]
  · set x := ((∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2)/(6*∫ y in (0:ℝ)..1, f y * r y))^(1/3:ℝ) with hx
    have hx0 : 0 < x := by positivity
    have hx3 : x^3 = (∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2)/(6*∫ y in (0:ℝ)..1, f y * r y) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    refine ⟨x, hx0, ?_⟩
    rw [(numberCost_eq_iff h hc hr hx0).2 (by rw [hx3]; field_simp)]
    linarith

/-- The mean loss of K bins with points p. -/
def placedRisk (f : ℝ → ℝ) (p : ℕ → ℕ → ℝ) (n K : ℕ) : ℝ :=
  ∫ X, histLoss f X (binsOf (p K) K) ∂sampleLaw f n

theorem placedRisk_nonneg (f : ℝ → ℝ) (p : ℕ → ℕ → ℝ) (n K : ℕ) : 0 ≤ placedRisk f p n K :=
  integral_nonneg fun X => histLoss_nonneg f X _

/-- The least mean loss over the number of bins. -/
def bestPlaced (f : ℝ → ℝ) (p : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨅ K : {K : ℕ // 0 < K}, placedRisk f p n K

theorem slope_pos (h : H1Density f) (hA : 0 < ∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2) :
    0 < slopeI f := by
  refine (slopeI_nonneg f).lt_of_ne fun h0 => hA.ne' ?_
  rw [slopeI_eq] at h0
  have h1 := (integral_eq_zero_iff_of_nonneg (fun y => by positivity) (slope_int h)).1 h0.symm
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_eq_zero_of_ae (μ := unitVol) (h1.mono fun y hy => ?_)
  have h2 : |deriv f y|^(2/3:ℝ) = 0 := hy
  have h3 : deriv f y = 0 := by
    by_contra h4
    have : 0 < |deriv f y|^(2/3:ℝ) := by positivity
    linarith
  simp [h3]

/-- The lower bound, for all numbers of bins at once. -/
theorem number_lower (h : H1Density f) (hc : 0 < c) (hr : Placement r c) {p : ℕ → ℕ → ℝ}
    (hp : ∀ K, 0 < K → PlacedBy r (p K) K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K, 0 < K → numberCost f r - ε ≤ (n:ℝ)^(2/3:ℝ) * placedRisk f p n K := by
  have hN := mass_pos h hc hr
  rcases (ratio_nonneg f r).eq_or_lt with hA | hA
  · refine Eventually.of_forall fun n K _ => ?_
    have h0 : numberCost f r = 0 := by simp [numberCost, ← hA]
    have := mul_nonneg (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity) (placedRisk_nonneg f p n K)
    linarith
  obtain ⟨M, hM0, hM⟩ := ext_bound h
  obtain ⟨η, hη, hrob⟩ := robust_min (Real.sqrt_pos.2 hA).ne' hN (half_pos hε)
  rw [← numberCost_target h hc hr, Real.sq_sqrt hA.le] at hrob
  have b1 := (menu_bias_limit h hc hr hp).eventually (lt_mem_nhds (sub_lt_self _ hη))
  have b2 := (noise_limit h hc hr hp).eventually (lt_mem_nhds (sub_lt_self _ hη))
  have e : ∫ y in (0:ℝ)..1, ext f y * r y = ∫ y in (0:ℝ)..1, f y * r y :=
    intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le zero_le_one] at hy; simp only [ext_eq hy]
  rw [e] at b2
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (b1.and b2)
  have hI := slope_pos h hA
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 (best_steps_lower h (ε := (slopeI f)^3/24) (by positivity))
  set m := max (max k0 k1) 1
  have hm : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set β := ((slopeI f)^3/12 - (slopeI f)^3/24)/(m:ℝ)^2
  have hβ : 0 < β := div_pos (by have := pow_pos hI 3; linarith) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht2.eventually_ge_atTop (numberCost f r/β),
    ht.eventually_ge_atTop (2*M/ε)] with n hn h1 h2 K hK
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hms := (hp K hK).1
  rcases lt_or_ge K m with hKm | hKm
  · have h3 : β ≤ placedRisk f p n K := by
      have hP := (mesh_cuts hms).free
      have hcard : (binsOf (p K) K).card ≤ m := by
        refine (Finset.card_image_le.trans_eq ?_).trans hKm.le
        simp
      have := sampleLaw_prob h n
      have h4 := integral_mono (integrable_const _) (mean_hist h hP hn).1 fun X =>
        (hk1 m ((le_max_right _ _).trans (le_max_left _ _)) _ hP hcard).trans (stepBias_le h X hP)
      rwa [integral_const, probReal_univ, one_smul] at h4
    rw [div_le_iff₀ hβ] at h1
    have : (n:ℝ)^(2/3:ℝ)*β ≤ (n:ℝ)^(2/3:ℝ) * placedRisk f p n K := by gcongr
    linarith
  · obtain ⟨h3, h4⟩ := hk0 K (((le_max_left _ _).trans (le_max_left _ _)).trans hKm)
    have h5 := (square_part h hM hms).2
    rw [placedRisk, mean_mesh h hms hn]
    set S := ∑ J ∈ Finset.range K, cellMass f (p K) J ^ 2 / (p K (J+1) - p K J)
    set B := ∑ J ∈ Finset.range K, cellMass f (p K) J / (p K (J+1) - p K J)
    set t := (n:ℝ)^(1/3:ℝ) with ht'
    have t0 : 0 < t := by positivity
    have e1 : (n:ℝ)^(2/3:ℝ) = t^2 := by
      rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have e2 : (n:ℝ) = t^3 := by rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have h6 := hrob (t/K) (by positivity)
    rw [e1, e2]
    have h7 : ((∫ y in (0:ℝ)..1, (deriv f y)^2/(r y)^2)/12 - η)*(t/K)^2 ≤ t^2*cellBias f (p K) K := by
      calc _ ≤ ((K:ℝ)^2*cellBias f (p K) K)*(t/K)^2 := by gcongr
        _ = _ := by field_simp
    have h8 : ((∫ y in (0:ℝ)..1, f y * r y) - η)/(t/K) ≤ B/t := by
      calc _ ≤ (B/K)/(t/K) := by gcongr
        _ = _ := by field_simp
    have h9 : S/t ≤ ε/2 := by
      rw [div_le_iff₀ t0]
      rw [div_le_iff₀ hε] at h2
      linarith
    have h10 : t^2*(cellBias f (p K) K + (B - S)/t^3) = t^2*cellBias f (p K) K + B/t - S/t := by
      field_simp; ring
    rw [h10]; linarith

/-- **The best number of bins.** Place the bins by the density r ≥ c > 0 and take the best number of
them for each n. Then n^(2/3) times the mean loss tends to r_* (∫ f'^2/r²)^(1/3) (∫ f r)^(2/3). -/
theorem best_number (h : H1Density f) (hc : 0 < c) (hr : Placement r c) {p : ℕ → ℕ → ℝ}
    (hp : ∀ K, 0 < K → PlacedBy r (p K) K) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * bestPlaced f p n) atTop (𝓝 (numberCost f r)) := by
  have : Nonempty {K : ℕ // 0 < K} := ⟨⟨1, one_pos⟩⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [number_lower h hc hr hp (half_pos (sub_pos.2 ha)), eventually_gt_atTop 0] with n h1 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
    have h2 : (numberCost f r - (numberCost f r - a)/2)/(n:ℝ)^(2/3:ℝ) ≤ bestPlaced f p n :=
      le_ciInf fun K => (div_le_iff₀' hs).2 (h1 K.1 K.2)
    rw [div_le_iff₀' hs] at h2
    linarith
  · obtain ⟨x, hx, h1⟩ := exists_number h hc hr (sub_pos.2 ha)
    have hK : Tendsto (fun n : ℕ => (⌈x*(n:ℝ)^(1/3:ℝ)⌉₊:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x) :=
      (tendsto_nat_ceil_mul_div_atTop hx.le).comp
        ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [(placed_limit h hc hr hp hx hK).eventually (gt_mem_nhds (show _ < a by linarith)),
      eventually_gt_atTop 0] with n h2 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
    exact ciInf_le (f := fun K : {K : ℕ // 0 < K} => placedRisk f p n K)
      ⟨0, by rintro _ ⟨K, rfl⟩; exact placedRisk_nonneg f p n K⟩ ⟨_, Nat.ceil_pos.2 (by positivity)⟩

/-- The best fixed partitions are at least as good as any density of bins. -/
theorem baseline_le_number (h : H1Density f) (hc : 0 < c) (hr : Placement r c) :
    baseline f ≤ numberCost f r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, hx, h1⟩ := exists_number h hc hr hε
  exact (placedCost_ge h hc hr hx).trans h1.le

end OracleCount.FixedPlaces
