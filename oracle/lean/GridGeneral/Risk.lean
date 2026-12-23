module

public import GridGeneral.Average
public import GridGeneral.GridConstant
public import GridGeneral.GridChain
public import GridGeneral.EndErr
public import Mathlib.Algebra.Order.Floor.Semifield

/-! # The risk on critical grids

Theorem A of the note: on a grid of G ~ l n^{1/3} cells the least loss has mean of order n^{-2/3}
with an explicit constant. The upper bound joins the best chains of the blocks. The lower bound
needs no rounding, since all knots lie on the mesh. Fits to a good pilot have the same risk. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n m : ℕ} {G : ℕ → ℕ} {l : ℝ}

/-! ### The scaling -/

/-- A critical grid is eventually not empty. -/
theorem crit_pos (hl : 0 < l) (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, 0 < G n := by
  filter_upwards [hG.eventually_const_lt hl] with n hg
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0, Nat.cast_zero, zero_div] at hg; exact lt_irrefl _ hg

theorem crit_atTop (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (G n:ℝ)) atTop atTop := by
  refine (hG.pos_mul_atTop hl cbrt_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact div_mul_cancel₀ _ (by positivity)

/-- The cell width 1/G is critical with δ = 1/l. -/
theorem crit_width (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ) * (1 / (G n:ℝ))^3) atTop (𝓝 ((1/l)^3)) := by
  have h := (hG.inv₀ hl.ne').pow 3
  rw [← one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [inv_div, div_pow, ← hc]; ring

/-- A critical grid has at most n cells for large n. -/
theorem crit_le (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, G n ≤ n := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hG.eventually_lt_const (lt_add_one l), h1.eventually_ge_atTop (l+1),
    eventually_gt_atTop 0] with n h2 h3 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [div_lt_iff₀ ht] at h2
  have h4 : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by rw [← Real.rpow_add hn']; norm_num
  have : (G n:ℝ) ≤ n := by nlinarith
  exact_mod_cast this

/-! ### The sum over the blocks -/

/-- The sum of the mean optima of the complete blocks. -/
def blockSum (f : ℝ → ℝ) (G m n : ℕ) : ℝ := ∑ J ∈ Finset.range (G/m),
  ∫ X, opt (cellCost f X (((J*m:ℕ):ℝ)/G) (1/G)) m ∂iidLaw (densLaw f) n

theorem blockSum_tendsto (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) (hm : 0 < m) :
    Tendsto (fun n : ℕ => blockSum f (G n) m n / (n:ℝ)^(1/3:ℝ)) atTop
      (𝓝 (∫ x in (0:ℝ)..1, modelRisk |g x| (f x) (1/l) m / (m * (1/l)))) := by
  have h0 := crit_pos hl hG
  refine (cell_average hD hm (one_div_pos.2 hl) (D := fun n => 1 / (G n:ℝ))
    (h0.mono fun n h => by positivity) (crit_width hl hG)).congr' ?_
  filter_upwards [h0] with n hn
  have hG' : (0:ℝ) < G n := by exact_mod_cast hn
  have e : ⌊1 / ((m:ℝ) * (1 / (G n:ℝ)))⌋₊ = G n / m := by
    rw [show 1 / ((m:ℝ) * (1 / (G n:ℝ))) = (G n:ℝ)/m by field_simp, Nat.floor_div_eq_div]
  have e2 (J : ℕ) : (J:ℝ) * (m * (1 / (G n:ℝ))) = ((J*m:ℕ):ℝ)/G n := by push_cast; ring
  simp only [e, e2]
  rw [Real.rpow_neg (Nat.cast_nonneg n), blockSum, inv_mul_eq_div]

/-! ### The upper bound -/

/-- The mean cost of the cells after the last complete block. -/
theorem grid_mean_le (hD : Dens f g) (hn : 0 < n) {G : ℕ} (hG : 0 < G) (hm : 0 < m) :
    n * ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n ≤ blockSum f G m n +
      (n * (m/G)^2 * (∫ x in ((G/m*m:ℕ):ℝ)/G..1, g x ^ 2) + (2 + ∫ x in (0:ℝ)..1, g x ^ 2)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hG1 : (0:ℝ) < 1/G := by positivity
  set N := G/m
  set r := G % m
  have hr : N*m + r = G := by rw [mul_comm]; exact Nat.div_add_mod G m
  have hz (k : ℕ) : (0:ℝ) ≤ (k:ℝ)/G := by positivity
  have hint (k j : ℕ) (hj : 0 < j) (h : k + j ≤ G) :
      Integrable (fun X => opt (cellCost f X ((k:ℝ)/G) (1/G)) j) (iidLaw (densLaw f) n) :=
    cellOpt_integrable hD hn hG1 (hz k) hj (pt_grid_mem hG h).2
  have hJ (J : ℕ) (h : J ∈ Finset.range N) : J*m + m ≤ G := by
    have := Nat.mul_le_mul_right m (Finset.mem_range.1 h)
    rw [Nat.succ_mul] at this; omega
  have hE : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hs := integrable_finsetSum (Finset.range N) fun J h => hint (J*m) m hm (hJ J h)
  have hrem : Integrable (fun X => opt (cellCost f X (((N*m:ℕ):ℝ)/G) (1/G)) r)
      (iidLaw (densLaw f) n) ∧ ∫ X, opt (cellCost f X (((N*m:ℕ):ℝ)/G) (1/G)) r
        ∂iidLaw (densLaw f) n ≤ n * (m/G)^2 * (∫ x in ((N*m:ℕ):ℝ)/G..1, g x ^ 2) +
          (2 + ∫ x in (0:ℝ)..1, g x ^ 2) := by
    have hle : ((N*m:ℕ):ℝ)/G ≤ 1 := (div_le_one hG').2 (by exact_mod_cast (by omega : N*m ≤ G))
    have h1 : 0 ≤ ∫ x in ((N*m:ℕ):ℝ)/G..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · simp only [h0, opt_zero, integral_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
    refine ⟨hint _ r h0 hr.le, ?_⟩
    have e : ((N*m:ℕ):ℝ)/G + r*(1/G) = 1 := by
      have : ((N*m:ℕ):ℝ) + r = G := by exact_mod_cast hr
      field_simp; exact this
    have h2 := cellOpt_mean_at hD hn h0 hG1 (hz (N*m)) e.le
    rw [e] at h2
    refine h2.trans (add_le_add ?_ ?_)
    · have : (r:ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt G hm).le
      rw [mul_one_div]; gcongr
    · have hr0 : (0:ℝ) < r := by exact_mod_cast h0
      rw [div_le_iff₀ (by positivity)]
      have h3 := dens_mass_le hD (hz (N*m)) hle le_rfl
      rwa [show 1 - ((N*m:ℕ):ℝ)/G = r*(1/G) by linarith] at h3
  rw [← integral_const_mul]
  refine (integral_mono ((integrable_gridLoss hD hn hG).const_mul _) (hs.add hrem.1)
    fun X => gridLoss_le_sum hD.cont X hG hr).trans ?_
  rw [integral_add' hs hrem.1, integral_finsetSum _ fun J h => hint (J*m) m hm (hJ J h)]
  exact add_le_add le_rfl hrem.2

/-- The cells after the last complete block do not matter. -/
theorem rest_tendsto (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) (hm : 0 < m) (c : ℝ) :
    Tendsto (fun n : ℕ => (n * (m/G n)^2 * (∫ x in ((G n/m*m:ℕ):ℝ)/G n..1, g x ^ 2) + c) /
      (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  have h0 := crit_pos hl hG
  have hG1 := crit_atTop hl hG
  have h1 : Tendsto (fun n : ℕ => ((G n/m*m:ℕ):ℝ)/G n) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 - (m:ℝ)/G n) atTop (𝓝 1) := by
      simpa using (hG1.const_div_atTop (m:ℝ)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [h0] with n hn
    · have hG' : (0:ℝ) < G n := by exact_mod_cast hn
      rw [sub_le_iff_le_add, ← add_div, one_le_div hG']
      have := Nat.lt_div_mul_add hm (a := G n)
      exact_mod_cast this.le
    · have hG' : (0:ℝ) < G n := by exact_mod_cast hn
      exact (div_le_one hG').2 (by exact_mod_cast Nat.div_mul_le_self _ _)
  have h2 : Tendsto (fun n : ℕ => ∫ x in ((G n/m*m:ℕ):ℝ)/G n..1, g x ^ 2) atTop (𝓝 0) := by
    have c1 : Continuous fun y => ∫ x in (0:ℝ)..y, g x ^ 2 :=
      intervalIntegral.continuous_primitive (fun a b => hD.sq a b) 0
    have := ((c1.tendsto 1).comp h1).const_sub (∫ x in (0:ℝ)..1, g x ^ 2)
    rw [sub_self] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    exact intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _)
  have h3 := (((hG.inv₀ hl.ne').pow 2).const_mul ((m:ℝ)^2)).mul h2
  have h4 := h3.add (cbrt_tendsto.const_div_atTop c)
  rw [mul_zero, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  have hc : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [inv_div, add_div]
  congr 1
  nth_rw 2 [hc]
  field_simp

/-! ### The lower bound -/

theorem grid_mean_ge (hD : Dens f g) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n m G : ℕ, 0 < m → 0 < G → G ≤ n →
    blockSum f G m n - K * G / √m ≤ n * ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n := by
  obtain ⟨K, hK⟩ := endErr_mean_at hD
  refine ⟨|K|, abs_nonneg _, fun n m G hm hG hGn => ?_⟩
  have hG1 : (0:ℝ) < 1/G := by positivity
  have hn := hG.trans_le hGn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs := Real.sqrt_pos.2 hm'
  have hJ (J : ℕ) (h : J ∈ Finset.range (G/m)) : J*m + m ≤ G := by
    have := (Nat.mul_le_mul_right m (Finset.mem_range.1 h)).trans (Nat.div_mul_le_self G m)
    rwa [Nat.succ_mul] at this
  have h1 (J : ℕ) (h : J ∈ Finset.range (G/m)) :=
    cellOpt_integrable hD hn hG1 (z := ((J*m:ℕ):ℝ)/G) (by positivity) hm
      (pt_grid_mem hG (hJ J h)).2
  have h2 (J : ℕ) (h : J ∈ Finset.range (G/m)) := hK n m G (J*m) hm hG hGn (hJ J h)
  have i1 := integrable_finsetSum _ h1
  have i2 := integrable_finsetSum _ fun J h => (h2 J h).1
  have i3 := (integrable_gridLoss hD hn hG).const_mul (n:ℝ)
  have h3 := integral_mono i1 (i3.add i2) fun X =>
    sum_le_gridLoss hD X hG hm (Nat.div_mul_le_self G m)
  rw [integral_add' i3 i2, integral_finsetSum _ h1, integral_finsetSum _ fun J h => (h2 J h).1,
    integral_const_mul] at h3
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J h => (h2 J h).2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) hs.le)
  rw [Finset.card_range, nsmul_eq_mul] at h4
  have h5 : ((G/m:ℕ):ℝ) * (|K| * √m) ≤ |K| * G / √m := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := G) (n := m))
      (by positivity : 0 ≤ |K| * √m)
    refine this.trans_eq ?_
    rw [div_mul_eq_mul_div, div_eq_div_iff hm'.ne' hs.ne']
    calc (G:ℝ) * (|K| * √m) * √m = |K| * G * (√m * √m) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hm'.le]
  change blockSum f G m n ≤ _ at h3
  linarith

/-! ### Theorem A -/

/-- The limit for a density on the line. -/
theorem dens_grid_risk (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |g x| (f x) (1/l))) := by
  have hl' := one_div_pos.2 hl
  have hlim := gridC_integral hD hl'
  have h0 := crit_pos hl hG
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨K, hK0, hK⟩ := grid_mean_ge hD
    have hs : Tendsto (fun m : ℕ => K * l / √m) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    obtain ⟨m, h1, hm⟩ := ((hs.eventually_lt_const (sub_pos.2 ha)).and
      (eventually_gt_atTop 0)).exists
    have h2 := gridC_integral_le hD hl' hm
    have h3 := (blockSum_tendsto hD hl hG hm).sub ((hG.const_mul K).div_const √m)
    filter_upwards [h3.eventually_const_lt (show a < _ by linarith), h0, crit_le hG] with n h4 hg hn
    rw [scaled_eq (hg.trans_le hn)]
    refine h4.trans_le ((div_le_div_of_nonneg_right (hK n m (G n) hm hg hn)
      (by positivity)).trans_eq' ?_)
    ring
  · obtain ⟨m, h1, hm⟩ := ((hlim.eventually_lt_const ha).and (eventually_gt_atTop 0)).exists
    have h2 := (blockSum_tendsto hD hl hG hm).add
      (rest_tendsto hD hl hG hm (2 + ∫ x in (0:ℝ)..1, g x ^ 2))
    rw [add_zero] at h2
    filter_upwards [h2.eventually_lt_const h1, h0, eventually_gt_atTop 0] with n h3 hg hn
    rw [scaled_eq hn]
    refine lt_of_le_of_lt ?_ h3
    rw [← add_div]
    exact div_le_div_of_nonneg_right (grid_mean_le hD hn hg hm) (by positivity)

/-- **Theorem A.** The risk of the best histogram on a critical grid. -/
theorem grid_critical_risk (h : H1Density f) {G : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1/l))) := by
  have h1 := dens_grid_risk h.dens hl hG
  have h2 : ∫ x in (0:ℝ)..1, gridC |(Ioc (0:ℝ) 1).indicator (deriv f) x| (ext f x) (1/l) =
      ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1/l) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [indicator_of_mem hx, ext_eq (Ioc_subset_Icc_self hx)]
  simpa only [h2, h.law_ext, gridLoss_ext] using h1

/-! ### Fits to a pilot -/

/-- A near fit to q on the grid is almost as close to f as the best histogram on the grid. -/
theorem grid_attain {X : Fin n → ℝ} {q : ℝ → ℝ} {B : Bins} {G : ℕ} {τ : ℝ} (h0 : 0 ≤ τ)
    (hB : PartitionOn (OnGrid G) B) (h : histLoss q X B ≤ gridLoss q X G + τ)
    (hf : MemLp f 2 unitVol) (hq : MemLp q 2 unitVol) :
    √(histLoss f X B) ≤ √(gridLoss f X G) + 2 * √(2 * sqDist q f + τ / 2) := by
  have hne : (gridPartitions G).Nonempty := ⟨B, mem_gridPartitions.mpr hB⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image (gridPartitions G) (histLoss f X) hne
  have : Nonempty ↥(gridPartitions G) := ⟨⟨C, hC⟩⟩
  have h1 : histLoss f X C ≤ gridLoss f X G := le_ciInf fun D => hmin D.1 D.2
  have h2 : √(histLoss q X B) ≤ √(histLoss q X C) + √τ := by
    refine (Real.sqrt_le_sqrt (h.trans (add_le_add (gridLoss_le q X
      (mem_gridPartitions.mp hC)) le_rfl))).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith [Real.sq_sqrt (histLoss_nonneg q X C), Real.sq_sqrt h0,
      mul_nonneg (Real.sqrt_nonneg (histLoss q X C)) (Real.sqrt_nonneg τ)]
  have h3 : √(sqDist q f) + √τ / 2 ≤ √(2 * sqDist q f + τ / 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (√(sqDist q f) - √τ / 2), Real.sq_sqrt (sqDist_nonneg q f),
      Real.sq_sqrt h0]
  have h4 := sqrt_sqDist_tri (histogram_memLp X B) hq hf
  have h5 := sqrt_sqDist_tri (histogram_memLp X C) hf hq
  rw [sqDist_comm f q] at h5
  simp only [← histLoss_eq_sqDist] at h4 h5
  linarith [Real.sqrt_le_sqrt h1]

/-- **Corollary A''.** Near fits to an accurate pilot have the risk of the best grid histogram. -/
theorem grid_pilot_risk (h : H1Density f) {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hq : PilotRisk f q)
    {G : ℕ → ℕ} (hG0 : ∀ n, 0 < G n) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ n X, PartitionOn (OnGrid (G n)) (B n X) ∧
      histLoss (q n X) X (B n X) ≤ gridLoss (q n X) X (G n) + τ n)
    (hm : ∀ n, AEStronglyMeasurable (fun X => histLoss f X (B n X)) (sampleLaw f n)) {R : ℝ}
    (hR : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n)
      atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n)
      atTop (𝓝 R) := by
  have hgap (η : ℝ) (hη : 0 < η) (n : ℕ) (X : Fin n → ℝ) : histLoss f X (B n X) ≤
      (1 + 2*η) * gridLoss f X (G n) + (2/η+4) * (2 * sqDist (q n X) f + τ n / 2) := by
    have := gap_le (histLoss_nonneg _ _ _) (gridLoss_nonneg f X (G n))
      (by have := sqDist_nonneg (q n X) f; have := h0 n; positivity) hη
      (grid_attain (h0 n) (hB n X).1 (hB n X).2 (h1_memLp h) ((hq.l2 n).memLp X))
    linarith
  have hP (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := sampleLaw_prob h n
  have hi (n : ℕ) (h1 : Integrable (fun X => sqDist (q n X) f) (sampleLaw f n)) :
      Integrable (fun X => 2 * sqDist (q n X) f + τ n / 2) (sampleLaw f n) :=
    (h1.const_mul 2).add (integrable_const _)
  have hint : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) := by
    filter_upwards [hq.int, eventually_gt_atTop 0] with n h1 hn
    refine (((h1_integrable_gridLoss h hn (hG0 n)).const_mul (1+2*1)).add
      ((hi n h1).const_mul (2/1+4))).mono' (hm n) (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
    exact hgap 1 one_pos n X
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hR.eventually_const_lt ha, hint, eventually_gt_atTop 0] with n h1 h2 hn
    exact h1.trans_le (mul_le_mul_of_nonneg_left (integral_mono
      (h1_integrable_gridLoss h hn (hG0 n)) h2 fun X => gridLoss_le f X (hB n X).1) (by positivity))
  · have hc : Tendsto (fun η : ℝ => (1+2*η)*R) (𝓝[>] 0) (𝓝 R) := by
      have : Tendsto (fun η : ℝ => (1+2*η)*R) (𝓝 0) (𝓝 ((1+2*0)*R)) :=
        Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨η, he, hη⟩ := ((hc.eventually_lt_const ha).and self_mem_nhdsWithin).exists
    have hη0 : 0 < η := hη
    have hlim := (hR.const_mul (1+2*η)).add
      (((hq.lim.const_mul 2).add (hτ.div_const 2)).const_mul (2/η+4))
    simp only [mul_zero, zero_div, add_zero] at hlim
    filter_upwards [hlim.eventually_lt_const he, hint, hq.int, eventually_gt_atTop 0]
      with n h1 h2 h3 hn
    have h4 := h1_integrable_gridLoss h hn (hG0 n)
    have h5 : ∫ X, histLoss f X (B n X) ∂sampleLaw f n ≤
        (1+2*η) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n +
          (2/η+4) * (2 * ∫ X, sqDist (q n X) f ∂sampleLaw f n + τ n / 2) := by
      have e : ∫ X, (2 * sqDist (q n X) f + τ n / 2) ∂sampleLaw f n =
          2 * ∫ X, sqDist (q n X) f ∂sampleLaw f n + τ n / 2 := by
        rw [integral_add (h3.const_mul 2) (integrable_const _), integral_const_mul]; simp
      rw [← e, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (h4.const_mul _) ((hi n h3).const_mul _)]
      exact integral_mono h2 ((h4.const_mul _).add ((hi n h3).const_mul _)) (hgap η hη0 n)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
    refine lt_of_le_of_lt (h6.trans_eq ?_) h1
    ring

end OracleCount.GridGeneral
