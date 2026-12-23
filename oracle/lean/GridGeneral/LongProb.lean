module

public import GridGeneral.LongBins

/-! # Long bins near a point are unlikely

`long_prob` puts the two cases of Step 2 together: bins of medium length are excluded on calm
samples, and very long bins by the size of the least loss. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {x a l : ℝ}

/-- Some best grid partition has a bin that reaches further than R² cells beyond a site within R
cells of i₀. -/
def LongAt (f : ℝ → ℝ) (n G R i₀ : ℕ) : Set (Fin n → ℝ) := {X | ∃ B, GridFit f X G B ∧
  ∃ e, i₀ ≤ e + R ∧ e ≤ i₀ + R ∧ ∃ i j, i < e ∧ e < j ∧ (gp G i, gp G j) ∈ B ∧
    ¬ (e ≤ i + R^2 ∧ j ≤ e + R^2)}

/-- A bin that covers [u,v] costs at least the bias of [u,v]. -/
theorem cover_cost (hf : Continuous f) {X : Fin n → ℝ} {G : ℕ} {B : Bins} (h : GridFit f X G B)
    {l r u v : ℝ} (hb : (l,r) ∈ B) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) :
    SharpRisk.bias f u v ≤ gridLoss f X G := by
  have h1 := h.1.proper _ hb
  dsimp only at h1
  have : Nonempty ↥(gridPartitions G) := ⟨⟨B, mem_gridPartitions.mpr h.1⟩⟩
  refine le_trans ?_ (le_ciInf fun C => h.2 C.1 (mem_gridPartitions.mp C.2))
  refine (bias_le_sqErr (X := X) hf h.1.free (h1.1.trans hu) huv (hv.trans h1.2.2)
    fun y hy hK => ?_).trans (sqErr_mono hf h.1.free le_rfl (h1.1.trans hu) huv (hv.trans h1.2.2)
      le_rfl)
  exact (hK.sep h.1.free _ hb (hu.trans_lt hy.1)).not_gt (hy.2.trans_le hv)

/-- A function with different values at the ends has positive bias. -/
theorem bias_pos (hf : Continuous f) {u v : ℝ} (huv : u < v) (hne : f u ≠ f v) :
    0 < SharpRisk.bias f u v := by
  unfold SharpRisk.bias
  set c := (prim f v - prim f u)/(v-u)
  refine intervalIntegral.integral_pos huv (by fun_prop) (fun _ _ => sq_nonneg _) ?_
  by_cases h : f u = c
  · exact ⟨v, right_mem_Icc.2 huv.le, by
      have : f v - c ≠ 0 := fun h' => hne (h.trans (sub_eq_zero.1 h').symm)
      positivity⟩
  · exact ⟨u, left_mem_Icc.2 huv.le, by
      have : f u - c ≠ 0 := sub_ne_zero.2 h
      positivity⟩

/-- The least loss on a critical grid tends to zero in mean. -/
theorem gridLoss_tendsto (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => ∫ X, gridLoss f X (G n) ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ((dens_grid_risk hD hl hG).div_atTop h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The index of x on the grid. -/
theorem site_near {G : ℕ} (hG : 0 < G) (hx : 0 ≤ x) :
    gp G ⌊(G:ℝ)*x⌋₊ ≤ x ∧ x < gp G ⌊(G:ℝ)*x⌋₊ + 1/G := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 := Nat.floor_le (mul_nonneg hG'.le hx)
  have h2 := Nat.lt_floor_add_one ((G:ℝ)*x)
  unfold gp
  rw [← add_div, div_le_iff₀ hG', lt_div_iff₀ hG']
  constructor <;> linarith

/-- **Step 2 of Proposition B4.** -/
theorem long_prob (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt f a x) (ha : a ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 2 ≤ R → ∀ᶠ n : ℕ in atTop,
      (iidLaw (densLaw f) n).real (LongAt f n (G n) R ⌊(G n:ℝ)*x⌋₊) ≤ C/R := by
  have := hD.prob
  have ha' := abs_pos.2 ha
  -- a window in which f is almost linear
  obtain ⟨ρ, hρ, hρ1, hρ2, hlin⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ x ∧ 4*ρ ≤ 1 - x ∧
      ∀ y, |y-x| ≤ 2*ρ → |f y - f x - a*(y-x)| ≤ |a|/32 * |y-x| := by
    have h1 := (hasDerivAt_iff_isLittleO.1 hd).def (show 0 < |a|/32 by positivity)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 := sub_pos.2 hx.2
    have h0 := hx.1
    refine ⟨min (δ/4) (min (x/4) ((1-x)/4)), by positivity, ?_, ?_, fun y hy => ?_⟩
    · linarith [(min_le_right (δ/4) _).trans (min_le_left (x/4) ((1-x)/4))]
    · linarith [(min_le_right (δ/4) _).trans (min_le_right (x/4) ((1-x)/4))]
    · have h4 := h2 (y := y) (by
        rw [Real.dist_eq]; linarith [min_le_left (δ/4) (min (x/4) ((1-x)/4))])
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (y-x) a] using h4
  -- the costs of very long bins
  have hne (u v : ℝ) (hu : |u - x| ≤ ρ/2) (hv : |v - x| ≤ ρ/2) (huv : u + ρ/4 ≤ v) :
      f u ≠ f v := by
    intro h
    have h1 := hlin u (by linarith)
    have h2 := hlin v (by linarith)
    have h3 : a*(v-u) = (f u - f x - a*(u-x)) - (f v - f x - a*(v-x)) := by rw [h]; ring
    have h4 := abs_sub (f u - f x - a*(u-x)) (f v - f x - a*(v-x))
    rw [← h3, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v-u)] at h4
    nlinarith
  let β := min (SharpRisk.bias f (x-ρ/2) (x-ρ/4)) (SharpRisk.bias f (x+ρ/4) (x+ρ/2))
  have hβ : 0 < β := by
    refine lt_min (bias_pos hD.cont (by linarith) (hne _ _ ?_ ?_ (by linarith)))
      (bias_pos hD.cont (by linarith) (hne _ _ ?_ ?_ (by linarith))) <;>
    · rw [abs_le]; constructor <;> linarith
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hS : 0 ≤ S := by
    have : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    positivity
  refine ⟨12 * S * (l^3+1) / (|a|/16)^2 + 1, by positivity, fun R hR => ?_⟩
  have hR' : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hG3 : Tendsto (fun n : ℕ => (G n:ℝ)^3 / n) atTop (𝓝 (l^3)) := by
    refine (hG.pow 3).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_pow, ← Real.rpow_natCast ((n:ℝ)^(1/3:ℝ)), ← Real.rpow_mul hn'.le]; norm_num
  filter_upwards [eventually_gt_atTop 0, crit_pos hl hG,
    (crit_atTop hl hG).eventually_ge_atTop (4*(R+1)/ρ), hG3.eventually_le_const (lt_add_one _),
    (gridLoss_tendsto hD hl hG).eventually_le_const (show 0 < β/R by positivity)]
    with n hn hGn h1 h2 h3
  have hG' : (0:ℝ) < G n := by exact_mod_cast hGn
  rw [div_le_iff₀ hρ] at h1
  set i₀ := ⌊(G n:ℝ)*x⌋₊
  let J := ⌊ρ * G n⌋₊
  have hJ : (J:ℝ) ≤ ρ * G n := Nat.floor_le (by positivity)
  have hJ' : ρ * G n < J + 1 := Nat.lt_floor_add_one _
  have hi : (i₀:ℝ) ≤ G n * x := Nat.floor_le (mul_nonneg hG'.le hx.1.le)
  have hi' : G n * x < i₀ + 1 := Nat.lt_floor_add_one _
  have s1 : R + J ≤ i₀ := by
    have : (R:ℝ) + J ≤ i₀ := by nlinarith
    exact_mod_cast this
  have s2 : i₀ + R + J ≤ G n := by
    have : (i₀:ℝ) + R + J ≤ G n := by nlinarith
    exact_mod_cast this
  have hsub : LongAt f n (G n) R i₀ ⊆
      {X | ∃ e ∈ Finset.Icc (i₀-R) (i₀+R), ¬ Calm f X (|a|/16) (G n) J (R^2) e} ∪
        {X | β ≤ gridLoss f X (G n)} := by
    rintro X ⟨B, hB, e, e1, e2, i, j, hie, hej, hb, hlong⟩
    by_contra hX
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_not, not_le] at hX
    have hC := hX.1 e (Finset.mem_Icc.2 ⟨by omega, e2⟩)
    have e1' : (i₀:ℝ) ≤ e + R := by exact_mod_cast e1
    have e2' : (e:ℝ) ≤ i₀ + R := by exact_mod_cast e2
    have hgp : gp (G n) e * G n = e := div_mul_cancel₀ _ hG'.ne'
    -- one bin on each side of x covers a fixed interval
    have hi1 : e ≤ i + J := by
      by_contra hne
      have h4 : gp (G n) i ≤ x - ρ/2 := by
        unfold gp; rw [div_le_iff₀ hG']
        have : (i:ℝ) + J + 1 ≤ e := by exact_mod_cast (by omega : i + J + 1 ≤ e)
        nlinarith
      have h5 : x - ρ/4 ≤ gp (G n) j := by
        unfold gp; rw [le_div_iff₀ hG']
        have : (e:ℝ) + 1 ≤ j := by exact_mod_cast hej
        nlinarith
      have := cover_cost hD.cont hB hb h4 (by linarith) h5
      linarith [min_le_left (SharpRisk.bias f (x-ρ/2) (x-ρ/4))
        (SharpRisk.bias f (x+ρ/4) (x+ρ/2)), hX.2]
    have hi2 : j ≤ e + J := by
      by_contra hne
      have h4 : gp (G n) i ≤ x + ρ/4 := by
        unfold gp; rw [div_le_iff₀ hG']
        have : (i:ℝ) + 1 ≤ e := by exact_mod_cast hie
        nlinarith
      have h5 : x + ρ/2 ≤ gp (G n) j := by
        unfold gp; rw [le_div_iff₀ hG']
        have : (e:ℝ) + J + 1 ≤ j := by exact_mod_cast (by omega : e + J + 1 ≤ j)
        nlinarith
      have := cover_cost hD.cont hB hb h4 (by linarith) h5
      linarith [min_le_right (SharpRisk.bias f (x-ρ/2) (x-ρ/4))
        (SharpRisk.bias f (x+ρ/4) (x+ρ/2)), hX.2]
    refine hlong (medium_bins hD.cont hn hGn hB ha (ρ := ρ) hlin hR ?_ ?_ hC hb hie hej hi1 hi2)
    · unfold gp
      rw [show (e:ℝ)/G n - x = (e - G n * x)/G n by field_simp, abs_div, abs_of_pos hG',
        div_le_div_iff_of_pos_right hG', abs_le]
      constructor <;> linarith
    · rw [← add_div, div_le_iff₀ hG']; nlinarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have p1 := calm_prob hD hn hGn (show 0 < |a|/16 by positivity) (by omega : 1 ≤ R) s1 s2
  have p2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => gridLoss_nonneg f X (G n))
    (integrable_gridLoss hD hn hGn) β
  have p3 : (iidLaw (densLaw f) n).real {X | β ≤ gridLoss f X (G n)} ≤ 1/R := by
    have := p2.trans h3
    rw [← le_div_iff₀' hβ] at this
    refine this.trans_eq ?_
    field_simp
  have p4 : 12 * S * ((G n:ℝ)^3/n) / (|a|/16)^2 * (1/R) ≤
      12 * S * (l^3+1) / (|a|/16)^2 * (1/R) := by gcongr
  rw [add_div, div_eq_mul_one_div (12 * S * (l^3+1) / (|a|/16)^2)]
  linarith

end OracleCount.GridGeneral
