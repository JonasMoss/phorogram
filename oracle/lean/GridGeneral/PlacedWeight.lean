module

public import GridGeneral.PlacedLimit

/-! # Placements from a weight

`mixed w ε` is the weight w ≥ 0 divided by its integral, mixed with a share ε of the uniform
density. It is a placement with lower bound ε. If weights converge in L¹, so do the placements
(`mixed_l1`). For f in H¹[0,1] the weight f^(1/3) |f'|^(2/3) is integrable (`score_placement`). It
need not be bounded or continuous. The uniform placement gives the grid 0, 1/G, …, 1
(`uniform_loss`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g w v : ℝ → ℝ} {ε : ℝ} {n G : ℕ}

/-- The normalized weight, mixed with a share ε of the uniform density. -/
def mixed (w : ℝ → ℝ) (ε x : ℝ) : ℝ := (1-ε) * (w x / ∫ t in (0:ℝ)..1, w t) + ε

theorem mixed_placement (hw : IntervalIntegrable w volume 0 1) (h0 : ∀ᵐ x ∂unitVol, 0 ≤ w x)
    (hJ : 0 < ∫ t in (0:ℝ)..1, w t) (hε : ε ≤ 1) : Placement (mixed w ε) ε := by
  have h1 : IntervalIntegrable (fun x => (1-ε) * (w x / ∫ t in (0:ℝ)..1, w t)) volume 0 1 :=
    (hw.div_const _).const_mul _
  refine ⟨h1.add intervalIntegrable_const, ?_, ?_⟩
  · filter_upwards [h0] with x hx
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 hε) (div_nonneg hx hJ.le))
  · unfold mixed
    rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div, div_self hJ.ne',
      intervalIntegral.integral_const]
    simp

/-- The placement depends continuously on the weight, in L¹. -/
theorem mixed_l1 (hw : IntervalIntegrable w volume 0 1) (hv : IntervalIntegrable v volume 0 1)
    (h0 : ∀ᵐ x ∂unitVol, 0 ≤ v x) (hJ : 0 < ∫ t in (0:ℝ)..1, w t) (hJ' : 0 < ∫ t in (0:ℝ)..1, v t)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1) : ∫ x in (0:ℝ)..1, |mixed v ε x - mixed w ε x| ≤
      2 * (∫ x in (0:ℝ)..1, |v x - w x|) / ∫ t in (0:ℝ)..1, w t := by
  set J := ∫ t in (0:ℝ)..1, w t
  set J' := ∫ t in (0:ℝ)..1, v t
  set d := ∫ x in (0:ℝ)..1, |v x - w x| with hd
  have h1 : |J' - J| ≤ d := by
    rw [← intervalIntegral.integral_sub hv hw]
    exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have i1 := ((hv.sub hw).abs).div_const J
  have i2 := hv.mul_const (|J' - J| / (J * J'))
  have h2 : ∫ x in (0:ℝ)..1, |mixed v ε x - mixed w ε x| ≤
      ∫ x in (0:ℝ)..1, (|v x - w x| / J + v x * (|J' - J| / (J * J'))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (i1.add i2).1 ?_
    have h0' : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ v x := h0
    filter_upwards [h0'] with x hx
    have e : mixed v ε x - mixed w ε x =
        (1-ε) * ((v x - w x) / J + v x * ((J - J') / (J * J'))) := by
      simp only [mixed]
      change (1-ε) * (v x / J') + ε - ((1-ε) * (w x / J) + ε) = _
      field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 hε)]
    have h3 : |(v x - w x) / J + v x * ((J - J') / (J * J'))| ≤
        |v x - w x| / J + v x * (|J' - J| / (J * J')) := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_div, abs_of_pos hJ, abs_mul, abs_of_nonneg hx, abs_div, abs_of_pos (mul_pos hJ hJ'),
        abs_sub_comm J J']
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h3
  refine h2.trans ?_
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_div,
    intervalIntegral.integral_mul_const]
  change d / J + J' * (|J' - J| / (J * J')) ≤ 2 * d / J
  have e : J' * (|J' - J| / (J * J')) = |J' - J| / J := by field_simp
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hJ.le

/-! ### The weight of the score -/

/-- f^(1/3) |f'|^(2/3). -/
def scoreWeight (f g : ℝ → ℝ) (x : ℝ) : ℝ := f x ^ (1/3:ℝ) * |g x| ^ (2/3:ℝ)

theorem scoreWeight_int (hD : Dens f g) : IntervalIntegrable (scoreWeight f g) volume 0 1 := by
  have h1 := dens_aemeas hD
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((integrable_const (μ := unitVol) (supBd g ^ (1/3:ℝ))).add
    ((dens_sq_int hD).const_mul (supBd g ^ (1/3:ℝ)))).mono'
    ((h1.snd.pow_const _).mul (h1.fst.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [unit_mem] with x hx
  have h2 : f x ^ (1/3:ℝ) ≤ supBd g ^ (1/3:ℝ) :=
    Real.rpow_le_rpow (hD.nonneg x) (dens_sup hD hx) (by norm_num)
  have h3 : |g x| ^ (2/3:ℝ) ≤ 1 + g x ^ 2 := by
    rcases le_total |g x| 1 with h | h
    · exact (Real.rpow_le_one (abs_nonneg _) h (by norm_num)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · refine (Real.rpow_le_rpow_of_exponent_le h (show (2/3:ℝ) ≤ 2 by norm_num)).trans ?_
      rw [Real.rpow_two, sq_abs]; linarith
  have h4 : 0 ≤ f x ^ (1/3:ℝ) := Real.rpow_nonneg (hD.nonneg x) _
  have h5 : 0 ≤ |g x| ^ (2/3:ℝ) := by positivity
  rw [scoreWeight, Real.norm_of_nonneg (mul_nonneg h4 h5)]
  simp only [Pi.add_apply]
  refine (mul_le_mul h2 h3 h5 (h4.trans h2)).trans_eq ?_
  ring

/-- **The knot density of the note is a placement.** The integral is positive unless f is
constant. -/
theorem score_placement (h : H1Density f)
    (hJ : 0 < ∫ x in (0:ℝ)..1, f x ^ (1/3:ℝ) * |deriv f x| ^ (2/3:ℝ)) (hε : ε ≤ 1) :
    Placement (mixed (fun x => f x ^ (1/3:ℝ) * |deriv f x| ^ (2/3:ℝ)) ε) ε := by
  refine mixed_placement ((scoreWeight_int h.dens).congr_ae ?_) ?_ hJ hε
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [scoreWeight, indicator_of_mem hx, ext_eq (Ioc_subset_Icc_self hx)]
  · filter_upwards [unit_mem] with x hx
    exact mul_nonneg (Real.rpow_nonneg (h.nonneg x hx) _) (by positivity)

/-! ### The uniform grid -/

theorem uniform_placement : Placement (fun _ => 1) 1 :=
  ⟨intervalIntegrable_const, ae_of_all _ fun _ => le_rfl, by simp⟩

theorem uniform_placed (hG : 0 < G) : placed (fun _ => 1) G = {x | OnGrid G x} := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have e (x : ℝ) : prim (fun _ => 1) x = x := by simp [prim]
  ext x
  simp only [placed, e, OnGrid, mem_ofPred_eq]
  refine ⟨fun h => h.2, fun ⟨i, hi, hx⟩ => ⟨?_, i, hi, hx⟩⟩
  rw [hx]
  exact ⟨by positivity, (div_le_one hG').2 (by exact_mod_cast hi)⟩

/-- The uniform placement gives the least loss on the grid with G cells, so `placed_critical_risk`
contains `grid_critical_risk`. -/
theorem uniform_loss (f : ℝ → ℝ) (X : Fin n → ℝ) (hG : 0 < G) :
    knotLoss f X (placed (fun _ => 1) G) = gridLoss f X G := by
  rw [uniform_placed hG]
  exact (Equiv.subtypeEquivRight fun B => mem_gridPartitions (B := B) (G := G)).iInf_congr
    (fun _ => rfl) |>.symm

end OracleCount.GridGeneral
