module
public import RegularSecond.Other.Nodes

/-! # Concentration of the correction on the whole histogram menu -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Other

open Spline

variable {f f' : ℝ → ℝ} {m J n : ℕ} {F C α : ℝ}

/-- The bound for each of the nodal values of the centered correction. -/
def size (n J m : ℕ) : ℝ := (6 * log n * √(n * J^3) / m) / n

private theorem row_tail (hf : UnitH1 f f') (hF : ∀ x, f x ≤ F)
    (hn : 0 < n) (hm : 0 < m) (hJ : 0 < J) (hr : 196*J ≤ n)
    (hL : 48 * F ≤ log n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    sampleLaw f n {X | size n J m < |fluct f J m X x|} ≤ ENNReal.ofReal (2/(n:ℝ)^5) := by
  have h0 : (0:ℝ) < n := by positivity
  let g := (Ioc (0:ℝ) 1).indicator (dk J m x)
  have ge (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : g y = dk J m x y := indicator_of_mem hy _
  have gL : MemLp g 2 unitVol := by
    refine (dev_memLp hm (u := hatKernel J x) (by rw [kernel_row];exact hatSum_memLp J _)).ae_eq ?_
    filter_upwards [unit_ae] with y hy using (ge y hy).symm
  have gm : Measurable g := (dev_meas (u := hatKernel J x)
    (by rw [kernel_row];exact (hatSum_cont J _).measurable) _).indicator measurableSet_Ioc
  have gb (y : ℝ) : |g y| ≤ 7 * J^2 / m := by
    by_cases hy : y ∈ Ioc (0:ℝ) 1
    · rw [ge _ hy];exact dk_sup hJ hm hx hy
    · simp only [g,indicator_of_notMem hy,abs_zero]; positivity
  have ge1 : (∫ y, f y * g y) = ∫ y, f y * dk J m x y ∂unitVol := by
    rw [← hf.integral_law]
    change (∫ y, g y ∂obs f) = _
    rw [obs_int hf]
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with y hy
    rw [ge _ hy]
  have gv : (∫ y, f y * g y^2) ≤ F * (48 * J^3 / m^2) := by
    rw [← hf.integral_law]
    refine (obs_le hf hF (fun _ => sq_nonneg _) gL.integrable_sq).trans
      (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (dk_row hJ hm hx))
        ((hf.nonneg 0).trans (hF 0)))
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with y hy;rw [ge _ hy]
  let R := √(n * J^3)
  let θ := (m:ℝ)/R
  let r := 6 * log n * R / m
  have hR : 0 < R := by unfold R; positivity
  have he : R^2 = (n:ℝ)*J^3 := sq_sqrt (by positivity)
  have hθ : 2 * θ * (7 * J^2 / m) ≤ 1 := by
    unfold θ
    field_simp
    apply le_of_sq_le_sq _ hR.le
    rw [he]
    have h : (196:ℝ)*J ≤ n := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ J^3 by positivity)]
  have hθ' : 0 < θ := by unfold θ; positivity
  have hu := hf.sum_tail gm gb hθ'.le hθ n r
  have hP := hf.isProbability_sample n
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hu.trans ?_))
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hf.ae_mem n] with X hX e
    change size n J m < |fluct f J m X x| at e
    rw [fluct_eq hf hm hX, ← ge1, size] at e
    change r ≤ |(∑ i, g (X i)) - n * ∫ y, f y * g y|
    rw [Finset.sum_congr rfl fun i _ => ge _ (hX i)]
    rw [← div_le_div_iff_of_pos_right h0]
    rw [show ∀ y : ℝ, |y| / n = |y / n| from fun y => by rw [abs_div,abs_of_pos h0],
      sub_div,mul_div_cancel_left₀ _ h0.ne']
    exact e.le
  · have eθ : n * θ^2 * (F * (48 * J^3 / m^2)) = 48*F := by
      unfold θ; rw [div_pow,he]; field_simp
    have er : θ*r = 6*log n := by unfold θ r;field_simp
    have hu' : n * θ ^ 2 * (∫ y, f y * g y ^ 2) - θ*r ≤ -(5 * log n) := by
      linarith only [eθ,er,hL,mul_le_mul_of_nonneg_left gv
        (show (0:ℝ) ≤ n*θ^2 by positivity)]
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu') (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [exp_neg,show (5:ℝ)*log n = log ((n:ℝ)^5) by rw [log_pow];norm_num,exp_log (by positivity)]
    ring


/-- One event controls every count without restrictions on the mesh alignment. -/
theorem joint_tail (hf : UnitH1 f f') :
    ∀ᶠ n : ℕ in atTop, ∀ J : ℕ, 0 < J → 196 * J ≤ n →
      sampleLaw f n {X | ∃ m ∈ menu n, 2 * (size n J m)^2 + 24 * slopeEnergy f' * J^2 / m^4 <
        |crit J m X - splineCrit J m X|} ≤ ENNReal.ofReal (2 / (n:ℝ)^3) := by
  obtain ⟨F,_,hF⟩ := hf.bounded
  filter_upwards [eventually_ge_atTop 1,Noise.menu_facts,eventually_log_ge (48*F)]
    with n hn hmenu hL J hJ hr
  let E (p : ℕ × ℕ) := {X : Fin n → ℝ | size n J p.1 < |fluct f J p.1 X (p.2 / J)|}
  let S := (Noise.menuF n) ×ˢ (Finset.range (J+1))
  have hS : S.card ≤ n^2 := by
    rw [Finset.card_product,Finset.card_range,sq]
    exact Nat.mul_le_mul (Noise.card_menuF n) (by omega)
  have h (p) (hp : p ∈ S) : sampleLaw f n (E p) ≤ ENNReal.ofReal (2 / (n:ℝ)^5) := by
    obtain ⟨hm,hi⟩ := Finset.mem_product.mp hp
    exact row_tail hf hF hn (Noise.mem_menuF.mp hm).1.1 hJ hr hL
      (node_mem hJ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  refine (le_trans (b := sampleLaw f n (⋃ p ∈ S, E p)) (measure_mono ?_)
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h).trans ?_)))
  · rintro X ⟨m,hm,hx⟩
    by_contra bad
    have h0 := hmenu.2 m hm
    refine hx.not_ge (by_nodes hf hJ h0.1 (fun i hi => le_of_not_gt fun hc => bad ?_))
    exact mem_iUnion₂.mpr ⟨(m,i),Finset.mem_product.mpr ⟨Noise.mem_menuF.mpr ⟨h0,hm⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩,hc⟩
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hc : (S.card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hS
    calc _ ≤ (n:ℝ)^2 * (2 / (n:ℝ)^5) := by gcongr
         _ = _ := by field_simp

end OracleCount.RegularSecond.Other
