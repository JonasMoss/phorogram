module
public import Penalised.FastLocatePower
public import Penalised.FastBiasRate
import Mathlib.Tactic

/-! Derive the deterministic projection profile directly from the piecewise density hypotheses. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateProfile
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

def slope (f : ℝ → ℝ) := (Ioc (0:ℝ) 1).indicator (deriv f)

theorem interior {e : ℝ × ℝ} (he : Bias.Inside e) {x : ℝ} (hx : x ∈ Ioo e.1 e.2) :
    slope f x = deriv f x := by
  rw [slope,indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨he.1.trans_lt hx.1,hx.2.le.trans he.2.2⟩)]

theorem on_flat (P : Conditions f D S b U) {e : ℝ × ℝ} (he : e ∈ D) (hs : e ∉ S)
    {x : ℝ} (hx : x ∈ Ioo e.1 e.2) :
    HasDerivAt (ext f) 0 x ∧ slope f x = 0 := by
  have h : HasDerivAt (ext f) 0 x := by
    refine (hasDerivAt_const x (ext f x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact P.flat e he hs y (Ioo_subset_Icc_self hy) x (Ioo_subset_Icc_self hx)
  have hi := P.partition.proper e he
  have h' : HasDerivAt f 0 x := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (hi.1.trans_lt hx.1) (hx.2.trans_le hi.2.2)] with y hy
    exact (ext_eq (Ioo_subset_Icc_self hy)).symm
  exact ⟨h,(interior hi hx).trans h'.deriv⟩

theorem regular (hf : H1Density f) (P : Conditions f D S b U) (hg : 0 ≤ γ) :
    ∃ C ≥ (0:ℝ), Bias.Regular (ext f) (slope f) γ (U^γ) C := by
  obtain ⟨T,H⟩ := model hf P
  have hb := P.pos
  have hu := hb.trans_le H.ordered
  let K := T+|deriv f 1|
  have hK : ∀ x ∈ Icc (0:ℝ) 1, |slope f x| ≤ K := by
    intro x hx
    have ht := H.nn
    by_cases h : x ∈ Ioc (0:ℝ) 1
    · rw [slope,indicator_of_mem h]
      rcases hx.2.eq_or_lt with h1|h1
      · subst x; exact le_add_of_nonneg_left ht
      refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
      rw [← Real.norm_eq_abs]
      refine norm_deriv_le_of_lip' ht ?_
      filter_upwards [Ioo_mem_nhds h.1 h1] with y hy
      simpa only [Real.norm_eq_abs,ext_eq hx,ext_eq (Ioo_subset_Icc_self hy)] using
        H.lip y (Ioo_subset_Icc_self hy) x hx
    rw [slope,indicator_of_notMem h,abs_zero]
    exact add_nonneg ht (abs_nonneg _)
  let C := U^γ * (K^2/b)^((1:ℝ)/3)
  have hw (x) (hx : x ∈ Icc (0:ℝ) 1) := rpow_le_rpow (H.positive x hx).le (P.upper x hx) hg
  have bd (x) (hx : x ∈ Icc (0:ℝ) 1) : Bias.profile (ext f) (slope f) γ x ≤ C := by
    have hp := H.positive x hx
    refine mul_le_mul (hw x hx) (rpow_le_rpow (by positivity)
      (div_le_div₀ (sq_nonneg _) ?_ hb (P.lower x hx)) (by norm_num)) (by positivity)
      (by positivity)
    exact sq_le_sq.mpr ((hK _ hx).trans (le_abs_self _))
  refine ⟨C,by unfold C; positivity,H.dens.cont,H.positive,hw,bd,?_⟩
  have hm : Measurable (Bias.profile (ext f) (slope f) γ) :=
    (H.dens.cont.measurable.pow_const _).mul
      ((((measurable_deriv f).indicator measurableSet_Ioc).pow_const (2:ℕ)).div
        H.dens.cont.measurable |>.pow_const _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (C := C) (by simp)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hp := H.positive x (Ioc_subset_Icc_self hx)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Bias.profile (ext f) (slope f) γ x by
    unfold Bias.profile; positivity)]
  exact bd x (Ioc_subset_Icc_self hx)

def root := (6:ℝ)^((1:ℝ)/3)

theorem root_cube : root^3 = 6 := by
  rw [root,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]
  norm_num

theorem identity (hf : H1Density f) (P : Conditions f D S b U) (hg : 0 ≤ γ) :
    (∫ x in (0:ℝ)..1, Bias.profile (ext f) (slope f) γ x) = root*LocateLong.target f γ S := by
  obtain ⟨_,_,hr⟩ := regular hf P hg
  rw [← sum_integral_eq P.partition hr.integ,LocateLong.target,Finset.mul_sum]
  let H := fun e : ℝ × ℝ => ∫ x in e.1..e.2, Bias.profile (ext f) (slope f) γ x
  have hs : ∑ e ∈ S, H e = ∑ e ∈ D, H e := by
    apply Finset.sum_subset P.subset
    intro e he h
    have hi := P.partition.proper e he
    have eq : H e = ∫ _x in e.1..e.2, (0:ℝ) := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le hi.2.1.le]
      intro x hx
      simp [Bias.profile,(on_flat P he h hx).2]
    simp [eq]
  rw [← hs]
  apply Finset.sum_congr rfl
  intro e he
  have hi := P.partition.proper e (P.subset he)
  rw [allocationOn,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hi.2.1.le]
  intro x hx
  have hp := hr.pos x (Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self hx))
  dsimp only
  rw [Bias.profile,interior hi hx,div_rpow (sq_nonneg _) hp.le,
    div_rpow (show 0 ≤ 6*ext f x by positivity) (sq_nonneg _),mul_rpow (by norm_num) hp.le]
  have h6 : 0 < root := by unfold root; positivity
  change _ = root * (_ / (root * _ / _))
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

end OracleCount.Penalised.Extreme.Fast.LocateProfile
