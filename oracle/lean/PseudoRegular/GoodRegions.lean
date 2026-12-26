module

public import PseudoRegular.PairSaving
import Mathlib.Tactic

/-! Coercivity of near-optimal charges on regions of positive density. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem charge_control {A p u W : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hu : 0 < u) (hw : 0 < W) :
    regional A p ≤ charge A p u / 2 + A / W^2 + (if u ≤ W then 2*u*p else 0) := by
  rcases lt_or_ge W u with h|h
  · have h1 := regional_le hA hp (show 0 < u/2 by positivity)
    have h2 : A / (12*(u/2)^2) ≤ A / W^2 := by
      apply div_le_div_of_nonneg_left hA (by positivity)
      nlinarith
    rw [ite_eq_right h.not_ge]
    unfold charge at *
    linarith [div_nonneg hA (by positivity : 0 ≤ 12*u^2),mul_nonneg hw.le hp]
  · have h1 := regional_le hA hp (show 0 < 2*u by positivity)
    have h2 : A / (12*(2*u)^2) ≤ A / (12*u^2) / 2 := by
      field_simp
      nlinarith
    rw [ite_eq_left h]
    unfold charge at *
    linarith [div_nonneg hA (sq_nonneg W),mul_nonneg hu.le hp]

theorem good_regions {f : ℝ → ℝ} (h : H1Density f) (hc : 0 < limitingC f) :
    ∃ L d a b : ℝ, 0 < L ∧ 0 < d ∧ 0 < a ∧ 0 < b ∧
      ∀ ε : ℝ, 0 < ε → ∃ (R S : Bins) (u : ℝ × ℝ → ℝ),
        FreePartition R ∧ S ⊆ R ∧ (∀ e ∈ R, 0 < u e) ∧
        totalCharge f R u < limitingC f + ε ∧ L ≤ ∑ e ∈ S, width e ∧
        (∀ e ∈ S, ∀ x ∈ Icc e.1 e.2, d ≤ f x) ∧
        ∀ e ∈ S, (u e)⁻¹ ∈ Icc a b := by
  classical
  obtain ⟨M,hm,hcap⟩ := density_cap h
  let C := limitingC f
  have hC : 0 < C := hc
  have ht : Tendsto (fun W : ℝ => (∫ x in (0:ℝ)..1, energy f x) / W^2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  obtain ⟨W,hw,hw'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_lt_const (show 0 < C/16 by positivity))).exists
  let d := C/(64*W)
  let v := C/(32*M)
  have hd : 0 < d := by unfold d; positivity
  have hv : 0 < v := by unfold v; positivity
  have hd' : d*(64*W) = C := div_mul_cancel₀ _ (by positivity)
  have hv' : v*(32*M) = C := div_mul_cancel₀ _ (by positivity)
  have hcont : ContinuousOn f (Icc (0:ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using h.ac.continuousOn
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) d hd
  refine ⟨C/(8*W*M),d,W⁻¹,v⁻¹,by positivity,hd,by positivity,by positivity,?_⟩
  intro ε hε
  obtain ⟨n,hmesh,hnear⟩ := ((equalRegions_fine δ hδ).and
    ((regionSum_limit h equalRegions_free equalRegions_fine).eventually_lt_const
      (show limitingC f < C + min ε (C/4) from lt_add_of_pos_right _ (by positivity)))).exists
  let R := equalRegions n
  have hr : FreePartition R := equalRegions_free n
  obtain ⟨u,hu,hcost⟩ := choose_rates h hr hnear
  let P (e : ℝ × ℝ) := (∀ x ∈ Icc e.1 e.2, d ≤ f x) ∧ v ≤ u e ∧ u e ≤ W
  let S := R.filter P
  refine ⟨R,S,u,hr,Finset.filter_subset _ _,hu,hcost.trans_le (by gcongr; exact min_le_left _ _),
    ?_,fun e he => (Finset.mem_filter.mp he).2.1,?_⟩
  case refine_2 =>
    intro e he
    obtain ⟨hr',_,hl,hh⟩ := Finset.mem_filter.mp he
    exact ⟨(inv_le_inv₀ hw (hu e hr')).mpr hh,(inv_le_inv₀ (hu e hr') hv).mpr hl⟩
  have bound (e) (he : e ∈ R) :
      (if u e ≤ W then 2*u e*cellInt f e else 0) ≤
        C/16*width e + 2*W*M*(if P e then width e else 0) := by
    obtain ⟨hl,hlen,hupper⟩ := hr.proper e he
    have hp : 0 < width e := sub_pos.mpr hlen
    have hnn : 0 ≤ 2*W*M*(if P e then width e else 0) := by split <;> positivity
    split_ifs with huW hpe
    · have h1 := mul_le_mul_of_nonneg_left (hcap R hr e he) (show 0 ≤ 2*u e by have := hu e he; positivity)
      linarith [mul_le_mul_of_nonneg_right huW (mul_pos hp hm).le,mul_pos hC hp]
    · rw [mul_zero,add_zero]
      have hmul := hu e he
      by_cases hlv : v ≤ u e
      · have hnot : ¬ ∀ x ∈ Icc e.1 e.2, d ≤ f x := fun hh => hpe ⟨hh,hlv,huW⟩
        push Not at hnot
        obtain ⟨y,hy,hy'⟩ := hnot
        have hmass : cellInt f e ≤ width e * (2*d) := by
          have h1 := intervalIntegral.integral_mono_on hlen.le (int_cell (int_density h) hr he)
            (intervalIntegrable_const (c := 2*d)) (fun x hx => by
              have hsub := Icc_subset_Icc hl hupper
              have hxy : dist x y < δ := by
                rw [Real.dist_eq,abs_lt]
                constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hmesh e he]
              have hm' := hmod x (hsub hx) y (hsub hy) hxy
              rw [Real.dist_eq,abs_lt] at hm'
              linarith)
          rwa [intervalIntegral.integral_const,smul_eq_mul] at h1
        linarith only [mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2*u e by positivity),
          mul_le_mul_of_nonneg_right huW (mul_pos hp hd).le,congrArg (fun z => z * width e) hd']
      · linarith only [mul_le_mul_of_nonneg_left (hcap R hr e he) (show 0 ≤ 2*u e by positivity),
          mul_le_mul_of_nonneg_right (le_of_not_ge hlv) (mul_pos hp hm).le,
          congrArg (fun z => z * width e) hv']
    · positivity
    · positivity
  have hs := Finset.sum_le_sum fun e (he : e ∈ R) =>
    (charge_control (cell_nonneg (g := energy f) (fun _ _ => sq_nonneg _) hr he)
      (cell_nonneg h.nonneg hr he) (hu e he) hw).trans
      (add_le_add le_rfl (bound e he))
  have hlen : ∑ e ∈ R, width e = 1 := by
    simpa [cellInt,width] using sum_cells (intervalIntegrable_const (c := (1:ℝ))) hr
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,hlen,
    ← Finset.sum_filter,sum_cells (g := energy f) h.sq hr] at hs
  have hc' : C ≤ regionSum f R := (limitingC_le h (Nat.succ_pos n)).trans
    (fixedC_le h hr (equalRegions_card n))
  have hcost' : totalCharge f R u < C + C/4 :=
    hcost.trans_le (by gcongr; exact min_le_right _ _)
  rw [div_le_iff₀ (by positivity)]
  unfold totalCharge at hcost'
  unfold regionSum at hc'
  unfold S
  linarith only [hcost',hc',hs,hw',hC]

end OracleCount.PseudoRegular
