module

public import RegularSecond.Aggregate.PhaseTransfer

/-! # Curvature of the realized loss on shifted grids -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {f v f' : ℝ → ℝ} {C : ℝ}

open LineFormula

variable (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
  (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')

include hf D hv

private theorem far_bound (a : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, LowAt a f X → ∀ m ∈ menu n,
      ¬ CloseTo (LineSpline.pr v) n m →
        floorRisk (LineSpline.pr v) n + gap (LineSpline.pr v) n m / 2 ≤
          loss f (1/m) (a m) X := by
  let A := slopeEnergy (LineSpline.pr v)
  have ha : 0 < A := D.energy_pos
  obtain ⟨d,hd,_,hu⟩ := hf.bias_limit domain (by positivity : 0 < A/240)
  filter_upwards [menu_ge (by norm_num : (1/4:ℝ) < 1/3) 1,
    menu_ge (by norm_num : (0:ℝ) < 1/3) (1/d), menu_le, menu_pos,
    eventually_gt_atTop 0] with n h1 h2 h3 hp hn X hx m hm hfar
  have hm' : (0:ℝ) < m := by exact_mod_cast hp m hm
  have hl := hx m (by simpa using h1 m hm) ((h3 m hm).trans (Nat.le_self_pow two_ne_zero n))
  have hmd : 1/(m:ℝ) ≤ d := (div_le_iff₀ hm').mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hd).mp (by simpa using h2 m hm))
  have hb := (abs_le.mp (hu _ (a m) ⟨by positivity, Or.inl rfl⟩ hmd)).1
  rw [← LineSpline.sq_congr hv, ← pr_energy, div_pow, one_pow] at hb
  have hg := gap_far D.energy_pos hn hm' (not_le.mp hfar)
  have ht : 0 ≤ (m:ℝ)/n := by positivity
  unfold A at hb
  unfold gap smoothRisk at hg ⊢
  have hq : 0 ≤ slopeEnergy (LineSpline.pr v) / (m:ℝ)^2 := by
    exact div_nonneg D.energy_pos.le (sq_nonneg _)
  have hu' : slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2) =
      slopeEnergy (LineSpline.pr v) / (m:ℝ)^2 / 12 := by field_simp
  rw [hu'] at hg ⊢
  simp only [mul_one_div, div_right_comm (slopeEnergy (LineSpline.pr v)) (12:ℝ),
    div_right_comm (slopeEnergy (LineSpline.pr v)) (240:ℝ)] at hb
  linarith only [hl,hb,hg,ht,hq]

include hs

private theorem near_risk :
    ∀ᶠ n : ℕ in atTop, ∀ m, CloseTo (LineSpline.pr v) n m → ∀ b : ℝ,
      |risk f n (1/m) b - smoothRisk (LineSpline.pr v) n m| ≤ lineScale f v n := by
  obtain ⟨W,_,hw⟩ := hf.risk_half domain hs
  filter_upwards [hw, hf.err_small domain W one_pos, eventually_gt_atTop 0]
    with n h1 h2 hn m hm b
  have hp : (0:ℝ) < m := by exact_mod_cast CloseTo.pos D.energy_pos hn hm
  have h3 := h1 (1/m) b ⟨by positivity,Or.inl rfl⟩
  rw [one_div_one_div] at h3
  rw [CloseTo,pr_count,LineSpline.count_congr hv] at hm
  have he : smooth (lineCount f' n) n m = smoothRisk (LineSpline.pr v) n m := by
    rw [smooth, smoothRisk, hf.count_cube domain, pr_energy, LineSpline.sq_congr hv]
    congr 1
    field_simp
    ring
  rw [he] at h3
  rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv]
  rw [one_mul] at h2
  exact (h3 hm).trans h2

omit hs in
private theorem near_deviation (a : ℕ → ℝ) :
    ∃ B > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n
      {X | ¬ ∀ m, CloseTo (LineSpline.pr v) n m →
        risk f n (1/m) (a m) - loss f (1/m) (a m) X ≤ B * lineScale f v n} ≤
          ENNReal.ofReal (K/n) := by
  obtain ⟨B,hb,K,hk,h⟩ := hf.menu_crude_at domain a
  refine ⟨B,hb,K,hk,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn h0
  apply le_trans _ hn
  apply measure_mono
  intro X hx
  by_contra hbad
  apply hx
  intro m hm
  have hp := CloseTo.pos D.energy_pos h0 hm
  obtain ⟨h1,h2⟩ := abs_le.mp (show |(m:ℝ)-bestCount (LineSpline.pr v) n| ≤ _ from hm)
  rw [pr_count, LineSpline.count_congr hv] at h1 h2
  rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv]
  by_contra! hlt
  exact hbad ⟨m,hp,by linarith,by linarith,hlt⟩

private theorem lower_menu (a : ℕ → ℝ) :
    ∃ B > (0:ℝ), ∃ Z, Remainder f Z ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∀ m ∈ menu n,
      floorRisk (LineSpline.pr v) n + gap (LineSpline.pr v) n m / 2 ≤
        loss f (1/m) (a m) X + B * lineScale f v n + Z ⟨n,X⟩ := by
  obtain ⟨B,hb,K,hk,h⟩ := near_deviation hf D hv a
  obtain ⟨Y,hy,hY⟩ := rare D.weak.isProbability_sample (fun d => ¬ LowAt a f d.X)
    zero_le_one (low_rare_at a D)
  let Good := fun d : Draw => ∀ m, CloseTo (LineSpline.pr v) d.n m →
    risk f d.n (1/m) (a m) - loss f (1/m) (a m) d.X ≤ B * lineScale f v d.n
  obtain ⟨W,hw,hW⟩ := rare D.weak.isProbability_sample (fun d => ¬ Good d) hk.le h
  have ha := D.energy_pos
  let L := 1 + slopeEnergy (LineSpline.pr v)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨B+1,by positivity,_,(hy.add hw).scale hl,?_⟩
  filter_upwards [near_risk hf hs D hv,far_bound hf D hv a,line_pos D,menu_le,menu_pos,
    eventually_gt_atTop 0] with n hr hf' hs' hle hp hn X m hm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (hp m hm)
  have hg := gap_nonneg ha hn hm'
  have hy0 := hy.1 ⟨n,X⟩
  have hw0 := hw.1 ⟨n,X⟩
  have hZ := mul_nonneg hl (add_nonneg hy0 hw0)
  have ht := mul_pos (show 0 < B+1 by positivity) hs'
  by_cases good : LowAt a f X ∧ Good ⟨n,X⟩
  · by_cases hnear : CloseTo (LineSpline.pr v) n m
    · have hu := good.2 m hnear
      dsimp only at hu
      have hv' := (abs_le.mp (hr m hnear (a m))).1
      unfold gap at hg ⊢
      linarith only [hu,hv',hg,hZ]
    · linarith only [hf' X good.1 m hm hnear,ht,hZ]
  · have he : 1 ≤ Y ⟨n,X⟩ + W ⟨n,X⟩ := by
      rcases not_and_or.mp good with h1 | h1
      · exact (hY ⟨n,X⟩ h1).trans (le_add_of_nonneg_right hw0)
      · exact (hW ⟨n,X⟩ h1).trans (le_add_of_nonneg_left hy0)
    have top : smoothRisk (LineSpline.pr v) n m ≤ L := by
      have h1 : (1:ℝ) ≤ m := by exact_mod_cast hp _ hm
      exact add_le_add ((div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hle _ hm))
        (div_le_self ha.le (by nlinarith))
    unfold gap at hg ⊢
    linarith only [top,hg,ht,le_mul_of_one_le_right hl he,
      show 0 ≤ loss f (1/m) (a m) X from loss_nonneg _ _ _ _]

/-- Uniform curvature for the full eight-phase menu. This estimate needs
no tail condition. The rounded anchored reference dominates free hindsight. -/
theorem curvature_for {F : Set (ℝ × ℝ)} (hF : Covers F) : Curvature f v F := by
  choose B hb Z hz hu using fun p : Fin 8 => lower_menu hf hs D hv (fun m => edge m p)
  let M := ∑ p, B p
  have hp : 0 ≤ M := Finset.sum_nonneg fun p _ => (hb p).le
  let Y := fun d => ∑ p, Z p d
  have hy : Remainder f Y := sum_remainders Finset.univ Z fun i _ => hz i
  refine ⟨2*(4+M),by positivity,?_⟩
  filter_upwards [eventually_all.mpr hu,Anchored.small D hy one_pos,
    reference_loss domain hf Filter.EventuallyEq.rfl hv D one_pos,menu_pos,line_pos D]
    with n h hY hr hm hγ
  obtain ⟨j,hj,R,_,hi,hR,hr'⟩ := hr
  have := D.weak.isProbability_sample n
  let t := M * lineScale f v n
  have hc : Integrable (fun _ => t) (sampleLaw f n) := integrable_const _
  refine ⟨fun X => 2*(R X + t + Y ⟨n,X⟩), ((hi.add hc).add hY.1).const_mul 2, ?_, ?_⟩
  · erw [integral_const_mul,integral_add (hi.add hc) hY.1,integral_add hi hc,
      integral_const,probReal_univ,one_smul]
    unfold t
    linarith only [hR,hY.2]
  refine ae_of_all _ fun X m hmem p => ?_
  have hj0 : (0:ℝ) < j := Nat.cast_pos.mpr (hm _ hj)
  have h0 : bestLoss F f X ≤ lossAt f j X :=
    bestLoss_le f X (G := (1/(j:ℝ),0)) (by simpa [edge] using hF j (hm _ hj) 0)
  have h1 : B p ≤ M := Finset.single_le_sum (fun q _ => (hb q).le) (Finset.mem_univ p)
  have h2 : Z p ⟨n,X⟩ ≤ Y ⟨n,X⟩ := Finset.single_le_sum (f := fun q => Z q ⟨n,X⟩)
    (fun q _ => (hz q).1 _) (Finset.mem_univ p)
  unfold t
  linarith only [h p X m hmem,h0,hr' X,h2,mul_le_mul_of_nonneg_right h1 hγ.le]

theorem curvature : Curvature f v := curvature_for hf hs D hv free_covers

omit D hv in
/-- Only the approximation of the population term remains. -/
theorem eight_phase_of_drift (hm : LogMoment f (1/4))
    (hd : ∀ v C, LineSpline.Dens univ f v C → DriftBound f v) :
    Tendsto (fun n => (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    Tendsto (fun n => (bestRisk freeGrids f n -
      ∫ X, selected f X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 1) := by
  obtain ⟨v,C,hD,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at hD
  have hr := regret_of_drift_curvature hf hs hm hD hv (hd v C hD) (curvature hf hs hD hv)
  refine ⟨hr, ?_⟩
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl,rfl⟩
  have ht := (hindsight_line univ domain f f' hf hs freeGrids hG (Or.inl hm)).sub hr
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [selected_integrable hf] with n hi
  dsimp only [gain]
  rw [integral_sub hi (hf.integrable_best domain hG n)]
  ring

end Phases
end OracleCount.RegularSecond.Aggregate
