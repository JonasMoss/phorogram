module

public import RegularSecond.Aggregate.LineDrift

public import RegularSecond.LineFormula.Menu

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

namespace Anchored
open LineSpline
open Spline (menu_ord ord_small)
variable {v : ℝ → ℝ} {C c η : ℝ} {U Ω : Set ℝ} {k : ℕ → ℝ → ℝ → ℝ}


def NearBound (f v : ℝ → ℝ) (B : ℝ) (d : Draw) : Prop :=
  ∀ m, CloseTo (LineSpline.pr v) d.n m →
    riskAt f d.n m - lossAt f m d.X ≤ B * lineScale f v d.n

theorem near_bound (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') {g : ℝ → ℝ}
    (he : g =ᵐ[volume] f) (hv : v =ᵐ[volume] f') (D : LineSpline.Dens U g v C) :
    ∃ B > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      sampleLaw g n {X | ¬ NearBound g v B ⟨n,X⟩} ≤ ENNReal.ofReal (K/n) := by
  obtain ⟨B,hb,K,hk,h⟩ := hf.menu_crude hΩ
  refine ⟨B,hb,K,hk,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn h0
  rw [law_congr he]
  apply le_trans _ hn
  apply measure_mono
  intro X hx
  by_contra hbad
  apply hx
  intro m hm
  have hp := CloseTo.pos D.energy_pos h0 hm
  obtain ⟨h1,h2⟩ := abs_le.mp (show |(m:ℝ)-bestCount (LineSpline.pr v) n| ≤ _ from hm)
  rw [pr_count,LineSpline.count_congr hv] at h1 h2
  rw [loss_congr he,risk_congr he,scale_congr he hv]
  by_contra! hlt
  exact hbad ⟨m,hp,by linarith,by linarith,hlt⟩

theorem risk_approx (D : LineSpline.Dens U f v C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m, CloseTo (LineSpline.pr v) n m →
      |riskAt f n m - smoothRisk (LineSpline.pr v) n m| ≤ ε * lineScale f v n := by
  have hQ : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hC := bc_nonneg (v := v) (C := C)
  obtain ⟨B,_,hB⟩ := near_error D.energy_pos
    (by positivity : 0 < bc v C + (∫ x, f x ^ 2) + 1)
  filter_upwards [hB,line_small D B he,eventually_gt_atTop 0] with n hn hs h1 m hm
  exact (risk_near D (CloseTo.pos D.energy_pos h1 hm) h1).trans
    ((le_add_of_nonneg_right (by positivity)).trans ((hn m hm).trans hs))

private theorem far_menu (D : LineSpline.Dens U f v C) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, LowA f X → ∀ m ∈ menu n,
      ¬ CloseTo (LineSpline.pr v) n m →
        floorRisk (LineSpline.pr v) n + gap (LineSpline.pr v) n m / 2 ≤ lossAt f m X := by
  let A := slopeEnergy (LineSpline.pr v)
  have ha : 0 < A := D.energy_pos
  filter_upwards [menu_ge (by norm_num : (1/4:ℝ) < 1/3) 1,
    menu_ge (by norm_num : (0:ℝ) < 1/3) ((240 * bc v C / A)^2),
    menu_le,menu_pos,eventually_gt_atTop 0] with n h1 h2 h3 hp hn X hx m hm hfar
  have hm0 := hp m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hu := hx m (by simpa using h1 m hm) ((h3 m hm).trans (Nat.le_self_pow two_ne_zero n))
  have hs : 240 * bc v C / A ≤ √m := le_sqrt_of_sq_le (by simpa using h2 m hm)
  rw [div_le_iff₀ ha] at hs
  have hb := (abs_le.mp (bias_near D hm0)).1
  rw [← pr_energy] at hb
  have hq : bc v C * (1 / ((m:ℝ)^2 * √m)) ≤ A / (12*m^2) / 20 := by
    field_simp
    linarith
  have hg := gap_far D.energy_pos hn hm' (not_le.mp hfar)
  have ht : 0 ≤ (m:ℝ)/n := by positivity
  unfold A at hq
  unfold gap smoothRisk at hg ⊢
  linarith only [hu,hb,hq,hg,ht]

/-- Keep curvature inside the menu and the floor outside it.
Both inequalities hold simultaneously, with an integrable exceptional cost. -/
theorem curvature (D : LineSpline.Dens U f v C) {B K : ℝ} (hb : 0 < B) (hk : 0 < K)
    (h : ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | ¬ NearBound f v B ⟨n,X⟩} ≤ ENNReal.ofReal (K/n)) :
    ∃ Z, Remainder f Z ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      (∀ m ∈ menu n, floorRisk (LineSpline.pr v) n + gap (LineSpline.pr v) n m / 2 ≤
        lossAt f m X + (B+1)*lineScale f v n + Z ⟨n,X⟩) ∧
      (∀ m, 0 < m → m ∉ menu n → floorRisk (LineSpline.pr v) n ≤ lossAt f m X + Z ⟨n,X⟩) := by
  obtain ⟨Y,hy,hY⟩ := rare D.weak.isProbability_sample (fun d => ¬ LowA f d.X)
    zero_le_one (lowA_rare D)
  obtain ⟨W,hw,hW⟩ := rare D.weak.isProbability_sample (fun d => ¬ NearBound f v B d) hk.le h
  have ha := D.energy_pos
  let L := 1 + slopeEnergy (LineSpline.pr v)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨_,(hy.add hw).scale hl,?_⟩
  filter_upwards [risk_approx D one_pos,far_menu D,far_big D,line_pos D,
    ceil_facts ha,near_menu ha,menu_le,menu_pos,eventually_gt_atTop 0]
    with n hr hf hg hs hc hnear hle hp hn X
  have top (m) (hm : m ∈ menu n) : smoothRisk (LineSpline.pr v) n m ≤ L := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hp m hm
    exact add_le_add ((div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hle m hm))
      (div_le_self ha.le (by nlinarith))
  have hfloor : floorRisk (LineSpline.pr v) n ≤ L := by
    have h0 := hnear _ hc.1
    have t := gap_nonneg ha hn (Nat.cast_pos.mpr (hp _ h0) : (0:ℝ) < _)
    exact (sub_nonneg.mp t).trans (top _ h0)
  have hy0 := hy.1 ⟨n,X⟩
  have hw0 := hw.1 ⟨n,X⟩
  have hZ := mul_nonneg hl (add_nonneg hy0 hw0)
  constructor
  · intro m hm
    have ht := mul_pos (show 0 < B+1 by positivity) hs
    by_cases good : LowA f X ∧ NearBound f v B ⟨n,X⟩
    · by_cases hm' : CloseTo (LineSpline.pr v) n m
      · have hu := good.2 m hm'
        dsimp only at hu
        have hv := (abs_le.mp (hr m hm')).1
        have ht' := gap_nonneg ha hn (Nat.cast_pos.mpr (hp m hm) : (0:ℝ) < m)
        unfold gap at ht' ⊢
        linarith only [hu,hv,ht',hZ]
      · linarith only [hf X good.1 m hm hm',ht,hZ]
    · have he : 1 ≤ Y ⟨n,X⟩ + W ⟨n,X⟩ := by
        rcases not_and_or.mp good with h1 | h1
        · exact (hY ⟨n,X⟩ h1).trans (le_add_of_nonneg_right hw0)
        · exact (hW ⟨n,X⟩ h1).trans (le_add_of_nonneg_left hy0)
      unfold gap
      linarith only [top m hm,hfloor,ht,le_mul_of_one_le_right hl he,
        show 0 ≤ lossAt f m X from loss_nonneg _ _ _ _]
  · intro m hm hm'
    by_cases h1 : LowA f X
    · exact (hg X h1 m hm fun hh => hm' (hnear m hh)).trans (le_add_of_nonneg_right hZ)
    · have he := (hY ⟨n,X⟩ h1).trans (le_add_of_nonneg_right hw0)
      exact hfloor.trans ((le_mul_of_one_le_right hl he).trans
        (le_add_of_nonneg_left (show 0 ≤ lossAt f m X from loss_nonneg _ _ _ _)))

end Anchored
end OracleCount.RegularSecond.Aggregate
