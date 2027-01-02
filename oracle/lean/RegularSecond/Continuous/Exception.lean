module

public import RegularSecond.Continuous.ExceptionCover
public import RegularSecond.Continuous.Menu
public import RegularSecond.LineFormula.HalfBias

/-! # Lower bounds for mesh losses and exceptional frequencies

The polynomial list bound suffices for localization. In the narrower
window the exceptional grids occupy few unit intervals in reciprocal
width, so the finer bound from the hindsight formula applies. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineFormula LineSpline Formula

variable {Ω U : Set ℝ} {B : Set (ℝ × ℝ)} {f f' v : ℝ → ℝ} {C c : ℝ}

/-- Simultaneous crude bound on the mesh within a factor of 3/2. -/
theorem mesh_loss (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    (hB : Mesh.continuousFamily Ω B) :
    ∃ K > (0:ℝ), Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ G ∈ mesh B n,
      |1/G.1 - lineCount f' n| ≤ lineCount f' n/2 ∧
      loss f G.1 G.2 X < risk f n G.1 G.2 - K * lineScale f f' n}) atTop (𝓝 0) := by
  obtain ⟨K,hK,A,hA,ht⟩ := LineH1.grid_deviation hΩ hf 6
  have h := ENNReal.tendsto_ofReal (show Tendsto (fun n : ℕ => A/(n:ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [ENNReal.ofReal_zero] at h
  refine ⟨K,hK,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => bot_le) ?_⟩
  filter_upwards [ht,mesh_list hB,eventually_gt_atTop 0] with n ht ⟨S,hS,hc⟩ hn
  have hprob := (LineH1.weak hΩ hf).isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let bad (G : ℝ × ℝ) : Set (Fin n → ℝ) := {X |
    |1/G.1-lineCount f' n| ≤ lineCount f' n/2 ∧
    loss f G.1 G.2 X < risk f n G.1 G.2 - K * lineScale f f' n}
  have hb (G : ℝ × ℝ) (hG : G ∈ S) : (sampleLaw f n).real (bad G) ≤ A/(n:ℝ)^(6+1) := by
    by_cases hwin : |1/G.1-lineCount f' n| ≤ lineCount f' n/2
    · have hM : G ∈ mesh B n := hS ▸ (show G ∈ (↑S : Set (ℝ × ℝ)) from hG)
      have hp := (fits_of_mem hB.mem (sub B n hM)).1
      have h1 := abs_le.mp hwin
      have h2 := ht (1/G.1) G.2 (by positivity) (by linarith) (by linarith)
      rw [one_div_one_div] at h2
      exact (measureReal_mono fun X hx => by
        change _ * _ < _ - _
        linarith [hx.2]).trans h2
    · have he : bad G = ∅ := eq_empty_of_forall_notMem fun X hx => hwin hx.1
      rw [he,measureReal_empty];positivity
  refine le_trans (b := sampleLaw f n (⋃ G ∈ S, bad G)) (measure_mono ?_) ?_
  · rintro X ⟨G,hG,hwin,hbad⟩
    exact mem_iUnion₂.mpr ⟨G,show G ∈ (↑S : Set (ℝ × ℝ)) from hS.symm ▸ hG,hwin,hbad⟩
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ hb).trans ?_))
    rw [nsmul_eq_mul]
    have hc' : (S.card:ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq (by field_simp)

/-- Exceptional grids cannot obtain 96 percent of the hindsight gain. -/
theorem exceptional_loss (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hm : LogMoment f (1/4)) (hB : Mesh.continuousFamily Ω B)
    (D : LineSpline.Dens U (U.indicator f) v C) (hv : v =ᵐ[volume] f') (hc : 0 < c) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ G ∈ mesh B n,
      |1/G.1 - lineCount f' n| ≤ lineCount f' n ^ (4/5:ℝ) ∧
      thr C c * (n:ℝ)^(-(1/6+1/100):ℝ) < |Continuous.wave v (gap4 c n) (1/G.1) (G.2/G.1)| ∧
      loss f G.1 G.2 X < 3/2 * (lineCount f' n/n) - 96/100 * lineScale f f' n})
      atTop (𝓝 0) := by
  have hcount : lineCount v = lineCount f' := by
    have h : (∫ x, v x ^ 2) = ∫ x, f' x ^ 2 :=
      integral_congr_ae (hv.mono fun x hx => by dsimp only;rw [hx])
    ext n
    rw [lineCount,lineCount,h]
  have hcover := wave_cover D hc
  rw [hcount] at hcover
  obtain ⟨W,_,hR⟩ := LineH1.risk_half hΩ hf hs
  obtain ⟨_,_,hnear⟩ := LineH1.near_moment hΩ hf hm (𝒢 := B)
    (fun G hG => (fits_of_mem hB.mem hG).1)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨t,ht,hδ⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | h
    · exact ⟨1,one_pos,le_top⟩
    · exact ⟨δ.toReal,ENNReal.toReal_pos hδ.ne' h,ENNReal.ofReal_toReal_le⟩
  let ε := min (1/200) (t/201)
  have hε : 0 < ε := by unfold ε;positivity
  have hε1 : ε ≤ 1/200 := min_le_left _ _
  have hε2 : ε ≤ t/201 := min_le_right _ _
  obtain ⟨_,_,ω,hω,hu⟩ := hnear ε hε
  have ht1 := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)
  have ht2 := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)
  have hb := LineH1.count_tendsto hΩ hf
  filter_upwards [hu,hR,hcover,LineH1.scale_facts hΩ hf 2,
    LineH1.err_small hΩ hf W (by norm_num : (0:ℝ) < 1/200),
    (ht1.comp hb).eventually_ge_atTop 2,
    (ht2.comp hb).eventually_le_const (show 0 < min ω (1/2) by positivity)]
    with n ⟨ξ,hi,hp,he,_,hgain⟩ hR hcover ⟨hn,hb1,hb2,_,hγ⟩ hW hbig hsmall
  have hprob := (LineH1.weak hΩ hf).isProbability_sample n
  let b := lineCount f' n
  let γ := lineScale f f' n
  have hb0 : 0 < b := by unfold b;linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hwin : b^(4/5:ℝ) ≤ ω*b ∧ b^(4/5:ℝ) ≤ b/2 := by
    have h : b^(4/5:ℝ) = b^(-(1/5):ℝ)*b := by rw [← rpow_add_one hb0.ne'];norm_num
    have h1 : b^(-(1/5):ℝ) ≤ min ω (1/2) := hsmall
    have h2 := mul_le_mul_of_nonneg_right h1 hb0.le
    rw [h]
    exact ⟨h2.trans (by gcongr;exact min_le_left _ _),
      h2.trans (by rw [show b/2 = 1/2*b by ring];gcongr;exact min_le_right _ _)⟩
  let A := {G ∈ mesh B n | |1/G.1-b| ≤ b^(4/5:ℝ) ∧
    thr C c * (n:ℝ)^(-(1/6+1/100):ℝ) < |Continuous.wave v (gap4 c n) (1/G.1) (G.2/G.1)|}
  have hA : A ⊆ B := fun _ h => sub B n h.1
  obtain ⟨S,hS,hrep⟩ := hcover A (by
    intro G hG
    have h := abs_le.mp (hG.2.1.trans hwin.2)
    change 2 ≤ b at hb2
    exact ⟨by linarith,by change 1/G.1 ≤ 2*b;linarith,hG.2.2⟩)
  obtain ⟨hsize,hlev⟩ := cover_level hb1 hbig hS
  have htail := hgain S hsize A hA (fun G hG => ⟨hG.2.1.trans hwin.1,hrep G hG⟩)
  have hmark : sampleLaw f n {X | γ/200 ≤ ξ X} ≤ ENNReal.ofReal (200*ε) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ?_
      (show 0 < γ/200 by positivity))
    exact ((mul_meas_ge_le_integral_of_nonneg (.of_forall hp) hi _).trans he).trans_eq
      (by unfold γ;ring)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add htail hmark).trans ?_))
  · rintro X ⟨G,hG,hw,hexc,hbad⟩
    by_cases hξ : γ/200 ≤ ξ X
    · exact .inr hξ
    left
    refine ⟨G,⟨hG,hw,hexc⟩,?_⟩
    have hw' := hw.trans hwin.2
    have h1 := (abs_le.mp (hR _ _ (fits_of_mem hB.mem (sub B n hG)) hw')).1
    have h2 := (smooth_near hn hb0 hw').1
    have h3 : (0:ℝ) ≤ (1/G.1-b)^2 / (2*b*n) := by positivity
    have h4 := mul_le_mul_of_nonneg_right (add_le_add hlev hε1) hγ.le
    unfold γ at hξ
    unfold b at h2 h3
    linarith only [h1,h2,h3,h4,hW,hγ,hbad,not_le.mp hξ]
  · rw [← ENNReal.ofReal_add hε.le (by positivity)]
    exact (ENNReal.ofReal_le_ofReal (by linarith : ε + 200*ε ≤ t)).trans hδ

end OracleCount.RegularSecond.Continuous
