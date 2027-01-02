module
public import RegularSecond.Continuous.Snap
public import RegularSecond.Continuous.Round
public import RegularSecond.Continuous.Scale
public import RegularSecond.LineFormula.Far
public import RegularSecond.LineSpline.Low
public import RegularSecond.LineSpline.Reduce

/-! # The finite search mesh competes with the unrestricted infimum -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline

variable {Ω : Set ℝ} {B : Set (ℝ × ℝ)} {f f' : ℝ → ℝ} {θ η : ℝ}

theorem avoid {E : ∀ n : ℕ, Set (Fin n → ℝ)}
    (he : Tendsto (fun n => sampleLaw f n (E n)) atTop (𝓝 0)) :
    Likely f fun n X => X ∉ E n := by
  simpa [Likely] using he

theorem far_likely (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hB : Mesh.continuousFamily Ω B) :
    ∃ ρ > (0:ℝ), Likely f fun n X => ∀ G ∈ B,
      lineCount f' n / 2 < |1/G.1 - lineCount f' n| →
      (3/2+ρ)*(lineCount f' n/n) ≤ loss f G.1 G.2 X := by
  obtain ⟨ρ,hρ,K,_,ht⟩ := hf.far_margin hΩ hB.mem (by norm_num : (0:ℝ) < 1/2)
  have h := tendsto_measure_of_le
    (show Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ht
  refine ⟨ρ,hρ,(avoid h).mono (.of_forall fun n X hx G hG hd => ?_)⟩
  exact le_of_not_gt fun hlt => hx ⟨G,hG,by linarith only [hd],hlt⟩

theorem low_best (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hB : Mesh.continuousFamily Ω B) :
    Likely f fun n X => bestLoss B f X ≤
      3/2 * (lineCount f' n/n) - 99/100 * lineScale f f' n := by
  classical
  obtain ⟨U,P⟩ := exists_pair hΩ
  obtain ⟨v,C,D,hv⟩ := exists_dens P hf hs
  have he := P.ae_eq (f := f) fun x hx => (hf.outside x hx).1
  refine (low_likely hΩ hf D hv he).mono (.of_forall fun n X hx => ?_)
  obtain ⟨m,hm,h⟩ := hx
  rw [floorRisk,pr_count,LineSpline.count_congr hv,mul_div_assoc] at h
  exact (bestLoss_le f X (nat_mem hB.mem hm)).trans h

/-- A single mesh point witnesses near-optimal loss, even if the infimum
over the continuous family is not attained. -/
theorem mesh_comparator (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f')
    (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ)
    (hB : Mesh.continuousFamily Ω B) (hη : 0 < η) :
    Likely f fun n X =>
      bestLoss B f X ≤ 3/2 * (lineCount f' n/n) - 99/100 * lineScale f f' n ∧
      ∃ H ∈ mesh B n, loss f H.1 H.2 X ≤ bestLoss B f X + η * target θ n := by
  obtain ⟨ρ,hρ,hfar⟩ := far_likely hΩ hf hB
  obtain ⟨κ,hκ,hsnap⟩ := snap hΩ hf hB
  have hr := round_close hΩ hf hs hθ hm hB hκ (half_pos hη)
  refine ((low_best hΩ hf hs hB).and (hfar.and hr)).mono ?_
  filter_upwards [hsnap,scales hΩ hf θ hη,eventually_gt_atTop 0]
    with n hsnap ⟨ht,_,ht'⟩ hn X ⟨hb,hf',hr⟩
  refine ⟨hb,?_⟩
  let : Nonempty B := ⟨_,nat_mem hB.mem (show 0 < (1:ℕ) by decide)⟩
  have hu := mul_pos hη ht
  obtain ⟨⟨G,hG⟩,hg⟩ := exists_lt_of_ciInf_lt
    (show bestLoss B f X < bestLoss B f X + η/2 * target θ n by linarith only [hu])
  change loss f G.1 G.2 X < _ at hg
  have hd : |1/G.1 - lineCount f' n| ≤ lineCount f' n / 2 := by
    by_contra! h
    have hp := mul_nonneg hρ.le (div_nonneg (hf.count_pos hΩ hn).le (Nat.cast_nonneg n))
    linarith only [hf' G hG h,hg,hp,hu,ht',hb]
  obtain ⟨hN,ha,he⟩ := normalize (n := n) hB hG
  obtain ⟨hw,H,hH,hadj,hw'⟩ := hsnap _ hN ha hd
  have h := hr _ hN H hH hadj ha hw.1 hw.2 hw'.1 hw'.2
  rw [he f X] at h
  refine ⟨H,hH,?_⟩
  unfold target at hg ⊢
  linarith only [hg,h]

end OracleCount.RegularSecond.Continuous
