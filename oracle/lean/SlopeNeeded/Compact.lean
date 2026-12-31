module

public import SlopeNeeded.Local
public import SlopeRule.Basic
import Mathlib.Tactic

/-! # The bound for a compact set of slopes

`slope_needed`: let K be a compact set in L²[0,1]. With high probability no histogram is within
c n^{-2/3} of the best one both for the slope f' and for a slope s in K that differs from f' by δ on a
part of {f' ≠ 0} of measure η. The histogram and s may depend on the sample. -/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule PilotFine GeneralPilot SharpRisk SlopeRule

variable {f s s₀ s' : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w τ δ η : ℝ}

/-- s on (0,1], and zero elsewhere. -/
def onUnit (s : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator s

theorem onUnit_ae (s : ℝ → ℝ) : onUnit s =ᵐ[unitVol] s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact indicator_of_mem hx _

theorem onUnit_sqInt (hs : MemLp s 2 unitVol) : SqInt (onUnit s) := by
  have hint (φ : ℝ → ℝ) (hφ : IntegrableOn φ (Ioc 0 1)) (u v : ℝ) :
      IntervalIntegrable ((Ioc (0:ℝ) 1).indicator φ) volume u v :=
    (hφ.integrable_indicator measurableSet_Ioc).intervalIntegrable
  refine ⟨hint _ (hs.integrable one_le_two), fun u v => ?_⟩
  refine (hint _ hs.integrable_sq u v).congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [onUnit, hx]

theorem slopeCrit_congr (h : s =ᵐ[unitVol] s') (X : Fin n → ℝ) (B : Bins) :
    slopeCrit X s B = slopeCrit X s' B := by
  have : ∫ x in (0:ℝ)..1, gapF X B x * s x = ∫ x in (0:ℝ)..1, gapF X B x * s' x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  rw [slopeCrit, slopeCrit, this]

/-- A fit to a slope is close to every continuous function with this slope. -/
theorem near_of_fit {F : ℝ → ℝ} (hc : Continuous F) (hac : AbsolutelyContinuousOnInterval F 0 1)
    (hF : deriv F =ᵐ[unitVol] s) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (h : SlopeFit X w s τ B) : NearBest F X w τ B := by
  intro C hC
  have key {A : Bins} (hA : FreePartition A) : lossOf F X A = slopeCrit X s A + lossConst F X := by
    rw [← hA.histLoss_cont X hc, histLoss_slope_ac hac hn hX hA, slopeCrit_congr hF]
  rw [key h.1.1, key hC.1]
  linarith [h.2 C hC]

theorem near_f (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hB : SlopeFit X w (deriv f) τ B) : NearBest (ext f) X w τ B := by
  intro C hC
  have key {A : Bins} (hA : FreePartition A) :
      lossOf (ext f) X A = slopeCrit X (deriv f) A + lossConst f X := by
    rw [← hA.histLoss_cont X h.dens.cont, ← histLoss_slope h hn hX hA]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [ext_eq hx]
  rw [key hB.1.1, key hC.1]
  linarith [hB.2 C hC]

theorem near_s (hs : MemLp s 2 unitVol) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hB : SlopeFit X w s τ B) : NearBest (primit (onUnit s)) X w τ B := by
  have h := onUnit_sqInt hs
  refine near_of_fit (primit_cont h.int)
    ((h.int 0 1).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)) ?_ hn hX hB
  refine EventuallyEq.trans ?_ (onUnit_ae s)
  filter_upwards [ae_restrict_of_ae (h.int 0 1).ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioc] with x hx hx'
  exact (hx (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx') 0 (by simp)).deriv

/-- The part of {f' ≠ 0} where s differs from f' by at least δ. -/
def farSet (f s : ℝ → ℝ) (δ : ℝ) : Set ℝ :=
  {x ∈ Ioc (0:ℝ) 1 | deriv f x ≠ 0 ∧ δ ≤ |s x - deriv f x|}

/-- No histogram is a good fit both for f' and for a slope in U that is far from f'. -/
def Excluded (f : ℝ → ℝ) (δ η : ℝ) (U : Set (Lp ℝ 2 unitVol)) : Prop :=
  ∃ c > 0, ∃ β > 0, ∀ ν > 0, ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    (sampleLaw f n).real Eᶜ ≤ ν ∧ ∀ X ∈ E, ∀ (s : ℝ → ℝ) (hs : MemLp s 2 unitVol),
      hs.toLp s ∈ U → η ≤ volume.real (farSet f s δ) → ∀ w τ B, β/cbrt n ≤ w →
        SlopeFit X w (deriv f) τ B → SlopeFit X w s τ B → c/(n:ℝ)^(2/3:ℝ) < τ

/-- A slope that differs from f' where f' ≠ 0. -/
theorem excluded_near (h : H1Density f) (hs₀ : MemLp s₀ 2 unitVol)
    (hbad : volume {x ∈ Ioc (0:ℝ) 1 | deriv f x ≠ 0 ∧ s₀ x ≠ deriv f x} ≠ 0) (δ η : ℝ) :
    ∃ r > 0, Excluded f δ η (Metric.ball (hs₀.toLp s₀) r) := by
  have hD := h.dens
  set g := (Ioc (0:ℝ) 1).indicator (deriv f) with hg
  have q1 := ae_lebPoint (φ := g) ⟨hD.int, hD.sq⟩
  have q2 := ae_lebPoint (onUnit_sqInt hs₀)
  obtain ⟨x, ⟨hx, hx1, hx2⟩, hx3, hx4, hx5⟩ : ∃ x ∈ {x ∈ Ioc (0:ℝ) 1 | deriv f x ≠ 0 ∧
      s₀ x ≠ deriv f x}, (x ∈ Icc (0:ℝ) 1 → LebPoint g x) ∧
        (x ∈ Icc (0:ℝ) 1 → LebPoint (onUnit s₀) x) ∧ x ≠ 1 := by
    by_contra! hno
    refine hbad (measure_mono_null (fun x hx => ?_)
      (ae_iff.mp ((q1.and q2).and (Measure.ae_ne volume (1:ℝ)))))
    exact fun hc => hc.2 (hno x hx hc.1.1 hc.1.2)
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, hx.2.lt_of_ne hx5⟩
  have hxI := Ioo_subset_Icc_self hx'
  have hgx : g x = deriv f x := indicator_of_mem hx _
  have hsx : onUnit s₀ x = s₀ x := indicator_of_mem hx _
  have hfx : 0 < ext f x := by
    rw [ext_eq hxI]
    refine (h.nonneg x hxI).lt_of_ne fun h0 => hx1 (IsLocalMin.deriv_eq_zero ?_)
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
    rw [← h0]; exact h.nonneg y (Ioo_subset_Icc_self hy)
  obtain ⟨c, hc, β, hβ, r, hr, H⟩ := local_needed hD (onUnit_sqInt hs₀) hx' hfx (by rwa [hgx])
    (by rwa [hgx, hsx]) (hx3 hxI) (hx4 hxI)
  refine ⟨r, hr, c, hc, β, hβ, fun ν hν => ?_⟩
  filter_upwards [H ν hν, eventually_gt_atTop 0] with n hE hn
  obtain ⟨E, h1, h2, h3⟩ := hE
  rw [h.law_ext] at h2
  refine ⟨E, h1, h2, fun X hX s hs hsU _ w τ B hw hBf hBs => ?_⟩
  obtain ⟨hreg, h4⟩ := h3 X hX
  have hXI : ∀ i, X i ∈ Ico (0:ℝ) 1 := fun i => Ioo_subset_Ico_self (hreg.mem i)
  rw [← (cube_scale n).2.2]
  refine h4 (onUnit s) (onUnit_sqInt hs) ?_ w τ B hw hBf.1 (near_f h hn hXI hBf)
    (near_s hs hn hXI hBs)
  have e1 : (∫ y in (0:ℝ)..1, |onUnit s y - onUnit s₀ y|) = ∫ y in (0:ℝ)..1, |s y - s₀ y| * |(1:ℝ)| := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
    rw [uIoc_of_le zero_le_one] at hy
    simp only [onUnit, indicator_of_mem hy, abs_one, mul_one]
  rw [e1]
  refine (unit_cauchy (hs.sub hs₀) (memLp_const (1:ℝ))).trans ?_
  rw [Metric.mem_ball, dist_eq_norm, ← sqrt_sqDist hs hs₀] at hsU
  simp only [one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, sqrt_one]
  exact hsU.le

theorem far_cheb (hs : MemLp s 2 unitVol) (hs₀ : MemLp s₀ 2 unitVol) (δ : ℝ) :
    δ^2*unitVol.real {x | δ^2 ≤ (s x - s₀ x)^2} ≤ ‖hs.toLp s - hs₀.toLp s₀‖^2 := by
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (hs.sub hs₀).integrable_sq _).trans_eq ?_
  rw [← sqrt_sqDist hs hs₀, Real.sq_sqrt (sqDist_nonneg _ _), sqDist_eq]
  rfl

/-- A slope that is f' almost everywhere where f' ≠ 0: slopes nearby are not far. -/
theorem far_small (hs : MemLp s 2 unitVol) (hs₀ : MemLp s₀ 2 unitVol)
    (hgood : volume {x ∈ Ioc (0:ℝ) 1 | deriv f x ≠ 0 ∧ s₀ x ≠ deriv f x} = 0) (hδ : 0 < δ) :
    δ^2*volume.real (farSet f s δ) ≤ ‖hs.toLp s - hs₀.toLp s₀‖^2 := by
  have h1 : volume (farSet f s δ) ≤ unitVol {x | δ^2 ≤ (s x - s₀ x)^2} := by
    rw [unitVol, Measure.restrict_apply' measurableSet_Ioc]
    refine (measure_mono (t := ({x | δ^2 ≤ (s x - s₀ x)^2} ∩ Ioc 0 1) ∪
      {x ∈ Ioc (0:ℝ) 1 | deriv f x ≠ 0 ∧ s₀ x ≠ deriv f x}) fun x hx => ?_).trans
      ((measure_union_le _ _).trans_eq (by rw [hgood, add_zero]))
    obtain ⟨hx1, hx2, hx3⟩ := hx
    by_cases hc : s₀ x = deriv f x
    · refine .inl ⟨?_, hx1⟩
      rw [mem_ofPred_eq, hc, ← sq_abs (s x - deriv f x)]
      exact pow_le_pow_left₀ hδ.le hx3 2
    · exact .inr ⟨hx1, hx2, hc⟩
  have h2 : volume.real (farSet f s δ) ≤ unitVol.real {x | δ^2 ≤ (s x - s₀ x)^2} :=
    ENNReal.toReal_mono (measure_ne_top _ _) h1
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (far_cheb hs hs₀ δ)

/-- **One histogram cannot serve two slopes.** -/
theorem slope_needed (h : H1Density f) {K : Set (Lp ℝ 2 unitVol)} (hK : IsCompact K)
    (hδ : 0 < δ) (hη : 0 < η) : Excluded f δ η K := by
  have := h.prob
  refine hK.induction_on ?_ (fun U V hUV hV => ?_) (fun U V hU hV => ?_) fun x _ => ?_
  · exact ⟨1, one_pos, 1, one_pos, fun ν hν => .of_forall fun n => ⟨univ, .univ, by simpa using hν.le,
      fun X _ s hs hsU => hsU.elim⟩⟩
  · obtain ⟨c, hc, β, hβ, H⟩ := hV
    refine ⟨c, hc, β, hβ, fun ν hν => (H ν hν).mono fun n ⟨E, h1, h2, h3⟩ =>
      ⟨E, h1, h2, fun X hX s hs hsU => h3 X hX s hs (hUV hsU)⟩⟩
  · obtain ⟨c, hc, β, hβ, H⟩ := hU
    obtain ⟨c', hc', β', hβ', H'⟩ := hV
    refine ⟨min c c', lt_min hc hc', max β β', lt_max_of_lt_left hβ, fun ν hν => ?_⟩
    filter_upwards [H (ν/2) (half_pos hν), H' (ν/2) (half_pos hν)] with n ⟨E, h1, h2, h3⟩
      ⟨E', h1', h2', h3'⟩
    have hcb : 0 ≤ cbrt n := by unfold cbrt; positivity
    refine ⟨E ∩ E', h1.inter h1', ?_, fun X hX s hs hsU hf w τ B hw hBf hBs => ?_⟩
    · rw [compl_inter]
      exact (measureReal_union_le _ _).trans (by linarith)
    · rcases hsU with hsU | hsU
      · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans_lt
          (h3 X hX.1 s hs hsU hf w τ B
            ((div_le_div_of_nonneg_right (le_max_left _ _) hcb).trans hw) hBf hBs)
      · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt
          (h3' X hX.2 s hs hsU hf w τ B
            ((div_le_div_of_nonneg_right (le_max_right _ _) hcb).trans hw) hBf hBs)
  · have hx := Lp.memLp x
    have ex : hx.toLp x = x := Lp.toLp_coeFn x hx
    by_cases hbad : volume {y ∈ Ioc (0:ℝ) 1 | deriv f y ≠ 0 ∧ x y ≠ deriv f y} = 0
    · have hr : 0 < √(δ^2*η) := Real.sqrt_pos.mpr (by positivity)
      refine ⟨Metric.ball x √(δ^2*η), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr),
        1, one_pos, 1, one_pos, fun ν hν => .of_forall fun n => ⟨univ, .univ, by simpa using hν.le,
          fun X _ s hs hsU hf => ?_⟩⟩
      have h1 := far_small hs hx hbad hδ
      rw [ex, ← dist_eq_norm] at h1
      have h2 := pow_lt_pow_left₀ (Metric.mem_ball.mp hsU) dist_nonneg two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left hf (sq_nonneg δ)
      linarith
    · obtain ⟨r, hr, hE⟩ := excluded_near h hx hbad δ η
      rw [ex] at hE
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), hE⟩

end OracleCount.SlopeNeeded
