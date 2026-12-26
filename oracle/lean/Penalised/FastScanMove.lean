module
public import Penalised.FastScanReveal
public import Penalised.FastScanRamp
import Mathlib.Tactic

/-! Interior translation for the lower comparison. Even a nonunique
minimum after translation must lie in the desired inner interval. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMove
open MeasureTheory ProbabilityTheory Filter Topology Real Set
open ScanOutside ScanRamp ScanArgmin ScanReveal ScanEnvelope ScanRescale
open OracleCount.Penalised.Local

variable {T o d δ L t A : ℝ}

def loc (ht : 0 < T) (o : ℝ) (W : Path) := o + (seen ht o W).2.2.2

theorem minimum (ht : 0 < T) (o : ℝ) (W : Path) :
    loc ht o W ∈ Icc o (o+T) ∧ IsMinOn W (Icc o (o+T)) (loc ht o W) ∧
    (seen ht o W).2.2.1 = W (loc ht o W) - W o ∧
    (seen ht o W).2.1 = W (o+T) - W o := by
  let z := earliest (core o T W)
  have hz : z ∈ Icc 0 T ∧ IsMinOn (ScanGaussian.advance o W) (Icc 0 T) z :=
    (times_iff (ScanGaussian.advance o W)).mp (earliest_mem ht _)
  have he : loc ht o W = o+z := rfl
  rw [he]
  refine ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,?_,?_,?_⟩
  · refine isMinOn_iff.mpr fun x hx => ?_
    have ha := isMinOn_iff.mp hz.2 (x-o) ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
    simpa only [ScanGaussian.advance,ContinuousMap.coe_mk,max_eq_left hz.1.1,
      max_eq_left (sub_nonneg.mpr hx.1),add_sub_cancel,sub_le_sub_iff_right] using ha
  · exact (level_eq _ hz.1 hz.2).trans (by
      simp only [ScanGaussian.advance,ContinuousMap.coe_mk,max_eq_left hz.1.1])
  change ScanGaussian.advance o W T = _
  simp only [ScanGaussian.advance,ContinuousMap.coe_mk,max_eq_left ht.le]

theorem scaled_norm (ht : 0 < T) (L o : ℝ) (W : Path) :
    ‖scaledEnds L 0 (seen ht o W).2.1 (seen ht o W).2.2.1‖ =
      √L * max (W o - W (loc ht o W)) (W (o+T) - W (loc ht o W)) := by
  obtain ⟨_,hm,h₁,h₂⟩ := minimum ht o W
  have hl := isMinOn_iff.mp hm o ⟨le_rfl,by linarith⟩
  have hr := isMinOn_iff.mp hm (o+T) ⟨by linarith,le_rfl⟩
  have ha (x : ℝ) : ‖ScanJoin.axis x‖ = |x| := by
    simp [ScanJoin.axis,Prod.norm_def,Real.norm_eq_abs]
  rw [h₁,h₂,scaledEnds,Prod.norm_def,ha,ha,zero_sub,neg_sub,sub_sub_sub_cancel_right,
    abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hl)),
    abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hr)),
    mul_max_of_nonneg _ _ (sqrt_nonneg _)]

def inner (o T d δ : ℝ) := bump (o+d) (o+T-2*d) d (-δ)

theorem inner_floor (hd : 0 < d) (hδ : 0 ≤ δ) (o T : ℝ) (W : Path) (s : ℝ) :
    W s - δ ≤ inner o T d δ W s := by
  simp only [inner,bump,Function.comp_apply,ramp,ContinuousMap.coe_mk,neg_neg]
  refine le_add_of_le_of_nonneg ?_ (div_nonneg (mul_nonneg hδ
    (le_min (le_max_right ..) hd.le)) hd.le)
  rw [sub_eq_add_neg]
  gcongr
  rw [le_div_iff₀ hd]
  exact mul_le_mul_of_nonpos_left (min_le_right ..) (neg_nonpos.mpr hδ)


theorem lowered (hd : 0 < d) (ht : t ∈ Icc (o+2*d) (o+T-2*d)) (δ : ℝ) (W : Path) :
    inner o T d δ W t = W t - δ :=
  (bump_plateau hd (show t ∈ Icc (o+d+d) (o+T-2*d) from ⟨by linarith [ht.1],ht.2⟩)
    (-δ) W).trans (sub_eq_add_neg ..).symm

theorem stays (hd : 0 < d) (ht : t ∈ Icc (o+2*d) (o+T-2*d)) (δ : ℝ) (W : Path)
    {s : ℝ} (hs : s ∉ Ioo (o+d) (o+T-d)) :
    inner o T d δ W s = W s := by
  apply bump_outside hd (by linarith [ht.1,ht.2])
  rwa [show o+T-2*d+d = o+T-d by ring]

theorem inner_time (hT : 0 < T) (hd : 0 < d) (ht : t ∈ Icc (o+2*d) (o+T-2*d))
    {W : Path} (h : W t - W (loc hT o W) < δ) :
    loc hT o (inner o T d δ W) ∈ Ioo (o+d) (o+T-d) := by
  obtain ⟨hz,hm,_⟩ := minimum hT o (inner o T d δ W)
  by_contra hn
  have h₁ := isMinOn_iff.mp (minimum hT o W).2.1 _ hz
  have h₂ := isMinOn_iff.mp hm t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [lowered hd ht,stays hd ht _ _ hn] at h₂
  linarith

theorem inner_marks (hT : 0 < T) (hd : 0 < d) (ht : t ∈ Icc (o+2*d) (o+T-2*d))
    {W : Path} (h : W t - W (loc hT o W) < δ)
    (ha : W o - W (loc hT o W) ≤ A) (hb : W (o+T) - W (loc hT o W) ≤ A)
    (hL : 0 ≤ L) :
    inside T L (L*d) (√L*(A+δ)) (seen hT o (inner o T d δ W)).2 := by
  let U := inner o T d δ W
  have hi : o+d < loc hT o U ∧ loc hT o U < o+T-d := inner_time hT hd ht h
  have hδ : 0 ≤ δ := by
    have ht' := isMinOn_iff.mp (minimum hT o W).2.1 t
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    linarith
  have hr : W (loc hT o W) - δ ≤ U (loc hT o U) :=
    le_trans (sub_le_sub_right (isMinOn_iff.mp (minimum hT o W).2.1 _
      (minimum hT o U).1) δ) (inner_floor hd hδ _ _ _ _)
  have hx : U o = W o := stays hd ht _ _ (fun k => by linarith [k.1])
  have hy : U (o+T) = W (o+T) := stays hd ht _ _ (fun k => by linarith [k.2])
  change inside T L (L*d) (√L*(A+δ)) (seen hT o U).2
  unfold loc at hi
  refine ⟨⟨⟨by linarith,by linarith⟩,?_⟩,
    mul_le_mul_of_nonneg_left (by linarith) hL,mul_le_mul_of_nonneg_left (by linarith) hL⟩
  rw [scaled_norm,hx,hy]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (sqrt_nonneg _)


theorem close_of_gain {W : Path} (hT : 0 < T) (o t : ℝ) {k ε R δ : ℝ}
    (hk : 0 < k) (hδ : R+ε < k*δ) {P : ℝ → ℝ}
    (hv : ∀ s ∈ Icc o (o+T), |P s - P t + k*(W s-W t)| ≤ ε)
    (hp : P (loc hT o W) ≤ P t + R) :
    W t - W (loc hT o W) < δ := by
  have h := (abs_le.mp (hv _ (minimum hT o W).1)).1
  exact lt_of_mul_lt_mul_left (by linarith : k*(W t-W (loc hT o W)) < k*δ) hk.le

theorem value_at_min {W : Path} (hT : 0 < T) (o : ℝ) (ht : t ∈ Icc o (o+T)) {k ε : ℝ}
    (hk : 0 ≤ k) {P : ℝ → ℝ}
    (hv : ∀ s ∈ Icc o (o+T), |P s - P t + k*(W s-W t)| ≤ ε) :
    P t - ε ≤ P (loc hT o W) := by
  obtain ⟨hz,hm,_⟩ := minimum hT o W
  have h := (abs_le.mp (hv _ hz)).1
  linarith [mul_nonpos_of_nonneg_of_nonpos hk
    (sub_nonpos.mpr (isMinOn_iff.mp hm t ht))]

end OracleCount.Penalised.Extreme.Fast.ScanMove
