module
public import Penalised.FastScanUnit
import Mathlib.Tactic

/-! A uniform estimate at all larger thresholds. Retaining the moving
factor exp(-x/2) permits summation before passing to the limit. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanTail
open Filter Topology MeasureTheory ProbabilityTheory Set Real ScanBlocks ScanSteps
open ScanLocal OracleCount.Penalised.Local

structure Ready (L x : ℝ) : Prop where
  pos : 1 ≤ L
  lower : 4 ≤ threshold L x 0
  upper : threshold L x 0 ≤ 2*L
  small : ScanCapped.cap L*(L*width L) ≤ 1

theorem ready {L x : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Ready (L n) (x n) := by
  filter_upwards [hL.eventually (eventually_ge_atTop 1), ScanCapped.large hL hs 0,
    (threshold_ratio hL hs 0).eventually (gt_mem_nhds one_lt_two),
    (ScanCapped.cap_small hL).eventually (gt_mem_nhds zero_lt_one)] with n h h' hh hc
  exact ⟨h,h'.2,((div_lt_iff₀ h'.1).mp hh).le,hc.le⟩

variable {L x z y : ℝ}

theorem absorb (h : Ready L x) (hy : 0 ≤ y) :
    rare y * (√(threshold L x y / L))^3 ≤ 12^3 * exp (-y/4) := by
  have hp := zero_lt_one.trans_le h.pos
  have hu : threshold L x y / L ≤ 2 + y := by
    rw [div_le_iff₀ hp]
    have h' := h.upper
    unfold threshold at *
    nlinarith [h.pos]
  have hsq : √(threshold L x y / L) ≤ 12 * exp (y/12) := by
    refine (sqrt_le_sqrt hu).trans ?_
    have hh : √(2+y) ≤ 2+y := by
      nlinarith [sq_sqrt (show 0 ≤ 2+y by linarith),one_le_sqrt.mpr (by linarith : 1 ≤ 2+y)]
    exact hh.trans (by linarith [add_one_le_exp (y/12)])
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) hsq 3)
    (show 0 ≤ rare y from (exp_pos _).le)).trans_eq ?_
  rw [rare,mul_pow,← exp_natCast_mul,mul_left_comm,← exp_add]
  congr 2
  push_cast
  ring

def const := 8 * scanConst * 12^3
theorem const_pos : 0 < const := by unfold const scanConst; positivity

theorem fixed (h : Ready L x) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    wiener.real (exceed L x z 1 (fun _ => y)) ≤ const * rare x * exp (-y/4) := by
  have hp := zero_lt_one.trans_le h.pos
  have hw : 0 < width L := exp_pos _
  have hx : 0 < rare x := exp_pos _
  have hv : 4 ≤ threshold L x y := by
    have hl := h.lower
    unfold threshold at *
    linarith
  have hu : 2 ≤ √(threshold L x y) :=
    (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  rw [rescale hp hz]
  refine (ScanCapped.upper hp (by linarith : 0 ≤ threshold L x y) 0 1 0 h.small).trans ?_
  have ha : 0 ≤ 0+horizon 0 L := by simp [horizon]
  have hh : 0 < horizon (1-0+1) L := by simp [horizon]; positivity
  refine (wiener_scan hu _ _ _ ha hh le_rfl).trans ?_
  rw [sq_sqrt (show 0 ≤ threshold L x y by linarith)]
  have hl : 0 < scanConst := by unfold scanConst;positivity
  calc
    _ = (8*scanConst*rare x) * (kernel (threshold L x y)/(L*width L*rare x)) := by
      unfold horizon kernel
      field_simp
      ring
    _ ≤ _ := by
      rw [normalization hp]
      refine (mul_le_mul_of_nonneg_left (absorb h hy) (by positivity :
        0 ≤ 8*scanConst*rare x)).trans_eq ?_
      unfold const
      ring

theorem weighted (h : Ready L x) (hz : 0 ≤ z) {g : ℝ → ℝ} {B : ℝ} (hb : 0 < B)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t ∧ exp (-(g t)/4) ≤ B) :
    wiener.real (exceed L x z 1 g) ≤ const * rare x * B := by
  let y := max 0 (-4*log B)
  have hy : exp (-y/4) ≤ B := by
    rw [← log_le_log_iff (exp_pos _) hb,log_exp]
    linarith [show -4*log B ≤ y from le_max_right _ _]
  refine le_trans (measureReal_mono ?_) ((fixed h hz (le_max_left 0 (-4*log B))).trans
    (mul_le_mul_of_nonneg_left hy (mul_pos const_pos (exp_pos _)).le))
  rintro W ⟨t,ht,u,hu,he⟩
  have ht' := log_le_log (exp_pos _) (hg t ht).2
  rw [log_exp] at ht'
  exact ⟨t,ht,u,hu,lt_of_le_of_lt
    (add_le_add_right (max_le (hg t ht).1 (by linarith)) _) he⟩


open ScanBessel ScanPin ScanUnit ScanRadial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {j D c k : ℝ} {v : Triple}

theorem random_weighted (h : Ready L x) (hz : 0 ≤ z) {G : Ω → Local.Path}
    (hm : Measurable G) {B : Ω → ℝ} (hi : Integrable B μ)
    (hb : ∀ᵐ ω ∂μ, 0 < B ω ∧ ∀ t ∈ Icc (0:ℝ) 1,
      0 ≤ G ω t ∧ exp (-(G ω t)/4) ≤ B ω) :
    (μ.prod wiener).real (joint L x z 1 G) ≤ const * rare x * ∫ ω, B ω ∂μ := by
  rw [average _ _ _ _ hm,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
    (hi.const_mul _) ?_
  filter_upwards [hb] with ω hω
  exact weighted h hz hω.1 hω.2

def factor (k : ℝ) := const * (ScanUnit.cost k)^3

theorem factor_pos (hk : 0 < k) : 0 < factor k :=
  mul_pos const_pos (by unfold ScanUnit.cost; positivity)

/-- A whole unit of starts on either side of the minimum. The scaled
distance to the centre may increase or decrease across the unit. -/
theorem pinned_unit (h : Ready L x) (hz : 0 ≤ z) (hj : 0 < j) (hd : 2 ≤ D)
    (hk : 0 < k) (hc : 12*k ≤ c) (hv : ‖v‖ ≤ D)
    {X : Ω → Paths} (hx : HasLaw X law μ)
    {G : Ω → Local.Path} (hm : Measurable G)
    (hg : ∀ ω, ∀ t ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
      c * ray (X ω) (slope (j+D) v (X ω)) (j+u) ≤ G ω t) :
    (μ.prod wiener).real (joint L x z 1 G) ≤
      factor k * rare x / (√(min j D))^3 := by
  obtain ⟨hi,hu⟩ := bound_integral hj hd hk v
  refine (random_weighted h hz hm (hx.integrable_comp hi) ?_).trans ?_
  · have ha : ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0:ℝ) 1,
        exp (-(3*k)*ray (X ω) (slope (j+D) v (X ω)) (j+t)) ≤ bound k j D v (X ω) := by
      have hb := controls hj hd hk hv
      rw [← hx.map_eq] at hb
      exact ae_of_ae_map hx.aemeasurable hb
    filter_upwards [ha] with ω hω
    refine ⟨bound_pos ..,fun t ht => ?_⟩
    obtain ⟨u,hu,he⟩ := hg ω t ht
    have hr : 0 ≤ ray (X ω) (slope (j+D) v (X ω)) (j+u) := sqrt_nonneg _
    refine ⟨(mul_nonneg (by linarith : 0 ≤ c) hr).trans he,
      le_trans (exp_le_exp.mpr ?_) (hω u hu)⟩
    linarith [mul_le_mul_of_nonneg_right hc hr]
  rw [hx.integral_comp hi.aestronglyMeasurable]
  refine (mul_le_mul_of_nonneg_left hu
    (mul_pos const_pos (show 0 < rare x from exp_pos _)).le).trans_eq ?_
  unfold factor
  ring

end OracleCount.Penalised.Extreme.Fast.ScanTail
