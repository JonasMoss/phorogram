module

public import HaarRisk.KnotFreeTents
public import PseudoRegular.BridgePositive
public import PseudoRegular.BridgeWindowExterior
import Mathlib.Tactic

/-! # The support input for a successful block

See oracle/notes/knot-stein.md, "Three peaks force a movable cut". Force a
finite number of W increments close to prescribed slopes, keeping the
independent bridges in small balls around zero. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open OracleCount.PseudoRegular MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

local notation "I" => unitInterval
local notation "CPath" => C(unitInterval, ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private def step (q e : ℝ) : Set CPath := {x | ∀ u : I, |x u-u.val*q| ≤ e}

private theorem measurable_step (q e : ℝ) : MeasurableSet (step q e) := by
  simp only [step,ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).measurableSet

private theorem step_pos (h : IsBrownianReal W P) {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (q : ℝ) : 0 < P (windowMk h 0 d ⁻¹' step q e) := by
  have hi : IndepFun (bridgeWindow h 0 d) (W d.toNNReal) P :=
    (bridgeWindow_exterior h (a := fun _ : Unit => 0) (d := fun _ => d) (t := fun _ : Unit => d)
      (fun _ => le_rfl) (fun _ => hd.le) (fun _ _ => Or.inr (by simp))).comp
      (measurable_pi_apply ()) (measurable_pi_apply ())
  let S := Metric.ball (0:CPath) (e/2/√d)
  let U := Ioo (q-e/2) (q+e/2)
  have hs : 0 < P (bridgeWindow h 0 d ⁻¹' S) := by
    rw [← Measure.map_apply (bridgeWindow_meas _ _ _) measurableSet_ball,
      bridgeWindow_law h le_rfl hd, ← windowMk_unitLaw h]
    exact bridge_small_ball h (by positivity)
  have hu : 0 < P (W d.toNNReal ⁻¹' U) := by
    rw [← Measure.map_apply_of_aemeasurable (h.aemeasurable _) measurableSet_Ioo,
      (h.hasLaw_eval _).map_eq]
    apply pos_iff_ne_zero.mpr
    intro hz
    have hz' := gaussianReal_absolutelyContinuous' 0 (Real.toNNReal_pos.mpr hd).ne' hz
    rw [Real.volume_Ioo] at hz'
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hz'
  have hp := ENNReal.mul_pos hs.ne' hu.ne'
  rw [← hi.measure_inter_preimage_eq_mul S U measurableSet_ball measurableSet_Ioo] at hp
  apply lt_of_lt_of_le hp
  apply measure_mono_ae
  filter_upwards [windowMk_ae h 0 d,bridgeWindow_interpolation h 0 hd,h.eval_zero_ae_eq_zero]
    with ω hw hb hw0
  rintro ⟨hx,hq⟩ u
  change W d.toNNReal ω ∈ U at hq
  have hq' : |W d.toNNReal ω - q| ≤ e/2 := abs_le.mpr
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hn : ‖bridgeWindow h 0 d ω‖ < e/2/√d := by simpa [S] using hx
  have hy := ((bridgeWindow h 0 d ω).norm_coe_le_norm u).trans hn.le
  rw [Real.norm_eq_abs, le_div_iff₀ (Real.sqrt_pos.mpr hd),mul_comm] at hy
  rw [hw u,hb u,zero_add d,Real.toNNReal_zero,hw0]
  convert (abs_add_le (√d * bridgeWindow h 0 d ω u) (u.val * (W d.toNNReal ω-q))).trans
    ((add_le_add (show |√d * bridgeWindow h 0 d ω u| ≤ e/2 by
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]; exact hy)
      (show |u.val*(W d.toNNReal ω-q)| ≤ e/2 by
        rw [abs_mul,abs_of_nonneg u.property.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) u.property.2).trans hq')).trans
      (add_halves e).le) using 2
  ring

private theorem grid_control {W f : ℝ → ℝ} {n : ℕ} {d e : ℝ} (hd : 0 < d)
    (he : 0 < e) (h0 : W 0 = f 0)
    (osc : ∀ x y, 0 ≤ x → x ≤ y → y ≤ n*d → y-x ≤ d → |f y-f x| ≤ 1/4)
    (hs : ∀ i : Fin n, ∀ u : I, |W (i*d + d*u.val)-W (i*d) -
      u.val*(f (i*d+d) - f (i*d))| ≤ e) :
    ∀ t, 0 ≤ t → t ≤ n*d → |W t - f t| ≤ n*e + 1/2 := by
  suffices h : ∀ k : ℕ, k ≤ n → |W (k*d) - f (k*d)| ≤ k*e ∧
      ∀ t, 0 ≤ t → t ≤ k*d → |W t - f t| ≤ k*e + 1/2 from (h n le_rfl).2
  intro k hk
  induction k with
  | zero =>
    constructor
    · simp [h0]
    intro t ht ht'
    have ht0 : t = 0 := by simpa using ht.antisymm' (by simpa using ht')
    norm_num [ht0,h0]
  | succ k ih =>
    obtain ⟨hprev,hband⟩ := ih (by omega)
    have hend := hs ⟨k,hk⟩ 1
    simp only [show (1 : I).val = 1 by rfl, mul_one, one_mul] at hend
    have hnext : (k:ℝ)*d+d ≤ n*d := by
      have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
      linarith [mul_le_mul_of_nonneg_right hk' hd.le]
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    constructor
    · exact abs_le.mpr ⟨by linarith [(abs_le.mp hend).1,(abs_le.mp hprev).1],
        by linarith [(abs_le.mp hend).2,(abs_le.mp hprev).2]⟩
    intro t ht ht'
    by_cases hle : t ≤ k*d
    · linarith [hband t ht hle]
    let u : I := ⟨(t-k*d)/d, div_nonneg (by linarith) hd.le,
      (div_le_iff₀ hd).mpr (by linarith)⟩
    have hu : k*d + d*u.val = t := by
      change k*d + d*((t-k*d)/d) = t
      rw [mul_div_cancel₀ _ hd.ne']; ring
    have hmid := hs ⟨k,hk⟩ u
    rw [hu] at hmid
    have hr := osc (k*d) (k*d+d) (by positivity) (by linarith) hnext (by linarith)
    have hu' : |u.val*(f (k*d+d)-f (k*d))| ≤ 1/4 := by
      rw [abs_mul,abs_of_nonneg u.property.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) u.property.2).trans hr
    have ht'' := osc (k*d) t (by positivity) (by linarith) (by linarith) (by linarith)
    obtain ⟨h1,h2⟩ := abs_le.mp hprev
    obtain ⟨h3,h4⟩ := abs_le.mp hmid
    obtain ⟨h5,h6⟩ := abs_le.mp hu'
    obtain ⟨h7,h8⟩ := abs_le.mp ht''
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem support_grid (h : IsBrownianReal W P) {n : ℕ} {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (f : ℝ → ℝ) (hf : f 0 = 0)
    (osc : ∀ x y, 0 ≤ x → x ≤ y → y ≤ n*d → y-x ≤ d → |f y-f x| ≤ 1/4) :
    ∃ p : ℝ, 0 < p ∧ ∀ a : ℝ, 0 ≤ a → p ≤ P.real {ω | ∀ t, 0 ≤ t → t ≤ n*d →
      |W (a+t).toNNReal ω - W a.toNNReal ω - f t| ≤ n*e + 1/2} := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let U (i : Fin n) := step (f (i*d+d)-f (i*d)) e
  have hm (i : Fin n) : MeasurableSet (U i) := measurable_step _ _
  let b (i : Fin n) := P.real (windowMk h 0 d ⁻¹' U i)
  refine ⟨∏ i, b i, Finset.prod_pos fun i _ =>
    ENNReal.toReal_pos (step_pos h hd he _).ne' (measure_ne_top _ _), ?_⟩
  intro a ha
  let start (i : Fin n) := a+i*d
  have hs : ∀ i j, i ≠ j → start i+d ≤ start j ∨ start j+d ≤ start i := by
    intro i j hij
    have hlt (i j : Fin n) (hij : i < j) : start i + d ≤ start j := by
      have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
      unfold start
      linarith [mul_le_mul_of_nonneg_right hij' hd.le]
    exact (lt_or_gt_of_ne hij).imp (hlt i j) (hlt j i)
  let E := ⋂ i ∈ Finset.univ, windowMk h (start i) d ⁻¹' U i
  have hp : P.real E = ∏ i, b i := by
    have hi := windowMk_indep h (fun _ => hd.le) hs
    rw [Measure.real_def]
    unfold E
    rw [hi.measure_inter_preimage_eq_mul _ (fun i _ => hm i),ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hstart : 0 ≤ start i := by unfold start; positivity
    unfold b
    rw [Measure.real_def,← Measure.map_apply (windowMk_meas _ _ _) (hm i),
      ← Measure.map_apply (windowMk_meas _ _ _) (hm i),
      windowMk_law h hstart hd,windowMk_law h le_rfl hd]
  rw [← hp]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_all_iff.mpr fun i => windowMk_ae h (start i) d] with ω hw
  intro hE
  refine grid_control (W := fun t => W (a+t).toNNReal ω - W a.toNNReal ω)
    hd he (by simp [hf]) osc ?_
  intro i u
  have hu := mem_iInter₂.mp hE i (Finset.mem_univ i) u
  rw [hw i] at hu
  simpa only [start,add_assoc,sub_sub_sub_cancel_right] using hu

/-- Uniform support in a tube of radius one for increments on any window. -/
theorem path_support (h : IsBrownianReal W P) {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    ∃ p : ℝ, 0 < p ∧ ∀ a : ℝ, 0 ≤ a → p ≤ P.real {ω | ∀ t, 0 ≤ t → t ≤ T →
      |W (a+t).toNNReal ω - W a.toNNReal ω - f t| ≤ 1} := by
  obtain ⟨η,hη,hm⟩ := (Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := T)).uniformContinuousOn_of_continuous hf.continuousOn))
      (1/4) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (T/η)
  have hn' := (div_pos hT hη).trans hn
  let d := T/n
  let e := (1/2)/(n:ℝ)
  have hd : 0 < d := div_pos hT hn'
  have he : 0 < e := div_pos (by norm_num) hn'
  have hd' : d < η := (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hη).mp hn])
  have hdT : (n:ℝ)*d = T := mul_div_cancel₀ _ hn'.ne'
  have he' : (n:ℝ)*e + 1/2 = 1 := by unfold e; rw [mul_div_cancel₀ _ hn'.ne',add_halves]
  have osc : ∀ x y, 0 ≤ x → x ≤ y → y ≤ n*d → y-x ≤ d → |f y-f x| ≤ 1/4 := by
    intro x y hx hxy hy h
    rw [hdT] at hy
    rw [← Real.dist_eq]
    exact (hm y ⟨hx.trans hxy,hy⟩ x ⟨hx,hxy.trans hy⟩
      (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)]; exact h.trans_lt hd')).le
  simpa only [hdT,he'] using support_grid h hd he f h0 osc

/-- Three separated high peaks occur with positive probability uniformly
in the location of the block. -/
theorem success_probability {δ A : ℝ} (h : IsBrownianReal W P)
    (hd : 0 < δ) (hA : 2 < A) :
    ∃ p : ℝ, 0 < p ∧ ∀ a : ℝ, 0 ≤ a → p ≤ P.real {ω | Success (path W ω) a δ A} := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨p,hp,hp'⟩ := path_support h (show 0 < 26*δ by positivity)
    (target_continuous δ A) (target_zero hd hA)
  refine ⟨p,hp,fun a ha => (hp' a ha).trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  intro ω hω
  apply tube hd hA
  intro t ht ht'
  convert hω t ht ht' using 2
  unfold path
  ring

end OracleCount.Knot.Free
