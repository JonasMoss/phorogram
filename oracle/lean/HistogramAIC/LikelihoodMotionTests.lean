module
public import HistogramAIC.LikelihoodRecordTransfer
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

/-! Smooth tests for the scheduled motions on fixed sample sizes.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair

open Growth MeasureTheory

namespace MotionTest

variable {m n : ℕ}

/-- The extra unit in the smooth test bound absorbs uniform approximation error. -/
theorem smooth_test {μ ν : Measure (Sample m)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ}
    (test : ∀ g : Sample m → ℝ, ContDiff ℝ 1 g → (∀ x, |g x| ≤ 2) →
      |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ B)
    {f : Sample m → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε he
  let δ := min 1 (ε/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hi : Integrable f (μ+ν) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  obtain ⟨u,hu,iu⟩ := hi.exists_boundedContinuous_integral_sub_le hd
  let v := fun x => max (-1) (min 1 (u x))
  have hv : Continuous v := by unfold v; fun_prop
  obtain ⟨g,hg,close,_⟩ := hv.exists_contDiff_approx 1 continuous_const (fun _ => hd)
  have gb (x) : |g x| ≤ 2 := by
    have h := close x
    rw [Real.dist_eq] at h
    have h₁ : -1 ≤ v x := le_max_left _ _
    have h₂ : v x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    exact abs_le.mpr (by constructor <;> linarith [abs_lt.mp h,show δ ≤ 1 from min_le_left _ _])
  have hc (x) : ‖f x-g x‖ ≤ ‖f x-u x‖+δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (v x) _).trans (add_le_add ?_ ?_)
    · have hx := abs_le.mp (hb x)
      simp only [Real.norm_eq_abs,v,max_def,min_def]
      have h₁ := le_abs_self (f x - u x)
      have h₂ := neg_le_abs (f x - u x)
      split_ifs <;> exact abs_le.mpr (by constructor <;> linarith)
    rw [← dist_eq_norm,dist_comm]
    exact (close x).le
  have err (ρ : Measure (Sample m)) [IsProbabilityMeasure ρ] (hρ : ρ ≤ μ+ν) :
      |(∫ x, f x ∂ρ) - ∫ x, g x ∂ρ| ≤ δ+δ := by
    have i₁ := hi.mono_measure hρ
    have i₂ := bounded_int (μ:=ρ) hg.continuous.measurable gb
    have i₃ := (i₁.sub (iu.mono_measure hρ)).norm
    rw [← integral_sub i₁ i₂,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (i₁.sub i₂).norm (i₃.add (integrable_const δ)) hc).trans ?_)
    simp only [Pi.add_apply]
    rw [integral_add i₃ (integrable_const δ),integral_const,probReal_univ,one_smul]
    exact add_le_add_left ((integral_mono_measure hρ (ae_of_all _ fun _ => norm_nonneg _)
      (hi.sub iu).norm).trans hu) _
  have a := err μ (Measure.le_add_right le_rfl)
  have b := err ν (Measure.le_add_left le_rfl)
  have t := test g hg gb
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp a,abs_le.mp b,abs_le.mp t,
    show δ ≤ ε/4 from min_le_right _ _])


variable [NeZero n] (A : Config n) (d : Fin 2) (i : Activation.Block n)

def localSample (X : Sample m) := decode n (record i (draw m X))
def evolve (t : ℝ) (X : Sample m) :=
  (transport A d i (localSample i X)).motion (localSample i X) t ∘ X

def velocity (X : Sample m) : Sample m :=
  fun k => (transport A d i (localSample i X)).velocity (localSample i X,X k)

theorem restart (Y : Sample n) (t : ℝ) :
    transport A d i ((transport A d i Y).motion Y t ∘ Y) = transport A d i Y := by
  fin_cases d
  · exact Broad.restart (groupSize n) (cutoff n) ((equal_blocks _).2 i).le A.h.base.floor_pos Y t
  · exact (cell A).restart Y (layout i) t

theorem decoded (X : Sample m) (t : ℝ) :
    localSample i (evolve A d i t X) =
      (transport A d i (localSample i X)).motion (localSample i X) t ∘ localSample i X := by
  let Y := localSample i X
  let D := transport A d i Y
  exact (D.decode_shift (stops A d i Y) (draw m X) t).trans (D.sample_eq Y t).symm

theorem zero (X : Sample m) : evolve A d i 0 X = X :=
  funext fun _ => (transport A d i (localSample i X)).zero _ _

theorem add (X : Sample m) (s t : ℝ) :
    evolve A d i t (evolve A d i s X) = evolve A d i (s+t) X := by
  funext k
  unfold evolve
  change (transport A d i (localSample i (evolve A d i s X))).motion
    (localSample i (evolve A d i s X)) t _ = _
  rw [decoded,restart]
  exact (transport A d i (localSample i X)).add _ _ _ _

theorem deriv (X : Sample m) (t : ℝ) :
    HasDerivAt (fun s => evolve A d i s X) (velocity A d i (evolve A d i t X)) t := by
  apply Iff.mpr hasDerivAt_pi
  intro k
  unfold velocity
  rw [decoded,restart,Transport.sample_eq]
  exact (transport A d i (localSample i X)).deriv _ _ _

omit [NeZero n] in
theorem local_meas : Measurable (localSample (m:=m) i) :=
  (decode_meas n).comp ((record_meas i).comp (measurable_draw m))

theorem select {β : Type} [MeasurableSpace β] (F : Transport n → Sample m → β)
    (hf : ∀ D, Measurable (F D)) :
    Measurable (fun X => F (transport A d i (localSample i X)) X) := by
  fin_cases d
  · exact Broad.select_meas (groupSize n) (cutoff n) ((equal_blocks _).2 i).le
      A.h.base.floor_pos F hf (local_meas i)
  · exact (cell A).select_transport n (layout (E:=A.E) i) F hf (local_meas i)

theorem measurable (t : ℝ) : Measurable (evolve (m:=m) A d i t) := by
  apply select A d i (fun D X => D.motion (localSample i X) t ∘ X)
  intro D
  exact Measurable.of_eval fun k =>
    ((D.jointBound.continuous t).snd.measurable.comp ((local_meas i).prodMk (measurable_pi_apply k)))

theorem velocity_meas : Measurable (velocity (m:=m) A d i) := by
  apply select A d i (fun D X k => D.velocity (localSample i X,X k))
  intro D
  exact Measurable.of_eval fun k =>
    D.lip.continuous.measurable.comp ((local_meas i).prodMk (measurable_pi_apply k))


theorem uniform_speed : ∃ M : ℝ, 0 ≤ M ∧ ∀ X : Sample m, ‖velocity A d i X‖ ≤ M := by
  fin_cases d
  · let D := fun k : ℕ => Broad.transport (plan n k (groupSize n) (cutoff n))
      ((equal_blocks _).2 i).le A.h.base.floor_pos
    let B := fun k => ((D k).bounded.choose:ℝ)
    have hb (k) : 0 ≤ B k := NNReal.coe_nonneg _
    refine ⟨∑ k ∈ Finset.range (n+1), B k,Finset.sum_nonneg (fun k _ => hb k),?_⟩
    intro X
    let Y := localSample i X
    let k := binCount Y (start i) (stop i)
    have hk : k ∈ Finset.range (n+1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Broad.count_le Y _ _))
    apply le_trans _ (Finset.single_le_sum (f:=B) (fun j _ => hb j) hk)
    exact (pi_norm_le_iff_of_nonneg (hb k)).mpr fun a => (D k).bounded.choose_spec (Y,X a)
  · let b := radius (cell A).cap/n
    have hb : 0 ≤ b := div_nonneg (radius_nonneg (cell A).large) (Nat.cast_nonneg _)
    refine ⟨b,hb,fun X => (pi_norm_le_iff_of_nonneg hb).mpr (fun a => ?_)⟩
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hb) (min_le_left _ _)⟩

def generator (g : Sample m → ℝ) (t : ℝ) (X : Sample m) :=
  let Y := evolve A d i t X
  fderiv ℝ g Y (velocity A d i Y)

theorem interchange {g : Sample m → ℝ} (hg : ContDiff ℝ 1 g) (hb : ∀ x, |g x| ≤ 2)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    Integrable (generator A d i g t) (iid m) ∧
    HasDerivAt (fun s => ∫ X, g (evolve A d i s X) ∂iid m)
      (∫ X, generator A d i g t X ∂iid m) t := by
  obtain ⟨M,hm,hM⟩ := uniform_speed (m:=m) A d i
  have hg' := hg.continuous_fderiv (by norm_num)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Sample m) (1+M*2)).exists_bound_of_continuousOn
    hg'.continuousOn
  have hmeas (s : ℝ) : Measurable (fun X : Sample m => g (evolve A d i s X)) :=
    hg.continuous.measurable.comp (measurable A d i s)
  have eval : Continuous (fun z : Sample m × Sample m => fderiv ℝ g z.1 z.2) :=
    (hg'.comp continuous_fst).clm_apply continuous_snd
  have hd : Measurable (generator A d i g t) :=
    eval.measurable.comp ((measurable A d i t).prodMk
      ((velocity_meas A d i).comp (measurable A d i t)))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s X => g (evolve A d i s X)) (F':=generator A d i g)
    (Icc_mem_nhds (by linarith [ht.1] : (-2:ℝ) < t) (by linarith [ht.2] : t < 2))
    (Eventually.of_forall fun s => (hmeas s).aestronglyMeasurable)
    (bounded_int (hmeas t) (fun X => hb _)) hd.aestronglyMeasurable ?_
    (integrable_const (K*M)) ?_
  · filter_upwards [linearLaw_pi_interior m] with X hX
    intro s hs
    have hx : ‖X‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
      rw [Real.norm_eq_abs,abs_of_pos (hX k).1]
      exact (hX k).2.le
    have ha := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (deriv A d i X u).hasDerivWithinAt)
      (fun u _ => hM _) (convex_Icc (-2:ℝ) 2) (by constructor <;> norm_num : (0:ℝ) ∈ Icc (-2:ℝ) 2) hs
    rw [zero,sub_zero,Real.norm_eq_abs] at ha
    have hy : evolve A d i s X ∈ Metric.closedBall 0 (1+M*2) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      linarith [norm_sub_norm_le (evolve A d i s X) X,mul_le_mul_of_nonneg_left
        (abs_le.mpr hs) hm]
    exact ((fderiv ℝ g _).le_opNorm _).trans (mul_le_mul (hK _ hy) (hM _) (norm_nonneg _)
      ((norm_nonneg _).trans (hK _ hy)))
  exact ae_of_all _ fun X s _ =>
    ((hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (deriv A d i X s))


def Flux (m : ℕ) (τ B : ℝ) : Prop :=
  ∀ g : Sample m → ℝ, ContDiff ℝ 1 g → (∀ x, |g x| ≤ 2) →
    ∀ t ∈ Icc (-τ) 0, |∫ X, generator A d i g t X ∂iid m| ≤ B

theorem fixed_size {τ B : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 1) (flux : Flux A d i m τ B) :
    Shift (iid m) (evolve A d i (-τ)) (B*τ) := by
  have hm := measurable (m:=m) A d i (-τ)
  refine ⟨hm,?_⟩
  intro f hf hb
  let ν := (iid m).map (evolve A d i (-τ))
  have : IsProbabilityMeasure ν := ⟨by unfold ν; rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable]
  refine smooth_test (ν:=ν) ?_ hf hb
  intro g hg gb
  unfold ν
  rw [integral_map hm.aemeasurable hg.continuous.aestronglyMeasurable]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (interchange A d i hg gb (show t ∈ Icc (-1:ℝ) 1 from
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)).2.hasDerivWithinAt (s:=Icc (-τ) 0))
    (fun t ht => by rw [Real.norm_eq_abs]; exact flux g hg gb t ht)
    (convex_Icc (-τ) 0) (left_mem_Icc.mpr (neg_nonpos.mpr hτ))
    (right_mem_Icc.mpr (neg_nonpos.mpr hτ))
  simpa only [zero,Real.norm_eq_abs,zero_sub,neg_neg,abs_of_nonneg hτ] using h

open ProbabilityTheory

def weight (n m : ℕ) := (poissonMeasure (n:ℝ≥0)).real {m}

omit [NeZero n] in
theorem mixture {f : Batch → ℝ} (hf : Measurable f) (hb : ∀ w, |f w| ≤ 1) :
    HasSum (fun m => weight n m * ∫ X, f (draw m X) ∂iid m) (∫ w, f w ∂law n) := by
  let E := fun m : ℕ => {w : Batch | w.1 = m}
  have hm (m) : MeasurableSet (E m) := measurable_size (measurableSet_singleton m)
  have hd : Pairwise (Function.onFun Disjoint E) :=
    fun u v h => Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)
  have h := hasSum_integral_iUnion hm hd
    ((bounded_int (μ:=law n) hf hb).integrableOn (s:=⋃ m, E m))
  rw [show (⋃ m, E m) = univ by ext w; simp [E],setIntegral_univ] at h
  exact h.congr_fun fun m => (poissonSample_integral (μ:=linearLaw) (r:=n) hf m).symm

theorem change {τ δ b : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    {B : ℕ → ℝ} (flux : ∀ m, Flux A d i m τ (B m))
    (avg : HasSum (fun m => weight n m * B m) b) (cost : b*τ ≤ δ) :
    Shift (law n) (move A d i (-τ)) δ := by
  have hm := measurable_move A d i (-τ)
  refine ⟨hm,?_⟩
  intro f hf hb
  have h := (mixture (n:=n) hf hb).sub
    (mixture (n:=n) (hf.comp hm) (fun w => hb (move A d i (-τ) w)))
  have le (m) : |weight n m * (∫ X, f (draw m X) ∂iid m) -
      weight n m * (∫ X, f (move A d i (-τ) (draw m X)) ∂iid m)| ≤ weight n m * B m * τ := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ weight n m from measureReal_nonneg),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((fixed_size A d i hτ hu (flux m)).2 (f ∘ draw m) (hf.comp (measurable_draw m))
        (fun X => hb _)) measureReal_nonneg
  exact (abs_le.mpr ⟨hasSum_le (fun m => (abs_le.mp (le m)).1) (avg.mul_right τ).neg h,
    hasSum_le (fun m => (abs_le.mp (le m)).2) h (avg.mul_right τ)⟩).trans cost

end MotionTest

namespace Tuning
variable {c M : ℝ} (T : Tuning c M)
open MotionTest

def FluxBudget : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (h : Scale n T.E)
    (ne : (MergePrice.mesh n T.V T.W M T.γ).Nonempty) d i,
    ∃ (B : ℕ → ℝ) (b : ℝ), (∀ m, Flux (config h T.D T.C T.P ne) d i m (duration n) (B m)) ∧
      HasSum (fun m => MotionTest.weight n m * B m) b ∧ b ≤ (n:ℝ)^(9/200:ℝ)

theorem changes (hf : T.FluxBudget) : T.Changes := by
  filter_upwards [hf,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1:ℝ)] with n hn hu
  intro inst h ne d i
  obtain ⟨B,b,hB,hb,le⟩ := hn h ne d i
  have hp : (0:ℝ) < n := by linarith
  have hd : 0 ≤ duration n := by unfold duration; positivity
  have he : duration n = (n:ℝ)^(-(3/50):ℝ) := by rw [duration,Real.rpow_neg hp.le,one_div]
  have hs : duration n ≤ 1 := by rw [he]; exact Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
  refine MotionTest.change _ _ _ hd hs
    hB hb ((mul_le_mul_of_nonneg_right le hd).trans ?_)
  rw [he,variationLimit]
  rw [← Real.rpow_add hp,show (9/200:ℝ) + -(3/50) = -(3/200) by norm_num]

theorem of_flux (hc : 0 < c) (hcM : c ≤ M) (hf : T.FluxBudget) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  T.of_changes hc hcM (T.changes hf)

end Tuning
end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
