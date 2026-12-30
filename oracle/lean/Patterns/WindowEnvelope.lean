module
public import Patterns.WindowStage
public import PseudoRegular.BridgePositive
import Mathlib.Tactic

/-! # A uniform envelope about an arbitrary Brownian time

See oracle/notes/split-patterns.md, section 7.2. Invert time and
shift by one. A small ball on [0,1] then controls the entire half-line
with linearly increasing tolerance. Reverse the past and use the
independence of the future increments.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

open PseudoRegular TopologicalSpace

private theorem pre : IsPreBrownianReal motion wiener :=
  wiener_brownian.toIsPreBrownianReal

private theorem same_law {X : ℝ≥0 → Path → ℝ}
    (h : IsPreBrownianReal X wiener) (hm : ∀ t, Measurable (X t)) :
    wiener.map (fun W t => X t W) = wiener.map (fun W t => motion t W) := by
  have project {Y : ℝ≥0 → Path → ℝ} (hy : IsPreBrownianReal Y wiener)
      (hy' : ∀ t, Measurable (Y t)) :
      IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ) (wiener.map (fun W t => Y t W))
        BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict (Measurable.of_eval hy')]
    exact (hy.hasLaw I).map_eq
  exact IsProjectiveLimit.unique (project h hm)
    (project pre (fun _ => ContinuousMap.measurable_eval _))

private def rev (b t : ℝ≥0) (W : Path) :=
  motion (max b t) W - motion (b-t) W

private theorem reverse_pre (b : ℝ≥0) : IsPreBrownianReal (rev b) wiener := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t => ?_) (fun s t hst => ?_)
  · apply pre.isGaussianProcess.of_isGaussianProcess
    intro t
    refine ⟨{max b t,b-t},
      { toFun := fun x => x ⟨max b t,by simp⟩ - x ⟨b-t,by simp⟩
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp; ring },fun _ => rfl⟩
  · unfold rev
    rw [integral_sub (pre.integrable_eval _) (pre.integrable_eval _),
      pre.integral_eval,pre.integral_eval,sub_zero]
  · unfold rev
    have h1 : b-t ≤ b-s := tsub_le_tsub_left hst b
    have h2 : b-s ≤ max b s := tsub_le_self.trans (le_max_left _ _)
    have h3 : max b s ≤ max b t := max_le_max le_rfl hst
    rw [covariance_fun_sub_fun_sub]
    · simp only [pre.covariance_fun_eval,min_eq_left h3,min_eq_right (h1.trans h2),
        min_eq_left (h2.trans h3),min_eq_right h1,NNReal.coe_max]
      rcases le_total s b with h|h
      · rw [NNReal.coe_sub h,max_eq_left (show (s:ℝ) ≤ b from h)]
        ring
      · simp [tsub_eq_zero_of_le h,max_eq_right (show (b:ℝ) ≤ s from h)]
    all_goals exact (pre.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

private def tube (ε : ℝ) (f : ℝ≥0 → ℝ≥0) : Set (ℝ≥0 → ℝ) :=
  {x | ∀ i : ℕ, |x (f (denseSeq ℝ≥0 i))| ≤ ε*(1+(denseSeq ℝ≥0 i : ℝ))}

private theorem tube_meas (ε : ℝ) (f : ℝ≥0 → ℝ≥0) : MeasurableSet (tube ε f) := by
  simp only [tube,ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le
    (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const

private theorem tube_mem {f : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ}
    (hf : Continuous f) (hx : Continuous x) (h : x ∈ tube ε f) (t : ℝ≥0) :
    |x (f t)| ≤ ε*(1+(t:ℝ)) := by
  apply (denseRange_denseSeq ℝ≥0).induction_on t
    (p := fun y => |x (f y)| ≤ ε*(1+(y:ℝ))) _ h
  exact isClosed_le (by fun_prop) (by fun_prop)

private def invInc (t : ℝ≥0) (W : Path) : ℝ :=
  ((1+t : ℝ≥0) : ℝ) * motion (1/(1+t)) W - (↑(1:ℝ≥0) : ℝ) * motion (1/1) W

private theorem tube_pos (he : 0 < ε) :
    0 < wiener ((fun W t => motion t W) ⁻¹' tube ε id) := by
  have h : IsPreBrownianReal invInc wiener := pre.inv.shift 1
  have hm (t) : Measurable (invInc t) := by unfold invInc motion; fun_prop
  rw [← Measure.map_apply (Measurable.of_eval (fun t => show Measurable (motion t) from
    ContinuousMap.measurable_eval _)) (tube_meas _ _),← same_law h hm,
    Measure.map_apply (Measurable.of_eval hm) (tube_meas _ _)]
  have hb : IsBrownianReal motion wiener := wiener_brownian
  have hs := brownian_small_ball hb (half_pos he)
  rw [← windowMk_unitLaw hb,Measure.map_apply (windowMk_meas _ _ _) measurableSet_ball] at hs
  refine lt_of_lt_of_le hs (measure_mono_ae ?_)
  filter_upwards [windowMk_ae hb 0 1,pre.eval_zero_ae_eq_zero] with W hw h0
  intro hW i
  have hn : ‖windowMk hb 0 1 W‖ < ε/2 := by simpa using hW
  have small (t : ℝ≥0) (ht : t ≤ 1) : |motion t W| ≤ ε/2 := by
    let u : unitInterval := ⟨t,t.coe_nonneg,ht⟩
    have hu := ((windowMk hb 0 1 W).norm_coe_le_norm u).trans hn.le
    simpa only [Real.norm_eq_abs,hw,one_mul,zero_add,toNNReal_zero,h0,sub_zero,
      u,Real.toNNReal_coe] using hu
  let t := denseSeq ℝ≥0 i
  change |invInc t W| ≤ ε*(1+(t:ℝ))
  have hi : 1/(1+t) ≤ (1:ℝ≥0) := by rw [div_le_iff₀ (by positivity)]; simp
  unfold invInc
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (NNReal.coe_nonneg _),NNReal.coe_one,one_mul,div_one,
    NNReal.coe_add,NNReal.coe_one]
  nlinarith [small 1 le_rfl,mul_le_mul_of_nonneg_left (small _ hi)
    (by positivity : 0 ≤ 1+(t:ℝ)),t.coe_nonneg]

/-- This bound also controls long leaves with a remote endpoint. -/
def Flat (ε c : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, |w x - w c| ≤ ε * (1 + |x-c|)

private def past (b : ℝ≥0) (x : Iic b → ℝ) (t : ℝ≥0) :=
  x ⟨b,le_rfl⟩ - x ⟨b-t,show b-t ≤ b from tsub_le_self⟩

private theorem past_law (b : ℝ≥0) :
    wiener.map (fun W => past b (fun t => motion t W)) =
    wiener.map (fun W t => motion (min b t) W) := by
  let f : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun x t => x (min b t)
  have hm : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hr (t) : Measurable (rev b t) := by unfold rev motion; fun_prop
  have h := congrArg (Measure.map f) (same_law (reverse_pre b) hr)
  rw [Measure.map_map hm (Measurable.of_eval hr),Measure.map_map hm
    (Measurable.of_eval fun t => show Measurable (motion t) from ContinuousMap.measurable_eval _)] at h
  refine Eq.trans ?_ h
  apply congrArg (Measure.map · wiener)
  funext W t
  simp only [Function.comp_apply,f,rev,past,max_eq_left (min_le_left b t)]
  rcases le_total b t with h|h
  · rw [min_eq_left h,tsub_self,tsub_eq_zero_of_le h]
  · rw [min_eq_right h]

private theorem both (he : 0 < ε) (b : ℝ≥0) :
    ∃ E : Set Path, MeasurableSet E ∧
      wiener ((fun W t => motion t W) ⁻¹' tube ε id) ^ 2 ≤ wiener E ∧
      ∀ W ∈ E, ∀ t : ℝ≥0, |motion t W - motion b W| ≤ ε*(1+|(t:ℝ)-b|) := by
  let F := fun (W : Path) (t : ℝ≥0) => motion (b+t) W - motion b W
  let G := fun (W : Path) => past b (fun t => motion t W)
  have hf (t) : Measurable (fun W => F W t) := by unfold F motion; fun_prop
  have hg (t) : Measurable (fun W => G W t) := by unfold G past motion; fun_prop
  have hind : IndepFun F G wiener := (pre.indepFun_shift b).comp measurable_id
    (Measurable.of_eval fun t => (measurable_pi_apply _).sub (measurable_pi_apply _))
  let U := tube ε id
  have hu := tube_meas ε id
  refine ⟨F ⁻¹' U ∩ G ⁻¹' U, (hu.preimage (Measurable.of_eval hf)).inter
    (hu.preimage (Measurable.of_eval hg)),?_,?_⟩
  · have hm (t) : Measurable (motion t) := ContinuousMap.measurable_eval _
    rw [hind.measure_inter_preimage_eq_mul U U hu hu, pow_two,
      ← Measure.map_apply (Measurable.of_eval hf) hu,← Measure.map_apply (Measurable.of_eval hg) hu,
      show wiener.map F = _ from same_law (pre.shift b) hf,
      show wiener.map G = _ from past_law b,
      Measure.map_apply (Measurable.of_eval hm) hu, Measure.map_apply
        (Measurable.of_eval fun t => hm (min b t)) hu]
    refine mul_le_mul' le_rfl (measure_mono ?_)
    intro W hW i
    have hw := tube_mem continuous_id (x := fun t => motion t W)
      (by unfold motion; fun_prop) hW (min b (denseSeq ℝ≥0 i))
    exact hw.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (show ((min b (denseSeq ℝ≥0 i) : ℝ≥0) : ℝ) ≤ _ from
        NNReal.coe_le_coe.mpr (min_le_right _ _))) he.le)
  · rintro W ⟨hF,hG⟩ t
    rcases le_total b t with h|h
    · have h' := tube_mem continuous_id (x := F W) (by unfold F motion; fun_prop) hF (t-b)
      simpa only [F,id,add_tsub_cancel_of_le h,NNReal.coe_sub h,
        abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ) ≤ t from h))] using h'
    · have h' := tube_mem continuous_id (x := G W) (by unfold G past motion; fun_prop) hG (b-t)
      rw [abs_sub_comm,abs_sub_comm (t:ℝ) b,abs_of_nonneg (sub_nonneg.mpr (show (t:ℝ) ≤ b from h))]
      simpa only [G,past,id,tsub_tsub_cancel_of_le h,NNReal.coe_sub h] using h'

theorem envelope (he : 0 < ε) : ∃ p > (0:ℝ), ∀ c : ℝ, 0 ≤ c →
    ∃ E : Set Path, MeasurableSet E ∧ p ≤ wiener.real E ∧
      ∀ W ∈ E, Flat ε c (trajectory W) := by
  let A := (fun W t => motion t W) ⁻¹' tube ε id
  refine ⟨(wiener A ^ 2).toReal,ENNReal.toReal_pos (pow_ne_zero 2 (tube_pos he).ne')
    (by finiteness),?_⟩
  intro c hc
  obtain ⟨E,hm,hp,hh⟩ := both he c.toNNReal
  refine ⟨E,hm,ENNReal.toReal_mono (measure_ne_top _ _) hp,?_⟩
  intro W hW x
  have h := hh W hW x.toNNReal
  rw [Real.coe_toNNReal _ hc] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) he.le)
  by_cases hx : 0 ≤ x
  · rw [Real.coe_toNNReal _ hx]
  · rw [Real.toNNReal_of_nonpos (le_of_not_ge hx), NNReal.coe_zero]
    rw [abs_of_nonpos (by linarith : (0:ℝ)-c ≤ 0),abs_of_nonpos (by linarith : x-c ≤ 0)]
    linarith

#print axioms envelope

end OracleCount.Patterns.Window
