module
public import Patterns.WindowEnvelope
public import PseudoRegular.BridgeWindowExterior
public import HaarRisk.KnotFreeSupport
public import PseudoRegular.TrialAmplify
import Mathlib.Tactic

/-! # Replace one Brownian bridge without changing the law

See oracle/notes/split-patterns.md, section 7.2. For each fixed window,
keep the exterior path including both endpoints. Fill the interior by
linear interpolation plus a fresh bridge. A finite list of windows
allows a path-dependent choice without a measurable selector.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

open PseudoRegular
local notation "I" => unitInterval
local notation "Bridge" => C(unitInterval, ℝ)
private theorem bm : IsBrownianReal motion wiener := wiener_brownian

def bridges := (wiener.map (brownianWindow motion 0 1)).map unitBridge

instance : IsProbabilityMeasure bridges := by
  have h : IsProbabilityMeasure (wiener.map (brownianWindow motion 0 1)) :=
    (Measure.isProbabilityMeasure_map_iff (brownianWindow_meas bm _ _)).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff unitBridge_meas.aemeasurable).mpr h

private def loc (a d t : ℝ) := if t ≤ a ∨ a+d ≤ t then t else a

private def exterior (a d : ℝ) (W : Path) (t : ℝ) := trajectory W (loc a d t)

private theorem exterior_meas (a d : ℝ) : Measurable (exterior a d) :=
  Measurable.of_eval fun _ => ContinuousMap.measurable_eval _

def fraction (a d t : ℝ) : I :=
  ⟨cap 0 1 ((t-a)/d),by unfold cap; constructor <;> grind⟩

def fill (a d : ℝ) (x : ℝ → ℝ) (z : Bridge) (t : ℝ) :=
  if t ≤ a ∨ a+d ≤ t then x t else
    (1-(fraction a d t).val)*x a + (fraction a d t).val*x (a+d) + √d*z (fraction a d t)

theorem fill_meas (a d : ℝ) :
    Measurable (fun p : (ℝ → ℝ) × Bridge => fill a d p.1 p.2) := by
  apply Measurable.of_eval
  intro t
  unfold fill
  have h1 (x : ℝ) : Measurable (fun p : (ℝ → ℝ) × Bridge => p.1 x) :=
    (measurable_pi_apply _).comp measurable_fst
  have h2 (u : I) : Measurable (fun p : (ℝ → ℝ) × Bridge => p.2 u) :=
    (ContinuousMap.measurable_eval _).comp measurable_snd
  split
  · exact h1 _
  · exact (((h1 _).const_mul _).add ((h1 _).const_mul _)).add ((h2 _).const_mul _)

theorem fill_out {d t : ℝ} {z : Bridge} (ht : t ≤ a ∨ a+d ≤ t) :
    fill a d w z t = w t := by simp [fill,ht]

private theorem reconstruct (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ W ∂wiener, fill a d (exterior a d W) (bridgeWindow bm a d W) = trajectory W := by
  filter_upwards [bridgeWindow_interpolation bm a hd] with W hw
  funext t
  by_cases h : t ≤ a ∨ a+d ≤ t
  · simp [fill,exterior,loc,h]
  push Not at h
  have ht : a + d * (fraction a d t).val = t := by
    have hh : 0 ≤ (t-a)/d := div_nonneg (by linarith) hd.le
    have hi : (t-a)/d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    simp only [fraction,cap,max_eq_right hh,min_eq_right hi,mul_div_cancel₀ _ hd.ne']
    ring
  have hx := hw (fraction a d t)
  rw [ht] at hx
  simp only [fill,not_le.mpr h.1,not_le.mpr h.2,or_self,ite_false,exterior,loc,
    le_refl,true_or,or_true,ite_true,trajectory,path]
  exact hx.symm

theorem fill_law (ha : 0 ≤ a) (hd : 0 < s) :
    (wiener.prod bridges).map (fun p => fill a s (trajectory p.1) p.2) =
      wiener.map trajectory := by
  have hi : IndepFun (exterior a s) (bridgeWindow bm a s) wiener := by
    have hin := bridgeWindow_exterior bm (a := fun _ : Unit => a) (d := fun _ => s)
      (t := loc a s) (fun _ => ha) (fun _ => hd.le) (by
        intro i j
        unfold loc
        split
        · assumption
        · exact Or.inl le_rfl)
    exact (hin.comp (measurable_pi_apply ()) measurable_id).symm
  let G := fun p : (ℝ → ℝ) × Bridge => fill a s p.1 p.2
  have hm : Measurable G := fill_meas _ _
  have he : (fun p : Path × Bridge => fill a s (trajectory p.1) p.2) =
      G ∘ Prod.map (exterior a s) id := by
    funext p t
    by_cases h : t ≤ a ∨ a+s ≤ t <;> simp [G,fill,exterior,loc,h]
  rw [he,← Measure.map_map hm ((exterior_meas _ _).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (exterior_meas _ _) measurable_id,Measure.map_id,
    show bridges = _ from (bridgeWindow_law bm ha hd).symm,
    ← hi.map_prod_eq_prod_map_map (exterior_meas _ _).aemeasurable
      (bridgeWindow_meas bm _ _).aemeasurable, Measure.map_map hm
      ((exterior_meas _ _).prodMk (bridgeWindow_meas bm _ _))]
  exact Measure.map_congr (reconstruct a hd)

#print axioms fill_law

def closeBridge (f : ℝ → ℝ) (ε : ℝ) : Set Bridge :=
  {z | ∀ u : I, |z u - f u.val| ≤ ε}

theorem bridge_support {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (h1 : f 1 = 0) (he : 0 < ε) : 0 < bridges.real (closeBridge f ε) := by
  have hm : MeasurableSet (closeBridge f ε) := by
    simp only [closeBridge,ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).measurableSet
  let d := (2/ε)^2
  have hd : 0 < d := by unfold d; positivity
  have hd' : √d * ε = 2 := by
    unfold d
    rw [Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2/ε),div_mul_cancel₀ _ he.ne']
  let F := fun t => √d * f (t/d)
  obtain ⟨p,hp,h⟩ := OracleCount.Knot.Free.path_support bm hd
    (f := F) (by unfold F; fun_prop) (by simp [F,h0])
  apply lt_of_lt_of_le hp
  apply (h 0 le_rfl).trans
  rw [measureReal_def,measureReal_def,show bridges = _ from (bridgeWindow_law bm le_rfl hd).symm,
    Measure.map_apply (bridgeWindow_meas _ _ _) hm]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [bridgeWindow_ae bm 0 d] with W hw
  intro hW u
  have hmid := hW (d*u.val) (mul_nonneg hd.le u.property.1)
    (mul_le_of_le_one_right hd.le u.property.2)
  have hend := hW d hd.le le_rfl
  have hi : F (d*u.val) = √d * f u.val := by simp [F,mul_div_cancel_left₀ _ hd.ne']
  have hj : F d = 0 := by simp [F,div_self hd.ne',h1]
  rw [hi] at hmid
  rw [hj,sub_zero] at hend
  change |bridgeWindow bm 0 d W u - f u.val| ≤ ε
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hd)
  rw [hd',← abs_of_pos (Real.sqrt_pos.mpr hd),← abs_mul,
    mul_sub,hw,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hd).ne']
  have he' := abs_le.mp hend
  have hu := u.property
  have hbound := mul_le_mul_of_nonneg_left he'.2 hu.1
  have hbound' := mul_le_mul_of_nonneg_left he'.1 hu.1
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hmid).1,(abs_le.mp hmid).2,hu.2]

#print axioms bridge_support

/-- If a finite list covers the good base paths, a single fresh bridge
suffices. Union over the possible windows before integrating. -/
theorem resample {F : Set (ℝ × ℝ)} (hf : F.Finite) {q p : ℝ}
    (hq : 0 < q) (hd : ∀ i ∈ F, 0 < i.2)
    {A : Set (ℝ → ℝ)} (ha : MeasurableSet A)
    {E : Set Path} (he : MeasurableSet E) (hm : p ≤ wiener.real E)
    (good : ∀ W ∈ E, ∃ i ∈ F, q ≤ bridges.real
      {z | fill (max 0 (c+i.1)) i.2 (trajectory W) z ∈ A}) :
    p*q ≤ (F.ncard:ℝ) * wiener.real (trajectory ⁻¹' A) := by
  classical
  let := hf.fintype
  let R (i : F) := fun y : Path × Bridge =>
    fill (max 0 (c+i.val.1)) i.val.2 (trajectory y.1) y.2
  have hr (i : F) : Measurable (R i) := (fill_meas _ _).comp
    ((trajectory_measurable.comp measurable_fst).prodMk measurable_snd)
  let B (i : F) := R i ⁻¹' A
  have hb (i) : MeasurableSet (B i) := ha.preimage (hr i)
  have heq (i : F) : (wiener.prod bridges).real (B i) = wiener.real (trajectory ⁻¹' A) := by
    unfold B
    rw [measureReal_def,measureReal_def,
      ← Measure.map_apply (hr i) ha,← Measure.map_apply trajectory_measurable ha]
    exact congrArg (fun ν : Measure (ℝ → ℝ) => (ν A).toReal)
      (fill_law (le_max_left _ _) (hd _ i.property))
  calc
    _ ≤ wiener.real E * q := mul_le_mul_of_nonneg_right hm hq.le
    _ ≤ (wiener.prod bridges).real (⋃ i, B i) := by
      apply exterior_lower he (MeasurableSet.iUnion hb) hq.le
      intro W hW
      obtain ⟨i,hi,h⟩ := good W hW
      exact h.trans (measureReal_mono fun z hz => show (W,z) ∈ ⋃ i, B i from mem_iUnion.mpr ⟨⟨i,hi⟩,hz⟩)
    _ ≤ ∑ i, (wiener.prod bridges).real (B i) := measureReal_iUnion_fintype_le _
    _ = _ := by simp [heq]

#print axioms resample

end OracleCount.Patterns.Window
