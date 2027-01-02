module

public import PseudoRegular.BridgePositive
public import PseudoRegular.BridgeRobust
public import PseudoRegular.BridgeWindowExterior
public import PseudoRegular.ExteriorSuccess
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {k : ℕ}

/-- A uniform bound on a Brownian path over a finite interval has positive probability. -/
theorem brownian_small_on_interval (h : IsBrownianReal W P) {r H : ℝ}
    (hH : 0 < H) (hr : 0 < r) :
    ∃ S, MeasurableSet S ∧ 0 < P.real S ∧
      ∀ᵐ ω ∂P, ω ∈ S → ∀ t ∈ Icc 0 H, |W t.toNNReal ω| ≤ r := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨windowMk h 0 H ⁻¹' Metric.ball 0 r, windowMk_meas h 0 H measurableSet_ball, ?_, ?_⟩
  · rw [measureReal_def, ← Measure.map_apply (windowMk_meas h 0 H) measurableSet_ball,
      windowMk_law h le_rfl hH, Measure.map_apply (by fun_prop) measurableSet_ball]
    have hp := sqrt_pos.mpr hH
    refine ENNReal.toReal_pos (lt_of_lt_of_le (brownian_small_ball h (div_pos hr hp))
      (measure_mono ?_)).ne' (measure_ne_top _ _)
    intro x hx
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hp] at *
    exact (lt_div_iff₀' hp).mp hx
  · filter_upwards [windowMk_ae h 0 H,h.eval_zero_ae_eq_zero] with ω hw h0 hS t ht
    let u : I := ⟨t/H, div_nonneg ht.1 hH.le, (div_le_one hH).mpr ht.2⟩
    have hs : ‖windowMk h 0 H ω‖ < r := by simpa using hS
    have hu := ((windowMk h 0 H ω).norm_coe_le_norm u).trans hs.le
    simpa [Real.norm_eq_abs,hw,h0,u,mul_div_cancel₀ _ hH.ne'] using hu

private theorem use_ae_subset {S : Set Ω} {f : Ω → Prop} (hm : MeasurableSet S)
    (h : ∀ᵐ ω ∂P, ω ∈ S → f ω) :
    ∃ E, MeasurableSet E ∧ P.real S = P.real E ∧ ∀ ω ∈ E, f ω := by
  obtain ⟨N,hn,hmN,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨S \ N, hm.diff hmN, ?_, fun ω hω => by
    by_contra ha
    exact hω.2 (hn (show ¬ (ω ∈ S → f ω) from fun he => ha (he hω.1)))⟩
  unfold Measure.real
  rw [measure_sdiff_null hN]

private theorem guarded_samples (h : IsBrownianReal W P) {r H : ℝ}
    (hH : 0 < H) (hr : 0 < r) (D : Set ℝ) [Nonempty D] (hd : D ⊆ Icc 0 H)
    {κ : Type*} [Countable κ] (t : κ → ℝ) (ht : ∀ i, t i ∈ D)
    (hdense : ∀ n, ∃ i, t i = (denseSeq D n).val) :
    ∃ y : Ω → κ → ℝ, Measurable y ∧ (fun ω i => W (t i).toNNReal ω) =ᵐ[P] y ∧
      0 < P.real {ω | ∀ i, |y ω i| ≤ r} ∧
      ∀ᵐ ω ∂P, (∀ i, |y ω i| ≤ r) → ∀ s ∈ D, |W s.toNNReal ω| ≤ r := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hy : AEMeasurable (fun ω i => W (t i).toNNReal ω) P :=
    AEMeasurable.of_eval fun _ => (h.hasLaw_eval _).aemeasurable
  refine ⟨hy.mk _, hy.measurable_mk, hy.ae_eq_mk, ?_, ?_⟩
  · obtain ⟨S,_,hp,hs⟩ := brownian_small_on_interval h hH hr
    refine hp.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [hy.ae_eq_mk, hs] with ω he hsω hω i
    rw [← he]
    exact hsω hω _ (hd (ht i))
  · filter_upwards [hy.ae_eq_mk, h.cont] with ω he hc hs s hs'
    have hcl : IsClosed {x : D | |W x.val.toNNReal ω| ≤ r} :=
      isClosed_le (hc.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).abs
        continuous_const
    refine closure_minimal ?_ hcl (denseRange_denseSeq D ⟨s,hs'⟩)
    rintro _ ⟨n,rfl⟩
    obtain ⟨i,hi⟩ := hdense n
    have hu := hs i
    rw [← he] at hu
    change |W (t i).toNNReal ω| ≤ r at hu
    rwa [hi] at hu

private theorem guard_times {a : ChainRow k → ℝ} {d H : ℝ} (hd : 0 < d)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i+d ≤ H)
    (hs : ∀ i j, i ≠ j → a i+d ≤ a j ∨ a j+d ≤ a i)
    (i : ChainRow k) (b : Bool) :
    let s := if b then a i+d else a i
    s ∈ Icc 0 H ∧ ∀ j, s ≤ a j ∨ a j+d ≤ s := by
  dsimp only
  constructor
  · split <;> constructor <;> linarith [ha i,hb i]
  intro j
  by_cases hij : i = j
  · subst j
    split <;> simp
  rcases hs i j hij with hj | hj
  · left
    split <;> linarith
  · right
    split <;> linarith

private theorem bridge_midpoint (h : IsBrownianReal W P) (a : ChainRow k → ℝ)
    {d δ L : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hL : 0 < L) (c : ℝ) :
    ∀ᵐ ω ∂P, pinnedPaths (fun i => (c + W (a i).toNNReal ω) / √d)
        (fun i => (c + W (a i+d).toNNReal ω) / √d) (fun i => bridgeWindow h (a i) d ω)
        ∈ chainRobust k δ L 0 →
      ∃ u : ChainRow k → I, midpointTimes u ∧
        ∀ i, c + W (a i + d*(u i).val).toNNReal ω = 0 := by
  have he := ae_all_iff.mpr (fun i => bridgeWindow_interpolation h (a i) hd)
  filter_upwards [he] with ω heω hx
  have hz : permittedShift δ L (0 : ChainPaths k) := by
    intro i
    simp only [Pi.zero_apply, zero_apply, sub_zero, abs_zero]
    exact ⟨fun _ => hδ.le, fun _ _ => mul_nonneg hL.le (abs_nonneg _)⟩
  obtain ⟨u,hu,hu'⟩ := hx _ hz
  refine ⟨u,hu.1,fun i => ?_⟩
  have hi := abs_nonpos_iff.mp (hu' i)
  simp only [pinnedPaths,Pi.zero_apply,zero_apply,
    ContinuousMap.coe_mk,sub_zero] at hi
  rw [heω i]
  have hs := sqrt_pos.mpr hd
  field_simp at hi
  linarith

set_option maxHeartbeats 500000 in
/-- Window hits may be required to have exact midpoint relations in local
coordinates. Outside the open windows the path stays strictly positive. -/
theorem guard_hit (h : IsBrownianReal W P) {a : ChainRow k → ℝ} {d H : ℝ}
    (hd : 0 < d) (hH : 0 < H) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i+d ≤ H)
    (hs : ∀ i j, i ≠ j → a i+d ≤ a j ∨ a j+d ≤ a i) :
    ∃ p : ℝ, 0 < p ∧ ∀ c : ℝ, √d/4 ≤ c → c ≤ √d/2 →
      ∃ E, MeasurableSet E ∧ p ≤ P.real E ∧ ∀ ω ∈ E,
        (∃ u : ChainRow k → I, midpointTimes u ∧
          ∀ i, c + W (a i + d*(u i).val).toNNReal ω = 0) ∧
        (∀ t ∈ Icc 0 H, (∀ i, t ≤ a i ∨ a i+d ≤ t) → 0 < c + W t.toNNReal ω) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let D := {t : ℝ | t ∈ Icc 0 H ∧ ∀ i, t ≤ a i ∨ a i+d ≤ t}
  let : Nonempty D := ⟨⟨0, ⟨le_rfl,hH.le⟩, fun i => Or.inl (ha i)⟩⟩
  let κ := ℕ ⊕ (ChainRow k × Bool)
  let t : κ → ℝ := Sum.elim (fun n => (denseSeq D n).val)
    (fun p => if p.2 then a p.1+d else a p.1)
  have ht : ∀ i, t i ∈ D := by
    rintro (i|⟨i,b⟩)
    · exact (denseSeq D i).property
    · exact guard_times hd ha hb hs i b
  have hsqrt := sqrt_pos.mpr hd
  obtain ⟨y,hy,he,hp,hguard⟩ := guarded_samples h hH
    (by positivity : 0 < √d/8) D (fun _ ht => ht.1) t ht (fun n => ⟨.inl n,rfl⟩)
  let A₀ := {v : κ → ℝ | ∀ i, |v i| ≤ √d/8}
  let A := y ⁻¹' A₀
  have hA₀ : MeasurableSet A₀ := by
    simp only [A₀,ofPred_forall]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le (by fun_prop : Measurable (fun x : κ → ℝ => |x i|)) measurable_const)
  have hA : MeasurableSet[MeasurableSpace.comap y inferInstance] A := ⟨A₀,hA₀,rfl⟩
  let z : Ω → ChainPaths k := fun ω i => bridgeWindow h (a i) d ω
  have hz : Measurable z := Measurable.of_eval fun i => bridgeWindow_meas h _ _
  have hi : IndepFun y z P :=
    (bridgeWindow_exterior h (d := fun _ => d) (t := t) ha (fun _ => hd.le)
      (fun i j => (ht j).2 i)).symm.congr he EventuallyEq.rfl
  have hlaw : P.map z =
      Measure.pi (fun _ : ChainRow k => (P.map (windowMk h 0 1)).map unitBridge) := by
    rw [windowMk_unitLaw]
    exact bridgeWindow_product h ha (fun _ => hd) hs
  obtain ⟨δ,L,q,hδ,hL,hq,hbnd⟩ := bridge_robust h k
  refine ⟨q * P.real A, mul_pos hq hp, fun c hc hc' => ?_⟩
  let f (v : κ → ℝ) (b : Bool) (i : ChainRow k) := (c + v (.inr (i,b))) / √d
  let B := {p : (κ → ℝ) × ChainPaths k |
    pinnedPaths (f p.1 false) (f p.1 true) p.2 ∈ chainRobust k δ L 0}
  have hm : MeasurableSet B := by
    have hg : Continuous (fun p : (κ → ℝ) × ChainPaths k =>
        ((f p.1 false, f p.1 true),p.2)) := by unfold f; fun_prop
    exact (pinnedPaths_continuous.comp hg).measurable chainRobust_closed.measurableSet
  let F := (fun ω => (y ω,z ω)) ⁻¹' B
  have hF : MeasurableSet F := (hy.prodMk hz) hm
  have hprob : q * P.real A ≤ P.real (A ∩ F) := by
    refine exterior_success hy hz hi hA hm hq.le ?_ (Eventually.of_forall fun _ h => h)
    rw [hlaw]
    filter_upwards with ω hω
    have hh (b : Bool) (i : ChainRow k) : |f (y ω) b i| ≤ 1 := by
      unfold f
      rw [abs_div,abs_of_pos hsqrt,div_le_one hsqrt,abs_le]
      have hv := abs_le.mp (show |y ω (.inr (i,b))| ≤ √d/8 from hω _)
      constructor <;> linarith
    exact hbnd.pinned (f (y ω) false) (f (y ω) true) (hh false) (hh true)
  suffices hevent : ∀ᵐ ω ∂P, ω ∈ A ∩ F →
      (∃ u : ChainRow k → I, midpointTimes u ∧
        ∀ i, c + W (a i + d*(u i).val).toNNReal ω = 0) ∧
      ∀ s ∈ Icc 0 H, (∀ i, s ≤ a i ∨ a i+d ≤ s) → 0 < c + W s.toNNReal ω by
    obtain ⟨E,hE,heq,hgood⟩ := use_ae_subset ((hy hA₀).inter hF) hevent
    exact ⟨E,hE,hprob.trans_eq heq,hgood⟩
  filter_upwards [he,hguard,bridge_midpoint h a hd hδ hL c] with ω heω hgω hhω hω
  constructor
  · apply hhω
    have hx : pinnedPaths (f (y ω) false) (f (y ω) true) (z ω) ∈
        chainRobust k δ L 0 := hω.2
    rw [← heω] at hx
    exact hx
  · intro s hs₁ hs₂
    have hv := abs_le.mp (hgω hω.1 s ⟨hs₁,hs₂⟩)
    linarith

end OracleCount.PseudoRegular
