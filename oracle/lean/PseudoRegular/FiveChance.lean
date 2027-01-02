module

public import PseudoRegular.GuardHit
public import PseudoRegular.FivePattern
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Associate the first edge and its two vertices to the three middle windows.
The last edge and the last vertex supply one zero in each outer window. -/
private def fiveRow : Fin 5 ≃ ChainRow 2 where
  toFun := ![.inr 1,.inl 0,.inr 0,.inl 1,.inl 2]
  invFun := Sum.elim ![1,3,4] ![2,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro (i|i) <;> fin_cases i <;> rfl

private def fiveStart (s : Bool) (r : ChainRow 2) := fiveCenter s (fiveRow.symm r) - 0.001

private theorem fiveStart_mem (s : Bool) (r : ChainRow 2) :
    0 ≤ fiveStart s r ∧ fiveStart s r + 0.002 ≤ 28 := by
  unfold fiveStart
  generalize fiveRow.symm r = i
  cases s <;> fin_cases i <;> norm_num [fiveCenter]

private theorem fiveStart_sep (s : Bool) (r t : ChainRow 2) (hne : r ≠ t) :
    fiveStart s r + 0.002 ≤ fiveStart s t ∨ fiveStart s t + 0.002 ≤ fiveStart s r := by
  have hi := fiveRow.symm.injective.ne hne
  unfold fiveStart
  generalize fiveRow.symm r = i at *
  generalize fiveRow.symm t = j at *
  cases s <;> fin_cases i <;> fin_cases j <;> norm_num [fiveCenter] at *

private theorem fiveEvent_of_guard (s : Bool) {c : ℝ} {X : Path}
    (u : ChainRow 2 → I) (hu : midpointTimes u)
    (hzero : ∀ i, ∀ v : I, 28*v.val = fiveStart s i + 0.002*(u i).val → c + X v = 0)
    (hex : ∀ v : I, (∀ i, 28*v.val ≤ fiveStart s i ∨ fiveStart s i+0.002 ≤ 28*v.val) →
      0 < c + X v) : (c,X) ∈ fiveEvent s := by
  let f (i : Fin 5) := fiveStart s (fiveRow i) + 0.002*(u (fiveRow i)).val
  have hf (i) : f i ∈ Icc (0:ℝ) 28 := by
    obtain ⟨hl,hr⟩ := fiveStart_mem s (fiveRow i)
    obtain ⟨hl',hr'⟩ := (u (fiveRow i)).property
    unfold f
    constructor <;> linarith
  let v (i : Fin 5) : I :=
    ⟨f i/28, by linarith [(hf i).1], by linarith [(hf i).2]⟩
  have hv (i) : 28*(v i).val = f i := by dsimp [v]; ring
  constructor
  · refine ⟨v, fun i => ⟨hzero _ _ (hv i), ?_⟩, fun hs => ?_⟩
    · rw [hv,abs_le]
      simp only [f,fiveStart,Equiv.symm_apply_apply]
      obtain ⟨hl,hr⟩ := (u (fiveRow i)).property
      constructor <;> linarith
    · subst s
      have he : 2*(u (.inr 0)).val = (u (.inl 0)).val + (u (.inl 1)).val := hu 0
      change 2*((12-0.001 + 0.002*(u (.inr 0)).val)/28) =
        (8-0.001 + 0.002*(u (.inl 0)).val)/28 + (16-0.001 + 0.002*(u (.inl 1)).val)/28
      linarith
  · rintro ⟨w,hw,hw'⟩
    refine (hex w (fun i => ?_)).ne' hw
    rcases le_abs.mp (hw' (fiveRow.symm i)) with hl|hr
    · right
      unfold fiveStart
      linarith
    · left
      unfold fiveStart
      linarith

/-- A uniform positive chance over a nontrivial interval of starting heights.
The law of the increment path is the same for either test. -/
theorem fiveEvent_chance (h : IsBrownianReal W P) (s : Bool) :
    ∃ p : ℝ, 0 < p ∧ ∀ c : ℝ, √0.002/4 ≤ c → c ≤ √0.002/2 →
      p ≤ (P.map (windowMk h 0 28)).real (Prod.mk c ⁻¹' fiveEvent s) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨p,hp,hh⟩ := guard_hit h (a := fiveStart s) (d := 0.002) (H := 28)
    (by norm_num) (by norm_num) (fun i => (fiveStart_mem s i).1)
    (fun i => (fiveStart_mem s i).2) (fiveStart_sep s)
  refine ⟨p,hp,fun c hc hc' => ?_⟩
  obtain ⟨E,_,he,hE⟩ := hh c hc hc'
  rw [measureReal_def,Measure.map_apply (windowMk_meas h 0 28)
    ((show Measurable (Prod.mk c : Path → ℝ × Path) by fun_prop) (fiveEvent_meas s))]
  refine he.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [windowMk_ae h 0 28,h.eval_zero_ae_eq_zero] with ω hw h0 hω
  obtain ⟨⟨u,hu,hz⟩,hx⟩ := hE ω hω
  refine fiveEvent_of_guard s u hu ?_ ?_
  · intro i v hv
    rw [hw,zero_add,hv,Real.toNNReal_zero,h0,sub_zero,hz]
  · intro v hv
    rw [hw,zero_add,Real.toNNReal_zero,h0,sub_zero]
    exact hx _ ⟨by linarith [v.property.1],by linarith [v.property.2]⟩ hv

/-- Restrict the starting heights for a test of finite Lebesgue measure. -/
def fiveBand : Set ℝ := Icc (√0.002/4) (√0.002/2)

def fiveTest (s : Bool) : Set (ℝ × Path) := fiveEvent s ∩ (fiveBand ×ˢ univ)

theorem fiveTest_meas (s : Bool) : MeasurableSet (fiveTest s) :=
  (fiveEvent_meas s).inter (measurableSet_Icc.prod .univ)

theorem fiveTest_finite {μ : Measure Path} [IsFiniteMeasure μ] (s : Bool) :
    (volume.prod μ) (fiveTest s) ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top (measure_lt_top _ _)

theorem fiveTest_pos (h : IsBrownianReal W P) (s : Bool) :
    0 < (volume.prod (P.map (windowMk h 0 28))).real (fiveTest s) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨p,hp,hh⟩ := fiveEvent_chance h s
  refine ENNReal.toReal_pos ?_ (fiveTest_finite s)
  rw [Measure.prod_apply (fiveTest_meas s)]
  refine (lt_of_lt_of_le (a := (0 : ENNReal)) ?_
    (lintegral_mono (f := fiveBand.indicator (fun _ => ENNReal.ofReal p)) ?_)).ne'
  · rw [lintegral_indicator (show MeasurableSet fiveBand from measurableSet_Icc),
      setLIntegral_const]
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp).ne' ?_
    rw [fiveBand,Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith [show 0 < √0.002 by positivity])).ne'
  · intro c
    by_cases hc : c ∈ fiveBand
    · rw [indicator_of_mem hc]
      refine (ENNReal.ofReal_le_ofReal (hh c hc.1 hc.2)).trans ?_
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono fun _ hx => ⟨hx,hc,mem_univ _⟩
    rw [indicator_of_notMem hc]
    exact bot_le

end OracleCount.PseudoRegular
