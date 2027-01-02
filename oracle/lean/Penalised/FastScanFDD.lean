module
public import Penalised.FastScanRefresh
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Finite-dimensional distributions of the radial path pinned at a
fixed terminal vector, tested against arbitrary measurable rectangles. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanFDD
open MeasureTheory ProbabilityTheory Set Filter Real ScanSplit ScanShift ScanEntrance
open ScanEarly ScanBessel ScanUnit ScanPin ScanRadial ScanPassage ScanRefresh

structure Test where
  time : ℝ
  value : ℝ → ℝ
  meas : Measurable value
  range : ∀ x, value x ∈ Icc 0 1

def valid : List Test → ℝ → Prop
  | [], _ => True
  | g :: l, T => 0 < g.time ∧ g.time < T ∧ valid l g.time

def observe : List Test → (ℝ → ℝ) → ℝ
  | [], _ => 1
  | g :: l, p => g.value (p g.time) * observe l p

/-- Unnormalised density recursion, in decreasing time order. -/
def mass : List Test → ℝ → ℝ → ℝ
  | [], T, b => first T b
  | g :: l, T, b => ∫ x in Ioi (0:ℝ), g.value x * killed (T-g.time) x b * mass l g.time x

theorem observe_meas {Ω : Type*} [MeasurableSpace Ω] {p : Ω → ℝ → ℝ}
    (hp : ∀ t, Measurable fun ω => p ω t) (l : List Test) :
    Measurable fun ω => observe l (p ω) := by
  induction l with
  | nil => exact measurable_const
  | cons g l ih => exact (g.meas.comp (hp _)).mul ih

theorem mass_meas (l : List Test) (T : ℝ) : Measurable (mass l T) := by
  induction l generalizing T with
  | nil => simp only [mass]; unfold first phi; fun_prop
  | cons g l ih =>
    have h : Measurable (fun p : ℝ × ℝ =>
        g.value p.2 * killed (T-g.time) p.2 p.1 * mass l g.time p.2) :=
      ((g.meas.comp measurable_snd).mul (by unfold killed phi; fun_prop)).mul
        ((ih g.time).comp measurable_snd)
    exact (h.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable

theorem observe_range (l : List Test) (p : ℝ → ℝ) :
    observe l p ∈ Icc (0:ℝ) 1 := by
  induction l with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons g l ih =>
    have h := g.range (p g.time)
    exact ⟨mul_nonneg h.1 ih.1,(mul_le_mul h.2 ih.2 ih.1 zero_le_one).trans_eq (one_mul _)⟩

theorem observe_eq {l : List Test} {T : ℝ} {p q : ℝ → ℝ} (hl : valid l T)
    (h : ∀ t ∈ Icc 0 T, p t = q t) : observe l p = observe l q := by
  induction l generalizing T with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨ha,hb,ht⟩ := hl
    exact congrArg₂ (· * ·) (congrArg g.value (h _ ⟨ha.le,hb.le⟩))
      (ih ht fun t hs => h t ⟨hs.1,hs.2.trans hb.le⟩)

theorem fill_meas (j t : ℝ) :
    Measurable (fun p : Paths × Triple => fill j p.2 p.1 t) := by
  apply Continuous.measurable
  unfold fill radius ScanRadial.sq
  fun_prop

theorem fill_integral {j : ℝ} (hj : 0 < j) {l : List Test} (hl : valid l j) (v : Triple) :
    (∫ Y, observe l (fill j v Y) ∂zeroLaw j) =
    ∫ X, observe l (pinned j v X) ∂law := by
  have h := pre_law j
  have hm : Measurable (fun Y => observe l (fill j v Y)) :=
    observe_meas (fun t => (fill_meas j t).comp (measurable_id.prodMk measurable_const)) _
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae ((filled_short hj v).mono fun _ h => (observe_eq hl h).symm)

theorem reduce {g : Test} {l : List Test} {T : ℝ} (h : valid (g :: l) T) (v : Triple) :
    (∫ X, observe (g :: l) (pinned T v X) ∂law) =
      ∫ w, g.value (radius w) * (∫ Y, observe l (pinned g.time w Y) ∂law)
        ∂triple (varianceAt g.time (T-g.time)) ((g.time/T) • v) := by
  obtain ⟨hj,ht,hl⟩ := h
  let j := g.time
  let D := T-j
  have hD : 0 < D := sub_pos.mpr ht
  have he : j+D = T := add_sub_cancel ..
  let μ := triple (varianceAt j D) ((j/T) • v)
  let F := fun p : Paths × Triple => g.value (radius p.2)*observe l (fill j p.2 p.1)
  have hm : Measurable F := (g.meas.comp
    (show Measurable (fun p : Paths × Triple => radius p.2) by unfold radius ScanRadial.sq;fun_prop)).mul
      (observe_meas (fun t => fill_meas j t) l)
  have hi : Integrable F ((zeroLaw j).prod μ) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) hm.aestronglyMeasurable ?_
    filter_upwards with p
    have hg := g.range (radius p.2)
    have hv := observe_range l (fill j p.2 p.1)
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg hg.1 hv.1)]
    exact (mul_le_mul hg.2 hv.2 hv.1 zero_le_one).trans_eq (one_mul _)
  have hs := state_law hj hD v
  change MeasurePreserving (fun X => (pre j X,state (j+D) v j X)) law
    ((zeroLaw j).prod (triple (varianceAt j D) ((j/(j+D)) • v))) at hs
  rw [he] at hs
  calc
    _ = ∫ p, F p ∂(zeroLaw j).prod μ := by
      have hp : HasLaw (fun X => (pre j X,state T v j X)) ((zeroLaw j).prod μ) law :=
        ⟨hs.measurable.aemeasurable,hs.map_eq⟩
      rw [← hp.integral_comp hi.aestronglyMeasurable]
      have hf := filled hj D v
      rw [he] at hf
      apply integral_congr_ae
      filter_upwards [hf] with X hX
      exact congrArg (g.value (pinned T v X j) * ·) (observe_eq hl hX)
    _ = _ := by
      rw [integral_prod_symm F hi]
      apply integral_congr_ae
      filter_upwards with w
      dsimp only [F]
      rw [integral_const_mul,fill_integral hj hl]


/-- Every pinned radial finite-dimensional law has first-passage entrance
density and the killed transition kernels, divided by the terminal density. -/
theorem finite_law {l : List Test} {T : ℝ} {v : Triple} (hT : 0 < T)
    (hv : 0 < radius v) (hl : valid l T) :
    (∫ X, observe l (pinned T v X) ∂law) = mass l T (radius v) / first T (radius v) := by
  induction l generalizing T v with
  | nil => simp [observe,mass,(first_positive hT hv).ne']
  | cons g l ih =>
    rw [reduce hl]
    obtain ⟨hj,ht,hl'⟩ := hl
    let j := g.time
    let D := T-j
    have hD : 0 < D := sub_pos.mpr ht
    have he : j+D = T := add_sub_cancel ..
    let μ := triple (varianceAt j D) ((j/T) • v)
    have hq : 0 < j/T := div_pos hj hT
    have hp := mul_pos hq hv
    have hs : HasLaw radius (transition (varianceAt j D) (j/T*radius v)) μ := by
      have h := radius_law (v := (j/T) • v) (t := varianceAt j D)
        (by unfold varianceAt; positivity) (by rw [radius_smul hq.le]; exact hp)
      rwa [radius_smul hq.le] at h
    let f := fun r => g.value r * (mass l j r / first j r)
    have hm : Measurable f := g.meas.mul
      ((mass_meas l j).div (by unfold first phi; fun_prop))
    have ha : ∀ᵐ w ∂μ, 0 < radius w := by
      have hh := support (varianceAt j D) (j/T*radius v)
      rw [← hs.map_eq] at hh
      exact ae_of_ae_map hs.aemeasurable hh
    calc
      _ = ∫ w, f (radius w) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ha] with w hw
        dsimp only [f]
        rw [ih hj hw hl']
      _ = ∫ x in Ioi (0:ℝ), weight (varianceAt j D) (j/T*radius v) x * f x := by
        exact (hs.integral_comp hm.aestronglyMeasurable).trans
          (integrate (by unfold varianceAt; positivity) hp f)
      _ = _ := by
        rw [mass,← integral_div]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have he' := transition_factor hj hD hv x
        change weight (varianceAt j D) (j/(j+D)*radius v) x =
          first j x*killed D x (radius v)/first (j+D) (radius v) at he'
        rw [he] at he'
        dsimp only [f]
        rw [he']
        have hn := first_positive hj (show 0 < x from hx)
        change 0 < first j x at hn
        have ht' := first_positive hT hv
        change first j x * killed D x (radius v) / first T (radius v) *
          (g.value x * (mass l j x / first j x)) =
            g.value x * killed D x (radius v) * mass l j x / first T (radius v)
        field_simp

end OracleCount.Penalised.Extreme.Fast.ScanFDD
