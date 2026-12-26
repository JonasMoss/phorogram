module
public import Penalised.FastScanBarrier
import Mathlib.Tactic

/-! Integrating out the level of the minimum over a mesh of observations.
The recursion distinguishes the minimum on the first edge from the
minimum on the rest of the path. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanChain
open MeasureTheory Filter Topology Set Real ScanPassage ScanFDD ScanBarrier

def tail (f : ℝ → ENNReal) (x : ℝ) := ∫⁻ y in Ioi x, f y

theorem tail_meas (f : ℝ → ENNReal) : Measurable (tail f) :=
  Antitone.measurable fun _ _ h => lintegral_mono_set (Ioi_subset_Ioi h)

theorem tail_pair {f g : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g)
    {s : Set ℝ} (hs : MeasurableSet s) (hu : IsUpperSet s) :
    (∫⁻ x in s, f x * tail g x + tail f x * g x) =
    (∫⁻ x in s, f x) * (∫⁻ x in s, g x) := by
  let F := fun x y => if x < y then f x * g y else 0
  let G := fun x y => if y ≤ x then f x * g y else 0
  have hF (x : ℝ) : Measurable (F x) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.mul hg) measurable_const
  have hG : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_const
  have he (x : ℝ) (hx : x ∈ s) : f x * tail g x = ∫⁻ y in s, F x y := by
    have hs' : Ioi x ⊆ s := fun _ h => hu (le_of_lt h) hx
    change _ = ∫⁻ y in s, (Ioi x).indicator (fun z => f x * g z) y
    rw [setLIntegral_indicator measurableSet_Ioi,inter_eq_left.mpr hs',lintegral_const_mul _ hg]
    rfl
  have he' (y : ℝ) (hy : y ∈ s) : tail f y * g y = ∫⁻ x in s, G x y := by
    have hs' : Ici y ⊆ s := fun _ h => hu h hy
    change _ = ∫⁻ x in s, (Ici y).indicator (fun z => f z * g y) x
    rw [setLIntegral_indicator measurableSet_Ici,inter_eq_left.mpr hs',lintegral_mul_const _ hf,
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    rfl
  rw [lintegral_add_left (show Measurable (fun x => f x * tail g x) from hf.mul (tail_meas g)),setLIntegral_congr_fun hs he,
    setLIntegral_congr_fun hs he',← lintegral_lintegral_swap hG.aemeasurable,
    ← lintegral_add_left (show Measurable (fun x => ∫⁻ y in s, F x y) from by
      refine Measurable.lintegral_prod_right' (f := Function.uncurry F) ?_
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_const),
    ← lintegral_mul_const _ hf]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_add_left (hF x),← lintegral_const_mul _ hg]
  refine lintegral_congr fun y => ?_
  by_cases h : x < y
  · simp [F,G,h,not_le.mpr h]
  simp [F,G,h,not_lt.mp h]


def ordered : List Test → ℝ → ℝ → Prop
  | [], A, T => A < T
  | g :: l, A, T => A < g.time ∧ ordered l g.time T

def V (g : Test) (x : ℝ) := ENNReal.ofReal (g.value x)
def gaussian (t a b : ℝ) := ENNReal.ofReal (phi t (b-a))

def P : List Test → ℝ → ℝ → ℝ → ℝ → ℝ → ENNReal
  | [], A, T, a, b, m => K (T-A) a b m
  | g::l, A, T, a, b, m =>
    ∫⁻ x, V g x * (K (g.time-A) a x m * P l g.time T x b m)

def Q : List Test → ℝ → ℝ → ℝ → ℝ → ℝ → ENNReal
  | [], A, T, a, b, m => q (T-A) a b m
  | g::l, A, T, a, b, m =>
    ∫⁻ x, V g x * (q (g.time-A) a x m * P l g.time T x b m +
      K (g.time-A) a x m * Q l g.time T x b m)

def G : List Test → ℝ → ℝ → ℝ → ℝ → ENNReal
  | [], A, T, a, b => gaussian (T-A) a b
  | g::l, A, T, a, b =>
    ∫⁻ x, V g x * (gaussian (g.time-A) a x * G l g.time T x b)

variable {Ω : Type*} [MeasurableSpace Ω] {a b m : Ω → ℝ}

@[fun_prop]
theorem V_meas (g : Test) (ha : Measurable a) : Measurable (fun x => V g (a x)) :=
  (g.meas.comp ha).ennreal_ofReal


@[fun_prop]
theorem P_meas (l : List Test) (A T : ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : Measurable m) : Measurable (fun x => P l A T (a x) (b x) (m x)) := by
  induction l generalizing A Ω with
  | nil => simp only [P]; fun_prop
  | cons g l ih =>
    simp only [P]
    refine Measurable.lintegral_prod_right ?_
    refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · fun_prop
    · fun_prop
    exact ih g.time measurable_snd (hb.comp measurable_fst) (hm.comp measurable_fst)

@[fun_prop]
theorem Q_meas (l : List Test) (A T : ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : Measurable m) : Measurable (fun x => Q l A T (a x) (b x) (m x)) := by
  induction l generalizing A Ω with
  | nil => simp only [Q]; fun_prop
  | cons g l ih =>
    simp only [Q]
    refine Measurable.lintegral_prod_right ?_
    refine Measurable.mul ?_ (Measurable.add ?_ (Measurable.mul ?_ ?_))
    · fun_prop
    · fun_prop
    · fun_prop
    exact ih g.time measurable_snd (hb.comp measurable_fst) (hm.comp measurable_fst)


variable {l : List Test} {A T : ℝ}

theorem step {g : Test} (hg : A < g.time)
    (ih : ∀ a b m, tail (Q l g.time T a b) m = P l g.time T a b m)
    (a b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hu : IsUpperSet s) :
    (∫⁻ m in s, Q (g::l) A T a b m) =
    ∫⁻ x, V g x * ((∫⁻ m in s, q (g.time-A) a x m) *
      ∫⁻ m in s, Q l g.time T x b m) := by
  simp only [Q]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have hf : Measurable (q (g.time-A) a x) := by fun_prop
  have hh : Measurable (Q l g.time T x b) := by fun_prop
  have he : ∀ m, tail (q (g.time-A) a x) m = K (g.time-A) a x m :=
    q_tail (sub_pos.mpr hg) _ _
  rw [lintegral_const_mul _ (by fun_prop),← tail_pair hf hh hs hu]
  simp_rw [ih,he]

theorem Q_tail (hl : ordered l A T) (a b m : ℝ) :
    tail (Q l A T a b) m = P l A T a b m := by
  induction l generalizing A a b m with
  | nil => exact q_tail (sub_pos.mpr hl) _ _ _
  | cons g l ih =>
    obtain ⟨hg,hl⟩ := hl
    have h := ih hl
    unfold tail at *
    rw [step hg h a b measurableSet_Ioi (IsUpperSet.Ioi m),P]
    simp_rw [q_tail (sub_pos.mpr hg),h]

theorem Q_mass (hl : ordered l A T) (a b : ℝ) :
    (∫⁻ m, Q l A T a b m) = G l A T a b := by
  induction l generalizing A a b with
  | nil => exact q_mass (sub_pos.mpr hl) _ _
  | cons g l ih =>
    obtain ⟨hg,hl⟩ := hl
    have h := step hg (Q_tail hl) a b (MeasurableSet.univ (α := ℝ)) (by intro x y _ _; trivial)
    simp only [Measure.restrict_univ,q_mass (sub_pos.mpr hg),ih hl] at h
    exact h

end OracleCount.Penalised.Extreme.Fast.ScanChain
