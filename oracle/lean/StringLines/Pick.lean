module

public import StringLines.Near
public import StringSlope.Choice
import Mathlib.Tactic

/-! # The lines are a measurable function of the sample

`exists_lines`: there is a function g X x, measurable in (X, x), that is the pilot `pilotLines` of a
taut string of X for every sample with distinct observations in (0,1). -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {n k : ℕ} {ε : ℝ}

section
variable {t w : (Fin n → ℝ) → ℕ → ℝ} (ht : ∀ i, Measurable fun X => t X i)
  (hw : ∀ i, Measurable fun X => w X i)

include ht in
theorem mid_measurable (k i : ℕ) : Measurable fun X => mid (t X) k i :=
  ((ht _).add (ht _)).div_const _

include ht hw in
theorem avg_measurable (k i : ℕ) : Measurable fun X => avg (t X) (w X) k i :=
  (Finset.measurable_fun_sum _ fun j _ => (hw j).mul ((ht _).sub (ht _))).div ((ht _).sub (ht _))

include ht hw in
theorem pilotLines_joint (k m : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ =>
    pilotLines n m k (t p.1) (w p.1) p.2 := by
  have ha (i : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ => avg (t p.1) (w p.1) k i :=
    (avg_measurable ht hw k i).comp measurable_fst
  have hm (i : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ => mid (t p.1) k i :=
    (mid_measurable ht k i).comp measurable_fst
  unfold pilotLines
  refine measurable_const.max (measurable_const.min ?_)
  unfold lines
  refine Measurable.ite (.const _) measurable_const (Measurable.ite
    (measurableSet_lt measurable_snd (hm _)) (ha _) (Measurable.ite
    (measurableSet_le (hm _) measurable_snd) (ha _) (Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite ((measurableSet_le (hm _) measurable_snd).inter
        (measurableSet_lt measurable_snd (hm _))) ?_ measurable_const)))
  exact (ha _).add (((measurable_snd.sub (hm _)).div ((hm _).sub (hm _))).mul ((ha _).sub (ha _)))

end

theorem pilotLines_memLp (n m k : ℕ) (t w : ℕ → ℝ) : MemLp (pilotLines n m k t w) 2 unitVol := by
  have h1 : Measurable (pilotLines n m k t w) :=
    (pilotLines_joint (n := n) (t := fun _ => t) (w := fun _ => w) (fun _ => measurable_const)
      (fun _ => measurable_const) k m).comp (measurable_const (a := (0 : Fin n → ℝ)) |>.prodMk
        measurable_id)
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  refine MemLp.of_bound h1.aestronglyMeasurable √n (ae_of_all _ fun x => ?_)
  have h2 := pilotLines_mem n m k t w x
  rw [Real.norm_eq_abs, abs_of_nonneg h2.1]; exact h2.2

/-- **The pilot can be chosen measurable in (X, x).** -/
theorem exists_lines (hn : 0 < n) (hε : 1/n ≤ 2*ε) (k : ℕ) :
    ∃ g : (Fin n → ℝ) → ℝ → ℝ, L2Pilot g ∧ ∀ X, TautString.Good X →
      ∃ S m t w, Taut (upCdf X) (loCdf X) S ε m t w ∧ g X = pilotLines n m k t w := by
  obtain ⟨g, h1, h2, h3⟩ := exists_measurable_choice hn hε
    (Φ := fun _ m t w => pilotLines n m k t w) (fun _ _ ht hw m => pilotLines_joint ht hw k m)
    fun _ m t w => pilotLines_memLp n m k t w
  exact ⟨g, ⟨h1, h2⟩, h3⟩

end OracleCount.StringLines
