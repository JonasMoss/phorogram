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
theorem on_measurable (k m : ℕ) (lam : ℝ) (i : ℕ) :
    MeasurableSet {p : (Fin n → ℝ) × ℝ | On m k lam (t p.1) (w p.1) i p.2} := by
  have hm (i : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ => mid (t p.1) k i :=
    (mid_measurable ht k i).comp measurable_fst
  have hl (i j : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ => w p.1 i < w p.1 j :=
    (measurableSet_setOfPred.mp (measurableSet_lt (hw i) (hw j))).comp measurable_fst
  have h1 : Measurable fun p : (Fin n → ℝ) × ℝ => Quiet m k lam (t p.1) (w p.1) i := by
    unfold Quiet
    refine .and measurable_const (.and measurable_const (.and ?_ (.or ?_ ?_)))
    · exact (measurableSet_setOfPred.mp (measurableSet_le ((ht _).sub (ht _)) measurable_const)).comp
        measurable_fst
    · exact .forall fun j => .imp measurable_const (.imp measurable_const (hl _ _))
    · exact .forall fun j => .imp measurable_const (.imp measurable_const (hl _ _))
  exact (measurableSet_setOfPred.mpr h1).inter ((measurableSet_le (hm _) measurable_snd).inter
    (measurableSet_lt measurable_snd (hm _)))

include ht hw in
theorem pilotLines_joint (k m : ℕ) (lam : ℝ) : Measurable fun p : (Fin n → ℝ) × ℝ =>
    pilotLines n m k lam (t p.1) (w p.1) p.2 := by
  classical
  have ha (i : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ => avg (t p.1) (w p.1) k i :=
    (avg_measurable ht hw k i).comp measurable_fst
  have hm (i : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ => mid (t p.1) k i :=
    (mid_measurable ht k i).comp measurable_fst
  have hO := on_measurable ht hw k m lam
  unfold pilotLines
  refine measurable_const.max (measurable_const.min ?_)
  unfold lines
  refine Measurable.add (Measurable.ite ?_ measurable_const (Finset.measurable_fun_sum _ fun i _ => ?_))
    (Finset.measurable_fun_sum _ fun i _ => Measurable.ite (hO i) ?_ measurable_const)
  · exact measurableSet_setOfPred.mpr (.exists fun i => .and measurable_const
      (measurableSet_setOfPred.mp (hO i)))
  · simp only [indicator_apply]
    exact Measurable.ite ((measurableSet_le ((ht _).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((ht _).comp measurable_fst))) ((hw i).comp measurable_fst)
      measurable_const
  · exact (ha _).add (((measurable_snd.sub (hm _)).div ((hm _).sub (hm _))).mul ((ha _).sub (ha _)))

end

theorem bounded_memLp {g : ℝ → ℝ} (hg : Measurable g) (h : ∀ x, g x ∈ Icc 0 √n) :
    MemLp g 2 unitVol := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  refine MemLp.of_bound hg.aestronglyMeasurable √n (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2

theorem pilotLines_memLp (n m k : ℕ) (lam : ℝ) (t w : ℕ → ℝ) :
    MemLp (pilotLines n m k lam t w) 2 unitVol :=
  bounded_memLp ((pilotLines_joint (n := n) (t := fun _ => t) (w := fun _ => w)
    (fun _ => measurable_const) (fun _ => measurable_const) k m lam).comp
      (measurable_const (a := (0 : Fin n → ℝ)) |>.prodMk measurable_id)) (pilotLines_mem n m k lam t w)

/-- g is the pilot of the taut string of radius ε, for the block length k and the length lam. -/
def IsLines (X : Fin n → ℝ) (ε : ℝ) (k : ℕ) (lam : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ B v m t w, IsString X ε B v ∧ Taut (upCdf X) (loCdf X) (path B v) ε m t w ∧
    g = pilotLines n m k lam t w

/-- **The pilot can be chosen measurable in (X, x).** -/
theorem exists_lines (hn : 0 < n) (hε : 1/n ≤ 2*ε) (k : ℕ) (lam : ℝ) :
    ∃ g : (Fin n → ℝ) → ℝ → ℝ, L2Pilot g ∧ (∀ X x, g X x ∈ Icc 0 √n) ∧
      ∀ X, TautString.Good X → IsLines X ε k lam (g X) := by
  obtain ⟨g, h1, h2, h3⟩ := exists_measurable_choice hn hε
    (Φ := fun _ m t w => pilotLines n m k lam t w) (fun _ _ ht hw m => pilotLines_joint ht hw k m lam)
    fun _ m t w => pilotLines_memLp n m k lam t w
  have hb (X : Fin n → ℝ) (x : ℝ) : max 0 (min √n (g X x)) ∈ Icc 0 √(n:ℝ) :=
    ⟨le_max_left _ _, max_le (Real.sqrt_nonneg _) (min_le_left _ _)⟩
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ => max 0 (min √n (g p.1 p.2)) :=
    measurable_const.max (measurable_const.min h1)
  refine ⟨fun X x => max 0 (min √n (g X x)), ⟨hm, fun X => bounded_memLp
    (hm.comp measurable_prodMk_left) (hb X)⟩, hb, fun X hX => ?_⟩
  obtain ⟨B, v, m, t, w, a1, a2, a3⟩ := h3 X hX
  refine ⟨B, v, m, t, w, a1, a2, funext fun x => ?_⟩
  have := pilotLines_mem n m k lam t w x
  change max 0 (min √(n:ℝ) (g X x)) = _
  rw [a3, min_eq_right this.2, max_eq_right this.1]

/-- The slope of the string on a piece. -/
theorem slope_piece {X : Fin n → ℝ} {B : Bins} {v : ℝ × ℝ → ℝ} {m i : ℕ} {t w : ℕ → ℝ} {x : ℝ}
    (hB : IsString X ε B v) (T : Taut (upCdf X) (loCdf X) (path B v) ε m t w) (hi : i < m)
    (hx : x ∈ Ico (t i) (t (i+1))) : stepFn B v x = w i := by
  have h0 := (knot_mem T hi.le).1
  have h1 := (knot_mem T (i := i+1) hi).2
  obtain ⟨e, he, hxe⟩ := hB.part.covers x ⟨h0.trans hx.1, hx.2.trans_le h1⟩
  rw [stepFn_eq hB.part v he hxe]
  obtain ⟨y, y1, y2⟩ : ∃ y, x < y ∧ y ≤ t (i+1) ∧ y ≤ e.2 :=
    ⟨min (t (i+1)) e.2, lt_min hx.2 hxe.2, min_le_left _ _, min_le_right _ _⟩
  have a1 := T.lin i hi x ⟨hx.1, hx.2.le⟩
  have a2 := T.lin i hi y ⟨hx.1.trans y1.le, y2.1⟩
  have a3 := path_bin hB.part v he (x := x) ⟨hxe.1, hxe.2.le⟩
  have a4 := path_bin hB.part v he (x := y) ⟨hxe.1.trans y1.le, y2.2⟩
  have a5 : (v e - w i)*(y-x) = 0 := by linarith
  rcases mul_eq_zero.mp a5 with h | h
  · linarith
  · linarith

end OracleCount.StringLines
