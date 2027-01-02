module
public import HistogramAIC.LikelihoodSharpRounding
import Mathlib.Tactic

/-! Uniform count of high deviance bins above the tiny cutoff.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Sharp

open Growth MeasureTheory

variable {n C D : ℕ} {l r s : ℝ} {X : Sample n}

def tests (n C D : ℕ) (i : Index n D) :=
  LongGrid.alarm n (left i) (right i) (price n C - 1)

def hits (n C D : ℕ) := Insert.total (tests n C D)

theorem hits_bound (n C D : ℕ) (t : ℝ) :
    t*(iid n).real {X | t ≤ hits n C D X} ≤
      (levels n:ℝ)*((nodes n D:ℝ)*spans n)*(2*exp (-(price n C - 1))) := by
  have h := Insert.total_bound (A:=tests n C D) (fun _ => LongGrid.measurable _ _ _ _)
    (fun _ => LongGrid.tail _ _ _ _) t
  simpa only [hits,Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using h.1.trans h.2

theorem level_rate : Bound (fun n => (levels n:ℝ)) 0 1 := by
  have h : Bound (fun n => log n) 0 1 := by simpa using logPower 1
  apply Bound.smaller (h.add ((Growth.const 1).fit (by norm_num)))
  filter_upwards [Growth.pos] with n hn
  refine ⟨Nat.cast_nonneg _,?_⟩
  simp only [levels,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le hn.2.le) le_rfl

theorem span_rate : Bound (fun n => (spans n:ℝ)) 0 6 := by
  apply Bound.smaller (((logPower 6).scale 3).fit (by norm_num) |>.add
    ((Growth.const 1).fit (by norm_num)))
  filter_upwards [Growth.pos] with n hn
  refine ⟨Nat.cast_nonneg _,?_⟩
  simp only [spans,Nat.cast_add,Nat.cast_one,size]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

theorem node_rate (D : ℕ) : Bound (fun n => (nodes n D:ℝ)) 1 (6-D) := by
  have h := (((Growth.sample.scale 6).mul (logPower 6)).div (invLogPower D))
  apply Bound.smaller ((h.fit (by norm_num)).add
    ((Growth.const 1).fit (by norm_num)))
  filter_upwards [Growth.pos] with n hn
  have := hn.2
  refine ⟨Nat.cast_nonneg _,?_⟩
  simp only [nodes,Nat.cast_add,Nat.cast_one,size]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

theorem price_rate (C : ℕ) :
    Bound (fun n => 2*exp (-(price n C - 1))) (-1+1/3) (-(1/3)+1+C) := by
  have h : Bound (fun n => log n) 0 1 := by simpa using logPower 1
  have ht := (((scale_bound.mul h).mul (logPower C)).div invSample).scale (2*exp 1)
  apply Bound.smaller (ht.fit (by norm_num))
  filter_upwards [scales (by decide : 2 ≤ 2)] with n hs
  have hn := hs.base.pos
  refine ⟨by positivity,?_⟩
  rw [show -(price n C-1) = 1 + -price n C by ring,exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ hn,mul_comm]
  exact hs.price_bound C

theorem event (hd : C+29 ≤ D) : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(log n)^4 ∧
      ∀ X ∉ F, hits n C D X ≤ scale n/(log n)^10 := by
  have he := (((level_rate.mul ((node_rate D).mul span_rate)).mul
    (price_rate C)).mul (logPower 14)).mul invScale
  have hh : (C:ℝ)+29 ≤ D := by exact_mod_cast hd
  have h := he.vanish (by right; constructor <;> push_cast <;> linarith)
  filter_upwards [sizes,h.eventually (ge_mem_nhds zero_lt_one)] with n hs hu
  have hl : 0 < log n := by linarith [hs.logLarge]
  have hn := hs.pos
  have hp : 0 < scale n := by unfold scale root factor; positivity
  let t := scale n/(log n)^10
  let S := {X | t ≤ hits n C D X}
  refine ⟨toMeasurable (iid n) S,measurableSet_toMeasurable _ _,?_,fun X hx =>
    (lt_of_not_ge (fun hX => hx (subset_toMeasurable _ S hX))).le⟩
  rw [Measure.real_def,measure_toMeasurable]
  change (iid n).real S ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < t by unfold t; positivity)
  refine (hits_bound n C D t).trans ?_
  change (levels n:ℝ)*((nodes n D:ℝ)*spans n)*(2*exp (-(price n C-1)))*
    (log n)^14*(scale n)⁻¹ ≤ 1 at hu
  unfold t
  field_simp at hu ⊢
  linarith


def bad (X : Sample n) (C D : ℕ) (l r : ℝ) : ℝ :=
  if size n D ≤ Rate.mass n l r ∧ price n C ≤ excess X l r then 1 else 0

def prefix_hits (X : Sample n) (C D : ℕ) (r : ℝ) :=
  ∑ i : Index n D, if right i ≤ r then (tests n C D i).indicator (fun _ => (1:ℝ)) X else 0

theorem increment (h : l ≤ r) (i : Index n D) :
    0 ≤ (if right i ≤ r then (tests n C D i).indicator (fun _ => (1:ℝ)) X else 0) -
      (if right i ≤ l then (tests n C D i).indicator (fun _ => (1:ℝ)) X else 0) := by
  have hn : 0 ≤ (tests n C D i).indicator (fun _ => (1:ℝ)) X :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  split_ifs <;> linarith

theorem last (X : Sample n) (C D : ℕ) :
    prefix_hits X C D 1 - prefix_hits X C D 0 ≤ hits n C D X := by
  unfold prefix_hits hits Insert.total
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ (tests n C D i).indicator (fun _ => (1:ℝ)) X :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  split_ifs <;> linarith

variable [NeZero n]

theorem charge (hs : Sizes n) (hd : 8 ≤ D) (w : Window X 0 1 (scanLevel n))
    (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r) :
    bad X C D l r ≤ prefix_hits X C D r - prefix_hits X C D l := by
  unfold prefix_hits bad
  rw [← Finset.sum_sub_distrib]
  split
  case isFalse => exact Finset.sum_nonneg (fun i _ => increment e.lt.le i)
  rename_i hu
  obtain ⟨i,hx,hy,z,hg⟩ := rounded hs hd w hl hr e hu.1
  have ha := hl.trans hx
  have hb := hy.trans hr
  have he : linearLaw.real (Ioc (left i) (right i)) = cdf (right i)-cdf (left i) := by
    rw [affine_mass ha z.lt.le hb]
    unfold cdf density
    ring
  have hit : X ∈ tests n C D i := by
    unfold tests LongGrid.alarm
    rw [he]
    exact ⟨positive ha hb z.lt,z.count,show price n C - 1 ≤ excess X (left i) (right i)
      by linarith [hu.2]⟩
  refine le_trans ?_ (Finset.single_le_sum
    (fun j _ => increment (C:=C) (X:=X) e.lt.le j) (Finset.mem_univ i))
  simp [hy,(hx.trans_lt z.lt).not_ge,hit]

theorem path {K m : ℕ} {a : List Slack.Edge} (hs : Sizes n) (hd : 8 ≤ D)
    (w : Window X 0 1 (scanLevel n)) (hl : 0 ≤ l) (hr : r ≤ 1)
    (q : Chain X K l r m s a) :
    tally a (bad X C D) ≤ prefix_hits X C D r - prefix_hits X C D l := by
  induction q with
  | single e _ => simpa [tally] using charge (C:=C) hs hd w hl hr e
  | cons e _ _ t ih =>
    have ht := add_le_add (charge (C:=C) hs hd w hl (t.lt.le.trans hr) e)
      (ih (hl.trans e.lt.le) hr)
    simp only [tally,List.map_cons,List.sum_cons] at ht ⊢
    linarith

theorem uniform (hd : C+29 ≤ D) : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(log n)^4 ∧
      ∀ [NeZero n], ∀ X ∉ F, Window X 0 1 (scanLevel n) →
        ∀ (j K : ℕ) (q : Fin (j+1) → ℕ) (s : Fin (j+1) → ℝ) (a : Fin (j+1) → List Slack.Edge),
          (∀ i, Chain X K (start i) (stop i) (q i) (s i) (a i)) →
          ∑ i, tally (a i) (bad X C D) ≤ scale n/(log n)^10 := by
  filter_upwards [sizes,event hd] with n hs he
  obtain ⟨F,hF,hp,hu⟩ := he
  refine ⟨F,hF,hp,?_⟩
  intro inst X hX w j K q s a paths
  have g := (equal_blocks j).1
  apply le_trans (Finset.sum_le_sum (fun i _ => path (C:=C) (D:=D) hs (by omega) w
    (g.lo i) (g.hi i) (paths i)))
  rw [Variation.telescope g.adj,g.first,g.last]
  exact (last X C D).trans (hu X hX)

end Sharp
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
