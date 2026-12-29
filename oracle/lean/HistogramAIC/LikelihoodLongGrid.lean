module
public import HistogramAIC.LikelihoodSpacingWitness
import Mathlib.Tactic

/-! Fixed grid deviance bounds for long neighbours.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace LongGrid

open MeasureTheory

variable {n : ℕ} {l r s y : ℝ}

theorem exact_tilt {k : ℝ} (hy : 0 < y) : Rate.tilt (k/y) k y = Rate.dev k y := by
  unfold Rate.tilt Rate.dev
  rw [sub_mul,div_mul_cancel₀ _ hy.ne']
  ring

theorem cover (n : ℕ) (s : ℝ) (hy : 0 < y) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ k : ℕ, 0 < k → k ≤ n → s ≤ Rate.dev k y →
      s ≤ Rate.tilt u k y ∨ s ≤ Rate.tilt v k y := by
  classical
  let a := (Finset.range (n+1)).filter fun (k : ℕ) => 0 < k ∧ (k:ℝ) ≤ y ∧ s ≤ Rate.dev k y
  let b := (Finset.range (n+1)).filter fun (k : ℕ) => 0 < k ∧ y ≤ (k:ℝ) ∧ s ≤ Rate.dev k y
  have left : ∃ u : ℝ, 0 < u ∧ ∀ k : ℕ, k ∈ a → s ≤ Rate.tilt u k y := by
    by_cases h : a.Nonempty
    · let j := a.max' h
      obtain ⟨_,hj,hl,he⟩ := Finset.mem_filter.mp (show j ∈ a from Finset.max'_mem a h)
      have hp : 0 < (j:ℝ) := by exact_mod_cast hj
      refine ⟨j/y,div_pos hp hy,fun k hk => ?_⟩
      rw [← exact_tilt hy] at he
      refine he.trans ?_
      unfold Rate.tilt
      exact add_le_add (mul_le_mul_of_nonpos_right
        (Nat.cast_le.mpr (Finset.le_max' a k hk)) (log_nonpos (div_pos hp hy).le
          ((div_le_one hy).mpr hl))) le_rfl
    exact ⟨1,one_pos,fun k hk => (h ⟨k,hk⟩).elim⟩
  have right : ∃ v : ℝ, 0 < v ∧ ∀ k : ℕ, k ∈ b → s ≤ Rate.tilt v k y := by
    by_cases h : b.Nonempty
    · let j := b.min' h
      obtain ⟨_,hj,hl,he⟩ := Finset.mem_filter.mp (show j ∈ b from Finset.min'_mem b h)
      have hp : 0 < (j:ℝ) := by exact_mod_cast hj
      refine ⟨j/y,div_pos hp hy,fun k hk => ?_⟩
      rw [← exact_tilt hy] at he
      refine he.trans ?_
      unfold Rate.tilt
      exact add_le_add (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.min'_le b k hk)) (log_nonneg ((one_le_div hy).mpr hl))) le_rfl
    exact ⟨1,one_pos,fun k hk => (h ⟨k,hk⟩).elim⟩
  obtain ⟨u,hu,ha⟩ := left
  obtain ⟨v,hv,hb⟩ := right
  refine ⟨u,v,hu,hv,?_⟩
  intro k hk hn he
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  rcases le_total (k:ℝ) y with h|h
  · exact .inl (ha k (Finset.mem_filter.mpr ⟨hm,hk,h,he⟩))
  exact .inr (hb k (Finset.mem_filter.mpr ⟨hm,hk,h,he⟩))

def alarm (n : ℕ) (l r s : ℝ) : Set (Sample n) :=
  {X | 0 < (n:ℝ)*linearLaw.real (Ioc l r) ∧ 0 < binCount X l r ∧
    s ≤ Rate.dev (binCount X l r) (n*linearLaw.real (Ioc l r))}

theorem measurable (n : ℕ) (l r s : ℝ) : MeasurableSet (alarm n l r s) := by
  have hc : Measurable (fun X : Sample n => binCount X l r) :=
    PoissonGrid.count_meas measurable_const measurable_const
  unfold alarm Rate.dev
  simp only [Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_const).inter ((measurableSet_lt measurable_const hc).inter
    (measurableSet_le measurable_const (by fun_prop)))

theorem tail (n : ℕ) (l r s : ℝ) :
    (iid n).real (alarm n l r s) ≤ 2*exp (-s) := by
  by_cases hy : 0 < (n:ℝ)*linearLaw.real (Ioc l r)
  · obtain ⟨u,v,hu,hv,h⟩ := cover n s hy
    have sub : alarm n l r s ⊆ Rate.hit n l r u s ∪ Rate.hit n l r v s := by
      intro X hx
      exact h _ hx.2.1 (Retain.full_cap X l r) hx.2.2
    exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (by linarith [hit_prob n l r s hu,hit_prob n l r s hv]))
  simp [alarm,hy]
  positivity


def mesh (n : ℕ) := longWidth n / (log n)^6
def nodes (n : ℕ) := ⌊1/mesh n⌋₊ + 1
def spans (n : ℕ) (W : ℝ) := ⌊Strip.radius n W/mesh n⌋₊ + 1
abbrev Index (n : ℕ) (W : ℝ) := Fin (nodes n) × Fin (spans n W)

variable {W : ℝ}

def left (i : Index n W) := (i.1.val:ℝ)*mesh n
def right (i : Index n W) := left i + i.2.val*mesh n
def level (n : ℕ) := 48*log (log n)
def tests (n : ℕ) (W : ℝ) (i : Index n W) := alarm n (left i) (right i) (level n)
def hits (n : ℕ) (W : ℝ) := Insert.total (tests n W)

theorem hits_bound (n : ℕ) (W t : ℝ) :
    t*(iid n).real {X | t ≤ hits n W X} ≤
      (nodes n:ℝ)*spans n W*(2*exp (-level n)) := by
  have h := Insert.total_bound (A:=tests n W) (fun _ => measurable _ _ _ _)
    (fun _ => tail _ _ _ _) t
  simpa only [hits,Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using h.1.trans h.2

theorem positive (hs : Sizes n) : 0 < mesh n := by
  have hn := hs.pos
  have hl : 0 < log n := by linarith [hs.logLarge]
  unfold mesh longWidth Pair.cell scale root factor
  positivity

open Growth

theorem inverse : Bound (fun n => (mesh n)⁻¹) (1/3) (14-1/3) := by
  apply Bound.rewrite ((width_inv.mul (logPower 6)).fit (by norm_num))
  filter_upwards with n
  simp [mesh,div_eq_mul_inv,mul_comm]

theorem node_rate : Bound (fun n => (nodes n:ℝ)) (1/3) (14-1/3) := by
  apply Bound.smaller (inverse.add ((Growth.const 1).fit (by norm_num)))
  filter_upwards [sizes] with n hs
  refine ⟨Nat.cast_nonneg _,?_⟩
  simp only [nodes,Nat.cast_add,Nat.cast_one,one_div]
  exact add_le_add (Nat.floor_le (inv_nonneg.mpr (positive hs).le)) le_rfl

theorem span_rate (hw : 1 ≤ W) : Bound (fun n => (spans n W:ℝ)) 0 14 := by
  have h := Growth.span_rate (Growth.path hw) (by norm_num)
  apply Bound.smaller (((h.div inverse).fit (by norm_num)).add
    ((Growth.const 1).fit (by norm_num)))
  filter_upwards [sizes] with n hs
  refine ⟨Nat.cast_nonneg _,?_⟩
  simp only [spans,Nat.cast_add,Nat.cast_one]
  apply add_le_add _ le_rfl
  apply Nat.floor_le
  have hm := positive hs
  have hj := hs.level.1
  have hp : 0 ≤ scanLevel n := by linarith
  unfold Strip.radius Broad.span error
  positivity

theorem decay : Bound (fun n => 2*exp (-level n)) 0 (-48) := by
  apply Bound.rewrite (((invLogPower 48).scale 2).fit (by norm_num))
  filter_upwards [Growth.pos] with n hn
  have he : level n = log ((log n)^48) := by unfold level; rw [log_pow]; norm_num
  rw [he,exp_neg,exp_log (by have := hn.2; positivity)]

theorem event (hw : 1 ≤ W) : ∀ᶠ n : ℕ in atTop,
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 1/(log n)^4 ∧
      ∀ X ∉ F, hits n W X ≤ scale n/(log n)^10 := by
  have h := (((((node_rate.mul (span_rate hw)).mul decay).mul
    (logPower 14)).mul invScale).vanish (by norm_num))
  filter_upwards [sizes,h.eventually (ge_mem_nhds zero_lt_one)] with n hs he
  have hl : 0 < log n := by linarith [hs.logLarge]
  have hn := hs.pos
  have hd : 0 < scale n := by unfold scale root factor; positivity
  let t := scale n/(log n)^10
  let S := {X | t ≤ hits n W X}
  refine ⟨toMeasurable (iid n) S,measurableSet_toMeasurable _ _,?_,fun X hx =>
    (lt_of_not_ge (fun hX => hx (subset_toMeasurable _ S hX))).le⟩
  rw [Measure.real_def,measure_toMeasurable]
  change (iid n).real S ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < t by unfold t; positivity)
  refine (hits_bound n W t).trans ?_
  change (nodes n:ℝ)*spans n W*(2*exp (-level n))*(log n)^14*(scale n)⁻¹ ≤ 1 at he
  unfold t
  field_simp at he ⊢
  linarith


theorem inward (hs : Sizes n) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hw : 2*mesh n ≤ r-l) (hd : r-l ≤ Strip.radius n W) :
    ∃ i : Index n W, l ≤ left i ∧ left i ≤ l+mesh n ∧
      right i ≤ r ∧ r ≤ right i+mesh n ∧ left i < right i := by
  have hp := positive hs
  let j := ⌈l/mesh n⌉₊
  have hj : l ≤ (j:ℝ)*mesh n := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : (j:ℝ)*mesh n ≤ l+mesh n := by
    have he := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hl hp.le)) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at he
    unfold j
    linarith
  have hj' : j < nodes n := Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hp).mpr (by linarith)))
  let k := ⌊(r-j*mesh n)/mesh n⌋₊
  have hk : (k:ℝ)*mesh n ≤ r-j*mesh n :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (by linarith) hp.le))
  have hv := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((r-j*mesh n)/mesh n))
  change r-j*mesh n < ((k:ℝ)+1)*mesh n at hv
  have hk' : k < spans n W := Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hp).mpr
    (by linarith)))
  refine ⟨(⟨j,hj'⟩,⟨k,hk'⟩),hj,hu,?_,?_,?_⟩ <;> simp only [right,left] <;> linarith

variable {X : Sample n} {m K j : ℕ} {a : List Slack.Edge}

def paid (X : Sample n) (W l r : ℝ) :=
  ∑ i : Index n W, if right i ∈ Ioc l r then (tests n W i).indicator (fun _ => (1:ℝ)) X else 0

theorem split (hl : l ≤ s) (hr : s ≤ r) :
    paid X W l s + paid X W s r = paid X W l r := by
  unfold paid
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mem_Ioc]
  split_ifs <;> grind

theorem one (i : Index n W) (hi : right i ∈ Ioc l r) (he : X ∈ tests n W i) :
    1 ≤ paid X W l r := by
  unfold paid
  refine le_trans ?_ (Finset.single_le_sum (f:=fun z : Index n W =>
    if right z ∈ Ioc l r then (tests n W z).indicator (fun _ => (1:ℝ)) X else 0)
    (fun z _ => by split <;> simp [Set.indicator]; split <;> norm_num) (Finset.mem_univ i))
  simp [hi,he]

theorem path {F : ℝ → ℝ → ℝ} (q : Chain X K l r m s a)
    (h : ∀ b ∈ a, F b.1 b.2 ≤ paid X W b.1 b.2) : tally a F ≤ paid X W l r := by
  induction q with
  | single e _ => simpa [tally] using h _ (List.mem_singleton_self _)
  | cons e _ _ t ih =>
    rw [← split e.lt.le t.lt.le]
    simpa only [tally,List.map_cons,List.sum_cons] using add_le_add
      (h _ List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem across : ∑ i : Fin (j+1), paid X W (start i) (stop i) ≤ hits n W X := by
  unfold paid hits Insert.total
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  by_cases he : ∃ i : Fin (j+1), right z ∈ Ioc (start i) (stop i)
  · obtain ⟨i,hi⟩ := he
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hb
      exact ite_eq_right (fun h => Set.disjoint_left.mp (PoissonGrid.disjoint hb) h hi)
    · simp
  push Not at he
  simp only [ite_eq_right (he _),Finset.sum_const_zero]
  exact indicator_nonneg (fun _ _ => zero_le_one) _

end LongGrid
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
