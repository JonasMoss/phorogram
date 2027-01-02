module
public import HistogramAIC.LikelihoodScoreExceptions
import Mathlib.Tactic

/-! The two scheduled Poisson transports and the population secant budget.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair

open Growth MeasureTheory

variable {V W M γ ε : ℝ}

variable {c : ℝ}

def incrementLimit (n : ℕ) := (n:ℝ)^(3/100:ℝ)
def variationLimit (n : ℕ) := (n:ℝ)^(-(3/200):ℝ)
def failureLimit (n : ℕ) := (n:ℝ)^(-(1/8):ℝ)

theorem secant_budget (hw : 1 ≤ W) (hm : 0 < M) (γ : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (↑(Pair.joins n+1:ℕ):ℝ)*(2*(incrementLimit n * variationLimit n +
        8*height n W M γ * failureLimit n)) ≤ duration n*(ε*root n) := by
  have pow (p : ℝ) : Bound (fun n => (n:ℝ)^p) p 0 := by simpa [mon] using monoBound p 0
  have main := (pow (3/100)).mul (pow (-(3/200)))
  have rare := ((height_rate hw hm γ).scale 8).mul (pow (-(1/8)))
  have cost := blocks_rate.mul ((main.add (rare.fit (by norm_num))).scale 2)
  have hi : Bound (fun n => (duration n * root n)⁻¹) (3/50-1/3) 0 := by
    apply (monoBound (3/50-1/3) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp only [mon,duration,root,Real.rpow_zero,mul_one,one_mul,mul_inv,inv_inv,
      Real.rpow_sub hn.1,div_eq_mul_inv]
  have lim := (cost.div hi).vanish (by norm_num)
  filter_upwards [lim.eventually (ge_mem_nhds he),Growth.pos] with n h hn
  have := hn.1
  have hp : 0 < duration n * root n := by unfold duration root; positivity
  exact ((div_le_iff₀ hp).mp h).trans_eq (by ring)

variable {n : ℕ} [NeZero n] (A : Config n) (d : Fin 2) (i : Activation.Block n)

def move (t : ℝ) (w : Batch) :=
  (transport A d i (decode n (record i w))).shift i t w

theorem measurable_move (t : ℝ) : Measurable (move A d i t) := by
  fin_cases d
  · exact Broad.move_meas n (groupSize n) (cutoff n) A.h.base.floor_pos i t
  · exact (cell A).move_meas n (layout i) t

theorem inverse (t : ℝ) (w : Batch) : move A d i (-t) (move A d i t w) = w := by
  fin_cases d
  · exact Broad.move_inverse n (groupSize n) (cutoff n) A.h.base.floor_pos i t w
  · exact (cell A).move_inverse n (layout i) t w

theorem after (K : ℕ) (p t : ℝ) (w : Batch) :
    (scores A).after K p t d i w = (scores A).initial K p i (move A d i t w) := by
  let Y := decode n (record i w)
  let T := transport A d i Y
  have hs : T.Stops i := stops A d i Y
  change max (-A.cap) (min A.cap (bestValue K p i (T.motion Y t ∘ Y))) =
    max (-A.cap) (min A.cap (bestValue K p i (decode n (record i (T.shift i t w)))))
  rw [T.decode_shift hs,T.sample_eq]

/-- A measurable test of one block record. -/
def jumps (K : ℕ) (p : ℝ) : Set (ℝ → ℕ) :=
  {z | ∃ t ∈ ({A.duration,-A.duration} : Finset ℝ),
    incrementLimit n < |(scores A).moved K t p d i z - clipped n K A.cap p i z|}

theorem measurable_jumps (K : ℕ) (p : ℝ) : MeasurableSet (jumps A d i K p) := by
  unfold jumps
  simp only [Finset.mem_insert,Finset.mem_singleton,or_and_right,exists_or,exists_eq_left,Set.ofPred_or]
  have aux (t : ℝ) : MeasurableSet {z | incrementLimit n <
      |(scores A).moved K t p d i z - clipped n K A.cap p i z|} := by
    have h : Measurable ((scores A).moved K t p d i) :=
      measurable_const.max (measurable_const.min ((best_meas K p i).comp ((scores A).meas d i t)))
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using measurableSet_lt (measurable_const (a:=incrementLimit n))
      (h.sub (clipped_meas n K A.cap p i)).norm
  exact (aux _).union (aux _)


theorem comparison (K : ℕ) (p : ℝ)
    (shift : Shift (law n) (move A d i (-A.duration)) (variationLimit n))
    (rare : (law n).real (record i ⁻¹' jumps A d i K p) ≤ failureLimit n) :
    (scores A).Comparison K p (incrementLimit n) (variationLimit n) (failureLimit n) d i := by
  refine ⟨_,_,(measurable_jumps A d i K p).preimage (record_meas i),rare,shift,?_,?_⟩
  · intro w _
    have inv := inverse A d i (-A.duration) w
    rw [neg_neg] at inv
    change (scores A).after K p A.duration d i _ = _ ∧
      _ = (scores A).after K p (-A.duration) d i w
    rw [after,after,inv]
    exact ⟨rfl,rfl⟩
  intro w hw
  rw [abs_sub_comm ((scores A).initial K p i w)]
  exact ⟨le_of_not_gt (fun e => hw ⟨A.duration,by simp,e⟩),
    le_of_not_gt (fun e => hw ⟨-A.duration,by simp,e⟩)⟩

namespace Tuning
variable (T : Tuning c M)

def Changes : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (h : Scale n T.E)
    (ne : (MergePrice.mesh n T.V T.W M T.γ).Nonempty) d i,
    Shift (law n) (move (config h T.D T.C T.P ne) d i (-(duration n))) (variationLimit n)

def Rare : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (h : Scale n T.E)
    (ne : (MergePrice.mesh n T.V T.W M T.γ).Nonempty) d i,
    ∀ p ∈ MergePrice.mesh n T.V T.W M T.γ,
    (law n).real (record i ⁻¹' jumps (config h T.D T.C T.P ne) d i (pathCap n T.W) p)
      ≤ failureLimit n

theorem population (hm : 0 < M) (shift : T.Changes) (rare : T.Rare) : T.Population := by
  intro ε he
  have hw : 1 ≤ T.W := by linarith [T.hW,T.hV]
  filter_upwards [shift,rare,secant_budget hw hm T.γ he] with n hs hr hb
  intro inst h ne Z p hp
  have hn := h.base.pos
  exact (scores (config h T.D T.C T.P ne)).smooth (pathCap n T.W) p
    (show 0 < incrementLimit n by unfold incrementLimit; positivity)
    (fun b a => comparison _ b a _ _ (hs h ne b a) (hr h ne b a p hp)) hb

end Tuning
end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
