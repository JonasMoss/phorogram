module
public import HistogramAIC.LikelihoodDecodedMotion
import Mathlib.Tactic

/-! Measurable paired scores and their action on original block paths.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace ScorePair
open LocalData MeasureTheory

structure Config (n : ℕ) where
  E : ℕ
  h : Scale n E
  D : ℕ
  C : ℕ
  P : ℕ
  mesh : Finset ℝ
  nonempty : mesh.Nonempty
  duration : ℝ
  pos : 0 < duration
  cap : ℝ
  nonneg : 0 ≤ cap

variable {n : ℕ} [NeZero n] (A : Config n) (X : Sample n)
  (d : Fin 2) (i : Activation.Block n)

def cell := rule A.h A.D A.P (price n A.C)

def transport (Y : Sample n) : Transport n :=
  if d = 0 then Broad.choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le
    A.h.base.floor_pos Y
  else (cell A).transport Y (lower A.E i) (upper A.E i) (start i) (stop i)

def scores : Moves n (Pair.joins n) where
  mesh := A.mesh
  nonempty := A.nonempty
  step := A.duration
  pos := A.pos
  B := A.cap
  nonneg := A.nonneg
  φ b a z := (transport A b a (decode n z)).motion (decode n z)
  meas b a t := by
    by_cases e : b = 0
    · simp only [transport,ite_eq_left e]
      exact (Broad.path_meas _ _ _ _ t).comp (decode_meas n)
    simp only [transport,ite_eq_right e]
    exact ((cell A).path_meas n (layout a) t).comp (decode_meas n)

def speeds := speedAt (transport A d i (sample i X)) (sample i X)

theorem sum_eq (cuts : Activation.Block n → List Slack.Edge) (t : ℝ) :
    Moves.sum cuts (fun b a => slope X ((scores A).localMap X b a) (speeds A X b a)) t =
      Combined A.h A.D A.C A.P X cuts t t := by
  unfold Moves.sum Combined
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_two]
  have he : speeds A X 1 a = LocalData.velocity A.h A.D A.C A.P a X := by
    funext u x
    have hd := (transport A 1 a (sample a X)).deriv (sample a X) x u
    exact hd.unique ((cell A).path_deriv (sample a X) (layout a)
      ((equal_blocks _).1.lo a) ((equal_blocks _).1.hi a) u x)
  dsimp only
  rw [he]
  rfl

theorem stops (Y : Sample n) : (transport A d i Y).Stops i := by
  unfold transport
  split
  · exact Broad.stops _ i _
  · exact (cell A).stops Y (layout i)

theorem stable (t : ℝ) : Stable X (start i) (stop i) ((scores A).localMap X d i t) := by
  have hs : Stable (sample i X) (start i) (stop i) ((scores A).localMap X d i t) := by
    change Stable _ _ _ ((transport A d i (sample i X)).motion (sample i X) t)
    unfold transport
    split
    · exact selected_stable _ _ _ i (draw n X) t
    · exact (cell A).motion_stable _ _ _ _ _ (layout i) t
  intro x y hx hxy hy u v
  have hm := (decode_match i X).symm
  exact hs x y hx hxy hy (cut hm hx (hxy.le.trans hy) u) (cut hm (hx.trans hxy.le) hy v)


theorem test {K u : ℕ} {e : ℝ}
    {counts : Activation.Block n → ℕ} {values : Activation.Block n → ℝ}
    {cuts : Activation.Block n → List Slack.Edge}
    (paths : ∀ a, Chain X K (start a) (stop a) (counts a) (values a) (cuts a))
    (hb : ∀ t ∈ Icc (-A.duration) A.duration, ∀ b a,
      sumOn (cuts a) (reward X ((scores A).localMap X b a)) t -
        ((scores A).blocks K).price u*counts a ≤ A.cap)
    (he : ∀ t ∈ Icc (-A.duration) A.duration,
      |Combined A.h A.D A.C A.P X cuts t t - gap u X| ≤ e) :
    Motion ((scores A).blocks K) X u e (∑ a, values a) (↑(∑ a, counts a : ℕ)) := by
  refine (scores A).test (v:=speeds A X) paths ?_ ?_ ?_ ?_ ?_ ?_ hb ?_
  · exact fun b a x => (transport A b a (sample a X)).zero _ x
  · exact fun t _ b a => (transport A b a (sample a X)).mono _ t
  · exact fun t _ b a => (transport A b a (sample a X)).fixed _ _ t
      (fun Y => (stops A b a (sample a X) Y).1)
  · exact fun t _ b a => (transport A b a (sample a X)).fixed _ _ t
      (fun Y => (stops A b a (sample a X) Y).2.1)
  · exact fun t _ b a x _ => (transport A b a (sample a X)).deriv _ x t
  · exact fun t _ b a => Chain.width (paths a) (stable A X b a t)
  · intro t ht
    rw [sum_eq]
    exact he t ht


omit [NeZero n] in
theorem transfer {Y : Sample n} {a : Activation.Block n} {l r s : ℝ} {K k : ℕ}
    {edges : List Slack.Edge} (h : Match a X Y) (hl : start a ≤ l) (hr : r ≤ stop a)
    (path : Chain X K l r k s edges) (φ v : Map) (t : ℝ) :
    Chain Y K l r k s edges ∧
    sumOn edges (slope X φ v) t = sumOn edges (slope Y φ v) t := by
  induction path with
  | single e c =>
    refine ⟨?_,by simp [sumOn,LocalData.deriv h hl hr]⟩
    rw [h.gain_eq hl hr e.lt]
    exact .single (bin h hl hr e) (by unfold cap; rw [← h.count hl hr]; exact c)
  | cons e c o tail ih =>
    have hu := tail.lt.le.trans hr
    have ht := hl.trans_lt e.lt
    obtain ⟨p,eq⟩ := ih ht.le hr
    refine ⟨?_,?_⟩
    · rw [h.gain_eq hl hu e.lt]
      refine .cons (bin h hl hu e) (by unfold cap; rw [← h.count hl hu]; exact c) ?_ p
      obtain ⟨k,rfl⟩ := o
      obtain ⟨σ,hσ⟩ := h
      exact ⟨σ k,(hσ k (.inl ⟨ht,hu⟩)).symm⟩
    · simp only [sumOn,List.map_cons,List.sum_cons] at eq ⊢
      rw [LocalData.deriv h hl hu,eq]

theorem clip {K k : ℕ} {s t U c N p B b q : ℝ} {edges : List Slack.Edge} {v : Map}
    (g : BlockTest X K (start i) (stop i) c N p B b)
    (speed : Speed (sample i X) (2*K) (start i) (stop i) A.duration U 0
      ((scores A).localMap X d i) v)
    (path : Chain X (2*K) (start i) (stop i) k s edges)
    (ht : t ∈ Icc (-A.duration) A.duration)
    (margin : A.duration*U ≤ p-b) (hp : p ≤ q) (budget : (p-b)*B ≤ A.cap) :
    sumOn edges (reward X ((scores A).localMap X d i)) t - q*k ≤ A.cap := by
  have hs : Speed X (2*K) (start i) (stop i) A.duration U 0 ((scores A).localMap X d i) v := by
    refine { speed with speed := ?_ }
    intro k s a path t ht
    obtain ⟨pa,eq⟩ := transfer X (decode_match i X).symm le_rfl le_rfl path
      ((scores A).localMap X d i) v t
    rw [eq]
    exact speed.speed pa t ht
  exact (moved_cap g hs path ht margin hp).trans (by simpa using budget)

end ScorePair
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
