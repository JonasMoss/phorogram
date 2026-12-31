import Greedy.RuleStep
import Greedy.BlockMain

/-!
# The cuts of the greedy trees as measurable functions

`stepRule` is the greedy rule made from the measurable step. A word of left and right turns leads to a
bin of the tree, and the cut of that bin is a measurable function of the sample. So the pool of the cuts of all
blocks and starts is a countable family of measurable points (`mem_blockPool`).
-/

open MeasureTheory Set GreedyStuck GreedyBlock
noncomputable section
namespace GreedyRule

variable {n : ℕ}

/-- The properties of the step in `exists_step`. -/
structure IsStep (step : State n → Pt) : Prop where
  meas : Measurable step
  empty : ∀ σ, σ.2.2.2.1 ≤ σ.2.2.1.1 → step σ = σ.2.2.1
  best : ∀ (X : Fin n → ℝ) (a β : ℝ) (l r : Cut (List.ofFn X)), l.x < r.x →
      (step (X, (a,β), pe l, pe r) = pe l ∧
        ∀ c : Cut (List.ofFn X), l.x < c.x → c.x < r.x → loss (lineAt a β) l [] r ≤ loss (lineAt a β) l [c] r) ∨
      ∃ c : Cut (List.ofFn X), step (X, (a,β), pe l, pe r) = pe c ∧ (l.x < c.x ∧ c.x < r.x) ∧
        loss (lineAt a β) l [c] r < loss (lineAt a β) l [] r ∧
        ∀ d : Cut (List.ofFn X), l.x < d.x → d.x < r.x → loss (lineAt a β) l [c] r ≤ loss (lineAt a β) l [d] r

variable {step : State n → Pt} {X : Fin n → ℝ} {a β : ℝ}

open Classical in
/-- The greedy rule on the cuts of the sample X that uses the step. -/
def stepRule (step : State n → Pt) (X : Fin n → ℝ) (L : ℝ × ℝ) : Rule (List.ofFn X) := fun l r =>
  if h : ∃ c : Cut (List.ofFn X), step (X, L, pe l, pe r) = pe c ∧ l.x < c.x ∧ c.x < r.x then some h.choose else none

theorem stepRule_some {L : ℝ × ℝ} {l r c : Cut (List.ofFn X)} (h : stepRule step X L l r = some c) :
    step (X, L, pe l, pe r) = pe c ∧ l.x < c.x ∧ c.x < r.x := by
  unfold stepRule at h
  split at h
  · next h1 => obtain rfl := Option.some.inj h; exact h1.choose_spec
  · simp at h

theorem stepRule_none (hs : IsStep step) {l r : Cut (List.ofFn X)} (h : stepRule step X (a,β) l r = none) :
    step (X, (a,β), pe l, pe r) = pe l := by
  by_cases hlr : l.x < r.x
  · rcases hs.best X a β l r hlr with h1 | ⟨c, h1, h2, -⟩
    · exact h1.1
    · unfold stepRule at h
      rw [dite_eq_left ⟨c, h1, h2⟩] at h
      simp at h
  · exact hs.empty _ (not_lt.mp hlr)

/-- The rule is greedy for the line. -/
theorem stepRule_greedy (hs : IsStep step) : Greedy (lineAt a β) (stepRule step X (a,β)) := by
  constructor
  · intro l r _ hlr _ h
    rcases hs.best X a β l r hlr with h1 | ⟨c, h1, h2, -⟩
    · exact h1.2
    · have h3 := stepRule_none hs h
      rw [h1] at h3
      obtain rfl := pe_inj h3
      exact absurd h2.1 (lt_irrefl _)
  · intro l r c _ hlr _ h
    obtain ⟨h1, h2⟩ := stepRule_some h
    rcases hs.best X a β l r hlr with h3 | ⟨d, h3, h4⟩
    · rw [h1] at h3
      obtain rfl := pe_inj h3.1
      exact absurd h2.1 (lt_irrefl _)
    · rw [h1] at h3
      obtain rfl := pe_inj h3
      exact h4

/-- The bin at the end of a word. The turn true goes to the right part. -/
def walk (step : State n → Pt) : List Bool → State n → State n
  | [], σ => σ
  | true :: w, σ => walk step w (σ.1, σ.2.1, step σ, σ.2.2.2)
  | false :: w, σ => walk step w (σ.1, σ.2.1, σ.2.2.1, step σ)

theorem walk_meas (hs : Measurable step) : ∀ w, Measurable (walk step w)
  | [] => measurable_id
  | true :: w => (walk_meas hs w).comp (by fun_prop)
  | false :: w => (walk_meas hs w).comp (by fun_prop)

/-- The cut at the end of a word, and the condition that this bin is cut. -/
def tip (step : State n → Pt) (w : List Bool) (σ : State n) : Pt := step (walk step w σ)

def Live (step : State n → Pt) (w : List Bool) (σ : State n) : Prop := (walk step w σ).2.2.1.1 < (tip step w σ).1

theorem live_true (w : List Bool) (σ : State n) :
    Live step (true :: w) σ ↔ Live step w (σ.1, σ.2.1, step σ, σ.2.2.2) := Iff.rfl

theorem live_false (w : List Bool) (σ : State n) :
    Live step (false :: w) σ ↔ Live step w (σ.1, σ.2.1, σ.2.2.1, step σ) := Iff.rfl

theorem tip_true (w : List Bool) (σ : State n) : tip step (true :: w) σ = tip step w (σ.1, σ.2.1, step σ, σ.2.2.2) := rfl

theorem tip_false (w : List Bool) (σ : State n) : tip step (false :: w) σ = tip step w (σ.1, σ.2.1, σ.2.2.1, step σ) := rfl

/-- After a bin that is not cut there is no cut. -/
theorem stopped (hs : IsStep step) : ∀ (w : List Bool) (σ : State n), step σ = σ.2.2.1 → ¬Live step w σ
  | [], σ, h => by unfold Live tip walk; rw [h]; exact lt_irrefl _
  | true :: w, σ, h => by
    rw [live_true, h]; exact stopped hs w σ h
  | false :: w, σ, h => by
    rw [live_false, h]; exact stopped hs w (σ.1, σ.2.1, σ.2.2.1, σ.2.2.1) (hs.empty _ le_rfl)

/-- The cuts of the tree are the points at the ends of the words. -/
theorem mem_cuts (hs : IsStep step) {l r c : Cut (List.ofFn X)} :
    (∃ d, c ∈ cuts (stepRule step X (a,β)) d l r) ↔
      ∃ w, Live step w (X, (a,β), pe l, pe r) ∧ pe c = tip step w (X, (a,β), pe l, pe r) := by
  constructor
  · rintro ⟨d, hd⟩
    induction d generalizing l r with
    | zero => simp [cuts] at hd
    | succ d ih =>
      cases hp : stepRule step X (a,β) l r with
      | none => simp [cuts, hp] at hd
      | some m =>
        obtain ⟨h1, h2, h3⟩ := stepRule_some hp
        simp only [cuts, hp, List.mem_append, List.mem_cons] at hd
        rcases hd with hd | rfl | hd
        · obtain ⟨w, w1, w2⟩ := ih hd
          exact ⟨false :: w, by rw [live_false, h1]; exact w1, by rw [tip_false, h1]; exact w2⟩
        · exact ⟨[], by unfold Live tip walk; rw [h1]; exact h2, h1.symm⟩
        · obtain ⟨w, w1, w2⟩ := ih hd
          exact ⟨true :: w, by rw [live_true, h1]; exact w1, by rw [tip_true, h1]; exact w2⟩
  · rintro ⟨w, h1, h2⟩
    induction w generalizing l r with
    | nil =>
      cases hp : stepRule step X (a,β) l r with
      | none => exact absurd h1 (stopped hs [] _ (stepRule_none hs hp))
      | some m =>
        have h3 : pe c = pe m := h2.trans (stepRule_some hp).1
        obtain rfl := pe_inj h3
        exact ⟨1, by simp [cuts, hp]⟩
    | cons b w ih =>
      cases hp : stepRule step X (a,β) l r with
      | none => exact absurd h1 (stopped hs _ _ (stepRule_none hs hp))
      | some m =>
        have h3 := (stepRule_some hp).1
        cases b with
        | false =>
          obtain ⟨d, hd⟩ := ih (l := l) (r := m) (by rw [live_false, h3] at h1; exact h1)
            (by rw [tip_false, h3] at h2; exact h2)
          exact ⟨d+1, by simp [cuts, hp, hd]⟩
        | true =>
          obtain ⟨d, hd⟩ := ih (l := m) (r := r) (by rw [live_true, h3] at h1; exact h1)
            (by rw [tip_true, h3] at h2; exact h2)
          exact ⟨d+1, by simp [cuts, hp, hd]⟩

/-- The point at the end of a word is a cut, if its bin is cut. -/
theorem live_cut (hs : IsStep step) : ∀ (w : List Bool) (l r : Cut (List.ofFn X)), Live step w (X, (a,β), pe l, pe r) →
    ∃ c : Cut (List.ofFn X), pe c = tip step w (X, (a,β), pe l, pe r) := by
  intro w
  induction w with
  | nil =>
    intro l r h
    cases hp : stepRule step X (a,β) l r with
    | none => exact absurd h (stopped hs [] _ (stepRule_none hs hp))
    | some m => exact ⟨m, (stepRule_some hp).1.symm⟩
  | cons b w ih =>
    intro l r h
    cases hp : stepRule step X (a,β) l r with
    | none => exact absurd h (stopped hs _ _ (stepRule_none hs hp))
    | some m =>
      have h3 := (stepRule_some hp).1
      cases b with
      | false => rw [live_false, h3] at h; rw [tip_false, h3]; exact ih l m h
      | true => rw [live_true, h3] at h; rw [tip_true, h3]; exact ih m r h

/-! ### The pool of all blocks -/

/-- A block, and then either its left end, or a start j, one of its j parts and a word. -/
abbrev Entry := ℕ × Option (ℕ × ℕ × List Bool)

/-- The bin where the tree of an entry starts, for the lines A in the M blocks. -/
def rootOf (M : ℕ) (A : ℕ → (Fin n → ℝ) → ℝ × ℝ) (i j s : ℕ) (X : Fin n → ℝ) : State n :=
  (X, A i X, pe (node (List.ofFn X) (lo M i) (lo M (i+1)) j s), pe (node (List.ofFn X) (lo M i) (lo M (i+1)) j (s+1)))

def point (step : State n → Pt) (M : ℕ) (A : ℕ → (Fin n → ℝ) → ℝ × ℝ) : Entry → (Fin n → ℝ) → Pt
  | (i, none), X => pe (cutAt (List.ofFn X) (lo M i))
  | (i, some (j, s, w)), X => tip step w (rootOf M A i j s X)

def Here (step : State n → Pt) (M : ℕ) (js : List ℕ) (A : ℕ → (Fin n → ℝ) → ℝ × ℝ) : Entry → (Fin n → ℝ) → Prop
  | (i, none), _ => i < M
  | (i, some (j, s, w)), X => i < M ∧ j ∈ js ∧ s < j ∧ Live step w (rootOf M A i j s X)

theorem cutAt_meas (x : ℝ) : Measurable fun X : Fin n → ℝ => pe (cutAt (List.ofFn X) x) :=
  measurable_const.prodMk (count_lt_meas.comp (measurable_id.prodMk measurable_const))

theorem root_meas {M : ℕ} {A : ℕ → (Fin n → ℝ) → ℝ × ℝ} (hA : ∀ i, Measurable (A i)) (i j s : ℕ) :
    Measurable (rootOf M A i j s) :=
  measurable_id.prodMk ((hA i).prodMk ((cutAt_meas _).prodMk (cutAt_meas _)))

theorem point_meas (hs : Measurable step) {M : ℕ} {A : ℕ → (Fin n → ℝ) → ℝ × ℝ} (hA : ∀ i, Measurable (A i)) :
    ∀ e, Measurable (point step M A e)
  | (_, none) => cutAt_meas _
  | (_, some (_, _, w)) => (hs.comp (walk_meas hs w)).comp (root_meas hA _ _ _)

theorem here_meas (hs : Measurable step) {M : ℕ} {js : List ℕ} {A : ℕ → (Fin n → ℝ) → ℝ × ℝ} (hA : ∀ i, Measurable (A i)) :
    ∀ e, MeasurableSet {X | Here step M js A e X}
  | (_, none) => MeasurableSet.const _
  | (i, some (j, s, w)) => by
    have h : MeasurableSet {σ : State n | Live step w σ} := by
      have h1 := walk_meas hs w
      exact measurableSet_lt (by fun_prop) (hs.comp h1).fst
    change MeasurableSet ({X | i < M} ∩ ({X | j ∈ js} ∩ ({X | s < j} ∩ rootOf M A i j s ⁻¹' {σ | Live step w σ})))
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (root_meas hA i j s h)))

/-- **The pool as a countable family of measurable points.** -/
theorem mem_blockPool (hs : IsStep step) {M : ℕ} {js : List ℕ} {A : ℕ → (Fin n → ℝ) → ℝ × ℝ} {X : Fin n → ℝ}
    {c : Cut (List.ofFn X)} : c ∈ blockPool M js (fun i _ => stepRule step X (A i X)) ↔
      ∃ e, Here step M js A e X ∧ pe c = point step M A e X := by
  constructor
  · rintro ⟨i, hi, ⟨j, hj, s, hs', d, hd⟩ | rfl⟩
    · obtain ⟨w, h1, h2⟩ := (mem_cuts hs (a := (A i X).1) (β := (A i X).2)).mp ⟨d, hd⟩
      exact ⟨(i, some (j, s, w)), ⟨hi, hj, hs', h1⟩, h2⟩
    · exact ⟨(i, none), hi, rfl⟩
  · rintro ⟨⟨i, _ | ⟨j, s, w⟩⟩, h1, h2⟩
    · exact ⟨i, h1, Or.inr (pe_inj h2)⟩
    · obtain ⟨hi, hj, hs', h3⟩ := h1
      obtain ⟨d, hd⟩ := (mem_cuts hs (a := (A i X).1) (β := (A i X).2)).mpr ⟨w, h3, h2⟩
      exact ⟨i, hi, Or.inl ⟨j, hj, s, hs', d, hd⟩⟩

theorem here_cut (hs : IsStep step) {M : ℕ} {js : List ℕ} {A : ℕ → (Fin n → ℝ) → ℝ × ℝ} {X : Fin n → ℝ} :
    ∀ e, Here step M js A e X → ∃ c : Cut (List.ofFn X), pe c = point step M A e X
  | (_, none), _ => ⟨_, rfl⟩
  | (i, some (_, _, w)), h => live_cut hs (a := (A i X).1) (β := (A i X).2) w _ _ h.2.2.2

end GreedyRule
