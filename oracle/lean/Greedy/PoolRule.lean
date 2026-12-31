import Greedy.Pool
import Greedy.TrueSite

/-!
# The trees of a sample as input for the displacement bounds

A greedy rule for the density 1 + b(x - 1/2), on the cuts of a sample, gives a rule on rescaled
knots. The accepted cuts along any word are cuts of the greedy tree.
-/

open MeasureTheory Set OracleCount GreedyStuck GreedyAffine GreedyLimits GreedyCoverage
  GreedyDisplacement GreedyEmpirical
noncomputable section
namespace GreedyPool

variable {n : ℕ} {b : ℝ} {X : Fin n → ℝ}

/-- Place and count of a cut. -/
def pt (c : Cut (List.ofFn X)) : Endpoint := ⟨c.x, c.k⟩

theorem pt_inj {c d : Cut (List.ofFn X)} (h : pt c = pt d) : c = d := by
  cases c; cases d; simp only [pt, Endpoint.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem binLoss_pt (b : ℝ) (l r : Cut (List.ofFn X)) :
    binLoss b n (pt l) (pt r) = loss (line b) l [] r := by
  simp only [GreedyAffine.binLoss, GreedyStuck.loss, hist, height, mass, pt, List.length_ofFn]

theorem line_cont (b : ℝ) : Continuous (line b) := by unfold line; fun_prop

theorem children_pt (b : ℝ) {l c r : Cut (List.ofFn X)} (h1 : l.x < c.x) (h2 : c.x < r.x) :
    children b n (pt l) (pt r) (pt c) = loss (line b) l [c] r := by
  rw [children, binLoss_pt, binLoss_pt]
  exact (loss_append (cs := []) (ds := []) (line_cont b) (increasing_nil.mpr h1)
    (increasing_nil.mpr h2)).symm

/-- Places in [0,1] with an allowed count. -/
def Valid (X : Fin n → ℝ) (e : Endpoint) : Prop :=
  ∃ c : Cut (List.ofFn X), pt c = e ∧ 0 ≤ c.x ∧ c.x ≤ 1

open Classical in
/-- The rule as a function of places and counts. -/
def choose (pick : Rule (List.ofFn X)) (l r : Endpoint) : Endpoint :=
  if h : Valid X l ∧ Valid X r then
    match pick h.1.choose h.2.choose with
    | none => l
    | some c => pt c
  else l

theorem choose_pt (pick : Rule (List.ofFn X)) {l r : Cut (List.ofFn X)} (hl : 0 ≤ l.x) (hl' : l.x ≤ 1)
    (hr : 0 ≤ r.x) (hr' : r.x ≤ 1) :
    choose pick (pt l) (pt r) = match pick l r with
      | none => pt l
      | some c => pt c := by
  have h : Valid X (pt l) ∧ Valid X (pt r) := ⟨⟨l, rfl, hl, hl'⟩, r, rfl, hr, hr'⟩
  have e1 := pt_inj h.1.choose_spec.1
  have e2 := pt_inj h.2.choose_spec.1
  rw [choose, dite_eq_left h, e1, e2]

def selector (pick : Rule (List.ofFn X)) (hp : Greedy (line b) pick) : Selector b n where
  valid := Valid X
  choose := choose pick
  midpoint := by
    rintro _ _ ⟨l, rfl, h1, h2⟩ ⟨r, rfl, h3, h4⟩ _
    refine ⟨pt (GreedyStuck.cutAt _ ((l.x+r.x)/2)), ⟨_, rfl, ?_, ?_⟩, rfl⟩ <;>
      simp only [GreedyStuck.cutAt] <;> linarith
  optimal := by
    rintro _ _ _ ⟨l, rfl, h1, h2⟩ ⟨r, rfl, h3, h4⟩ ⟨m, rfl, -, -⟩ h5 h6 hg
    have h5' : l.x < m.x := h5
    have h6' : m.x < r.x := h6
    rw [children_pt b h5' h6', binLoss_pt] at hg
    rw [choose_pt pick h1 h2 h3 h4]
    cases hc : pick l r with
    | none => exact absurd (hp.stop l r h1 (h5'.trans h6') h4 hc m h5' h6') hg.not_ge
    | some c =>
      obtain ⟨⟨h7, h8⟩, -, h9⟩ := hp.cut l r c h1 (h5'.trans h6') h4 hc
      refine ⟨⟨c, rfl, by linarith, by linarith⟩, h7, h8, ?_⟩
      rw [children_pt b h7 h8, children_pt b h5' h6']
      exact h9 m h5' h6'

/-- A cut in rescaled coordinates. The second entry is the centred count. -/
def kn (b : ℝ) (c : Cut (List.ofFn X)) : Knot := knot b b (scale n) n (pt c)

def ruleOf (hb : 0 < b) (hn : 0 < n) (pick : Rule (List.ofFn X)) (hp : Greedy (line b) pick) :
    GreedyDisplacement.Rule :=
  (selector pick hp).toRule (scale_pos hn) (cube n).symm b hb.ne'

variable {hb : 0 < b} {hn : 0 < n} {pick : Rule (List.ofFn X)} {hp : Greedy (line b) pick}

theorem valid_kn {c : Cut (List.ofFn X)} (h0 : 0 ≤ c.x) (h1 : c.x ≤ 1) :
    (ruleOf hb hn pick hp).valid (kn b c) := ⟨pt c, ⟨c, rfl, h0, h1⟩, rfl⟩

theorem pick_kn {l r : Cut (List.ofFn X)} (hl : 0 ≤ l.x) (hl' : l.x ≤ 1)
    (hr : 0 ≤ r.x) (hr' : r.x ≤ 1) : (ruleOf hb hn pick hp).pick (kn b l) (kn b r) =
      match pick l r with
      | none => kn b l
      | some c => kn b c := by
  have h := (selector pick hp).toRule_pick (scale_pos hn) (cube n).symm b hb.ne' (pt l) (pt r)
  refine h.trans ?_
  change knot b b (scale n) n (choose pick (pt l) (pt r)) = _
  rw [choose_pt pick hl hl' hr hr']
  cases pick l r <;> rfl

/-- Every accepted cut along a word is a cut of the greedy tree. -/
theorem run_mem (w : List Bool) : ∀ {l r : Cut (List.ofFn X)}, 0 ≤ l.x → l.x < r.x → r.x ≤ 1 →
    ∀ {c}, run (ruleOf hb hn pick hp) (kn b l) (kn b r) w = some c →
      ∃ d, ∃ e ∈ cuts pick d l r, c = kn b e := by
  induction w with
  | nil =>
    intro l r h0 h h1 c hc
    unfold run at hc
    split at hc
    case isFalse => simp at hc
    case isTrue ha =>
    have hc' := Option.some.inj hc
    rw [pick_kn h0 (h.le.trans h1) (h0.trans h.le) h1] at hc'
    cases hm : pick l r with
    | none =>
      have h2 := ha.2.2.1
      rw [pick_kn h0 (h.le.trans h1) (h0.trans h.le) h1, hm] at h2
      have h3 := ha.1
      simp only at h2
      linarith
    | some m =>
      rw [hm] at hc'
      exact ⟨1, m, by simp [cuts, hm], hc'.symm⟩
  | cons x w ih =>
    intro l r h0 h h1 c hc
    unfold run at hc
    split at hc
    case isFalse => simp at hc
    case isTrue ha =>
    rw [pick_kn h0 (h.le.trans h1) (h0.trans h.le) h1] at hc
    cases hm : pick l r with
    | none =>
      have h2 := ha.2.2.1
      rw [pick_kn h0 (h.le.trans h1) (h0.trans h.le) h1, hm] at h2
      have h3 := ha.1
      simp only at h2
      linarith
    | some m =>
      obtain ⟨⟨h2, h3⟩, -⟩ := hp.cut l r m h0 h h1 hm
      rw [hm] at hc
      cases x with
      | false =>
        obtain ⟨d, e, he, h4⟩ := ih h0 h2 (h3.le.trans h1) hc
        exact ⟨d+1, e, by rw [cuts, hm]; exact List.mem_append_left _ he, h4⟩
      | true =>
        obtain ⟨d, e, he, h4⟩ := ih (h0.trans h2.le) h3 h1 hc
        exact ⟨d+1, e, by rw [cuts, hm]; exact List.mem_append_right _ (List.mem_cons_of_mem _ he), h4⟩

/-- The tree from j equal bins, as a function of the sample, with a pool that may be larger. The
exceptional set holds the samples with ties. -/
def forest (hb : 0 < b) (hn : 0 < n) (pick : ∀ X : Fin n → ℝ, Rule (List.ofFn X))
    (hp : ∀ X, Greedy (line b) (pick X)) (P : (Fin n → ℝ) → Set ℝ) : Forest (Fin n → ℝ) where
  rule X := ruleOf hb hn (pick X) (hp X)
  bad := {X | ¬ Function.Injective X}
  left j i X := kn b (mark (List.ofFn X) j i)
  right j i X := kn b (mark (List.ofFn X) j (i+1))
  pool := P

theorem forest_grows {pick : ∀ X : Fin n → ℝ, Rule (List.ofFn X)} {j : ℕ}
    {hp : ∀ X, Greedy (line b) (pick X)} {P : (Fin n → ℝ) → Set ℝ}
    (hP : ∀ X, ∀ c ∈ treeCuts (pick X) j, scale n * c.x ∈ P X) :
    Grows n [j] (forest hb hn pick hp P) := by
  have one {j' : ℕ} (h : j' ∈ [j]) : j' = j := List.mem_singleton.mp h
  constructor
  · intro j' hj i hi X _
    obtain ⟨h0, h1, h2⟩ := mark_mem (X := List.ofFn X) hi
    refine ⟨valid_kn (hb := hb) (hn := hn) h0 (h1.le.trans h2), valid_kn (hb := hb) (hn := hn) (h0.trans h1.le) h2, ?_, ?_⟩
    · change scale n * (mark _ j' i).x = _
      rw [mark_x (by omega)]; ring
    · change scale n * (mark _ j' (i+1)).x - scale n * (mark _ j' i).x = _
      rw [mark_x (by omega), mark_x (by omega)]; push_cast; ring
  · intro j' hj i hi w X c hc _
    obtain ⟨h0, h1, h2⟩ := mark_mem (X := List.ofFn X) hi
    obtain ⟨d, e, he, rfl⟩ := run_mem (hb := hb) (hn := hn) w h0 h1 h2 hc
    obtain rfl := one hj
    exact hP X e ⟨i, hi, d, he⟩

/-- Without ties every cut stores the count of its place up to one observation. -/
theorem countKnot_cut (hn : 0 < n) (hX : Function.Injective X) {c : Cut (List.ofFn X)}
    (h0 : 0 ≤ c.x) (h1 : c.x ≤ 1) :
    CountKnot (line b) 1 X ⟨scale n * c.x, residual b (scale n) n (pt c)⟩ := by
  have ht := scale_pos hn
  have hk := c.k_mem hX
  refine ⟨mul_nonneg ht.le h0, mul_le_of_le_one_right ht.le h1, ?_⟩
  simp only [mul_div_cancel_left₀ _ ht.ne', prim_line_ext b ⟨h0, h1⟩]
  have : 1 * scale n * residual b (scale n) n (pt c) = (c.k:ℝ) - n * GreedyAffine.cdf b c.x := by
    unfold GreedyAffine.residual pt; field_simp
  rw [this, abs_le]
  constructor <;> linarith [hk.1, hk.2]

theorem forest_graph {pick : ∀ X : Fin n → ℝ, Rule (List.ofFn X)}
    {hp : ∀ X, Greedy (line b) (pick X)} {P : (Fin n → ℝ) → Set ℝ} :
    TrueGraph b n (forest hb hn pick hp P) := by
  intro X hX v hv
  have hinj : Function.Injective X := not_not.mp hX
  obtain ⟨_, ⟨c, rfl, h0, h1⟩, rfl⟩ := hv
  have h := countKnot_cut (b := b) hn hinj h0 h1
  refine ⟨h.1, h.2.1, ?_⟩
  have h2 := h.2.2
  simp only [knot, pilotPath_eq (scale_pos hn) (cube n).symm]
  convert h2 using 3
  field_simp
  rfl

end GreedyPool
