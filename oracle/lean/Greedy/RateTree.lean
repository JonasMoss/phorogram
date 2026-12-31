import Greedy.StuckSample
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Greedy splitting that knows the density

A rule says for each bin where to cut it, or to stop. It is greedy for f if it stops only where no
single cut lowers the loss, and otherwise makes a cut with the least loss. Ties may be broken in any
way. The cuts may be anywhere, and an observation at a cut may go to either side.

Splitting starts from the bin [0,1] and may go on for ever. The loss is the limit of the losses of the
histograms made by the first d generations of cuts.
-/

open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ}

/-- For each bin, given by its two ends, a cut or the decision to stop. -/
abbrev Rule (X : List ℝ) := Cut X → Cut X → Option (Cut X)

/-- The rule makes a best cut in every bin of [0,1] in which some cut lowers the loss, and stops in the
others. The loss is the integral of (H - f)^2, so the rule uses the true density. -/
structure Greedy (f : ℝ → ℝ) (pick : Rule X) : Prop where
  stop : ∀ l r : Cut X, 0 ≤ l.x → l.x < r.x → r.x ≤ 1 → pick l r = none →
    ∀ c : Cut X, l.x < c.x → c.x < r.x → loss f l [] r ≤ loss f l [c] r
  cut : ∀ l r c : Cut X, 0 ≤ l.x → l.x < r.x → r.x ≤ 1 → pick l r = some c →
    (l.x < c.x ∧ c.x < r.x) ∧ loss f l [c] r < loss f l [] r ∧
      ∀ d : Cut X, l.x < d.x → d.x < r.x → loss f l [c] r ≤ loss f l [d] r

/-- All cuts made in the bin from l to r by the first d generations, from left to right. -/
def cuts (pick : Rule X) : ℕ → Cut X → Cut X → List (Cut X)
  | 0, _, _ => []
  | d+1, l, r => match pick l r with
    | none => []
    | some c => cuts pick d l c ++ c :: cuts pick d c r

theorem count_lt_le (X : List ℝ) (x : ℝ) :
    X.countP (fun y => y < x) ≤ X.countP (fun y => y ≤ x) :=
  List.countP_mono_left fun y _ hy => by
    simp only [decide_eq_true_eq] at hy ⊢; exact hy.le

/-- The cut at x that sends an observation at x to the right. -/
def cutAt (X : List ℝ) (x : ℝ) : Cut X :=
  ⟨x, X.countP (fun y => y < x), le_rfl, count_lt_le X x⟩

/-- The left end of [0,1]. -/
def left (X : List ℝ) : Cut X := cutAt X 0

/-- The right end of [0,1]. An observation at 1 is in the last bin. -/
def right (X : List ℝ) : Cut X :=
  ⟨1, X.countP (fun y => y ≤ 1), count_lt_le X 1, le_rfl⟩

/-- Loss of the histogram on [0,1] after d generations of cuts. -/
def depthLoss (f : ℝ → ℝ) (pick : Rule X) (d : ℕ) : ℝ :=
  loss f (left X) (cuts pick d (left X) (right X)) (right X)

/-- Loss of the rule started from the single bin [0,1], when splitting goes on as long as it can. It
is the limit of the losses at depth d, see `Greedy.tendsto`. -/
def treeLoss (f : ℝ → ℝ) (pick : Rule X) : ℝ := ⨅ d, depthLoss f pick d

theorem loss_nonneg {l r : Cut X} {cs : List (Cut X)} (h : l.x ≤ r.x) : 0 ≤ loss f l cs r :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem cuts_append {l r c : Cut X} {cs ds : List (Cut X)} (h1 : Cuts l cs c) (h2 : Cuts c ds r) :
    Cuts l (cs ++ c :: ds) r := by
  induction cs generalizing l with
  | nil => exact increasing_cons.mpr ⟨increasing_nil.mp h1, h2⟩
  | cons a cs ih =>
    obtain ⟨h3, h4⟩ := increasing_cons.mp h1
    exact increasing_cons.mpr ⟨h3, ih h4⟩

/-- The loss of two neighbouring bins, each cut further, is the sum. -/
theorem loss_append (hf : Continuous f) {l r c : Cut X} {cs ds : List (Cut X)}
    (h1 : Cuts l cs c) (h2 : Cuts c ds r) :
    loss f l (cs ++ c :: ds) r = loss f l cs c + loss f c ds r := by
  have i1 (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have i2 (a b : ℝ) : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable a b
  induction cs generalizing l with
  | nil => exact (loss_cons (cuts_append h1 h2) (i1 _ _) (i2 _ _)).2 c ds rfl
  | cons a cs ih =>
    obtain ⟨h3, h4⟩ := increasing_cons.mp h1
    rw [List.cons_append, (loss_cons (increasing_cons.mpr ⟨h3, cuts_append h4 h2⟩)
      (i1 _ _) (i2 _ _)).2 a _ rfl, ih h4, (loss_cons h1 (i1 _ _) (i2 _ _)).2 a cs rfl, add_assoc]

variable {pick : Rule X}

theorem Greedy.cuts_ok (h : Greedy f pick) (d : ℕ) {l r : Cut X} (h0 : 0 ≤ l.x) (hlr : l.x < r.x)
    (h1 : r.x ≤ 1) : Cuts l (cuts pick d l r) r := by
  induction d generalizing l r with
  | zero => exact increasing_nil.mpr hlr
  | succ d ih =>
    rw [cuts]
    split
    · exact increasing_nil.mpr hlr
    · next c hc =>
      obtain ⟨⟨h2, h3⟩, -⟩ := h.cut l r c h0 hlr h1 hc
      exact cuts_append (ih h0 h2 (h3.le.trans h1)) (ih (h0.trans h2.le) h3 h1)

/-- A cut bin at depth d+1 is its two parts at depth d. -/
theorem Greedy.loss_succ (hf : Continuous f) (h : Greedy f pick) (d : ℕ) {l r c : Cut X}
    (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1) (hc : pick l r = some c) :
    loss f l (cuts pick (d+1) l r) r =
      loss f l (cuts pick d l c) c + loss f c (cuts pick d c r) r := by
  obtain ⟨⟨h2, h3⟩, -⟩ := h.cut l r c h0 hlr h1 hc
  simp only [cuts, hc]
  exact loss_append hf (h.cuts_ok d h0 h2 (h3.le.trans h1)) (h.cuts_ok d (h0.trans h2.le) h3 h1)

/-- One more generation never raises the loss. -/
theorem Greedy.loss_step (hf : Continuous f) (h : Greedy f pick) (d : ℕ) {l r : Cut X}
    (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1) :
    loss f l (cuts pick (d+1) l r) r ≤ loss f l (cuts pick d l r) r := by
  induction d generalizing l r with
  | zero =>
    cases hc : pick l r with
    | none => simp [cuts, hc]
    | some c =>
      simp only [cuts, hc, List.nil_append]
      exact (h.cut l r c h0 hlr h1 hc).2.1.le
  | succ d ih =>
    cases hc : pick l r with
    | none => simp [cuts, hc]
    | some c =>
      obtain ⟨⟨h2, h3⟩, -⟩ := h.cut l r c h0 hlr h1 hc
      rw [h.loss_succ hf _ h0 hlr h1 hc, h.loss_succ hf _ h0 hlr h1 hc]
      exact add_le_add (ih h0 h2 (h3.le.trans h1)) (ih (h0.trans h2.le) h3 h1)

theorem Greedy.antitone (hf : Continuous f) (h : Greedy f pick) {l r : Cut X}
    (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1) :
    Antitone fun d => loss f l (cuts pick d l r) r :=
  antitone_nat_of_succ_le fun d => h.loss_step hf d h0 hlr h1

theorem depthLoss_bdd (f : ℝ → ℝ) (pick : Rule X) : BddBelow (range (depthLoss f pick)) :=
  ⟨0, by rintro _ ⟨d, rfl⟩; exact loss_nonneg zero_le_one⟩

theorem treeLoss_nonneg (f : ℝ → ℝ) (pick : Rule X) : 0 ≤ treeLoss f pick :=
  Real.iInf_nonneg fun _ => loss_nonneg zero_le_one

theorem treeLoss_le (f : ℝ → ℝ) (pick : Rule X) (d : ℕ) : treeLoss f pick ≤ depthLoss f pick d :=
  ciInf_le (depthLoss_bdd f pick) d

/-- The loss of greedy splitting is the limit along the depth. -/
theorem Greedy.tendsto (hf : Continuous f) (h : Greedy f pick) :
    Tendsto (depthLoss f pick) atTop (𝓝 (treeLoss f pick)) :=
  tendsto_atTop_ciInf (h.antitone hf le_rfl zero_lt_one le_rfl) (depthLoss_bdd f pick)

end GreedyStuck
