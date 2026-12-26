module

public import TameBins.FlatChord
import Mathlib.Tactic

/-!
# The loss of a chain of knots, against a constant density

`c` is a constant height, `lev z = z.2 - n c z.1` the count at a knot minus the count of the
constant density, and `flow t = n ∫₀ᵗ f - n c t`. Then `n²` times the loss of a bin is `tau` minus a
difference of a function of the two knots (`binLoss_tau`). So two chains between the same two knots
compare as the sums of `tau` (`best_tau`). If `flow` is nearly constant at the knots, the sum of
`tau`
is at least the square of the rise over the length (`tau_chain`, Cauchy-Schwarz).
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto loss binLoss height)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (core_iff)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {c : ℝ} {p q : Knot}
  {u v m m' l : List Knot}

/-! ## Sums over bins -/

/-- A sum over the bins of a list of knots. -/
def bins (g : Knot → Knot → ℝ) : List Knot → ℝ
  | p :: q :: s => g p q + bins g (q :: s)
  | _ => 0

@[simp] theorem bins_nil (g : Knot → Knot → ℝ) : bins g [] = 0 := rfl
@[simp] theorem bins_one (g : Knot → Knot → ℝ) (p : Knot) : bins g [p] = 0 := rfl
@[simp] theorem bins_cons₂ (g : Knot → Knot → ℝ) (p q : Knot) (s : List Knot) :
    bins g (p :: q :: s) = g p q + bins g (q :: s) := rfl

theorem bins_append (g : Knot → Knot → ℝ) (u : List Knot) (p : Knot) (v : List Knot) :
    bins g (u ++ p :: v) = bins g (u ++ [p]) + bins g (p :: v) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases u with
    | nil => cases v <;> simp
    | cons b u =>
      simp only [List.cons_append, bins_cons₂] at ih ⊢
      rw [ih]; ring

theorem bins_add (g g' : Knot → Knot → ℝ) :
    ∀ l, bins (fun p q => g p q + g' p q) l = bins g l + bins g' l
  | [] => by simp
  | [_] => by simp
  | p :: q :: s => by simp only [bins_cons₂, bins_add g g' (q :: s)]; ring

theorem bins_mul (a : ℝ) (g : Knot → Knot → ℝ) : ∀ l, bins (fun p q => a * g p q) l = a * bins g l
  | [] => by simp
  | [_] => by simp
  | p :: q :: s => by simp only [bins_cons₂, bins_mul a g (q :: s)]; ring

/-- Termwise comparison along a sorted list. -/
theorem bins_le {R : Knot → Knot → Prop} {g g' : Knot → Knot → ℝ} :
    ∀ {l : List Knot}, l.Pairwise R → (∀ z ∈ l, ∀ z' ∈ l, R z z' → g z z' ≤ g' z z') →
      bins g l ≤ bins g' l
  | [], _, _ => le_rfl
  | [_], _, _ => le_rfl
  | p :: q :: s, hl, H => by
    simp only [bins_cons₂]
    have h1 := (List.pairwise_cons.1 hl).1 q (by simp)
    exact add_le_add (H p (by simp) q (by simp) h1) (bins_le (List.pairwise_cons.1 hl).2
      fun z hz z' hz' => H z (List.mem_cons_of_mem _ hz) z' (List.mem_cons_of_mem _ hz'))

theorem bins_ends' (a : Knot → ℝ) (ha : ∀ z, 0 ≤ a z) :
    ∀ (z : Knot) (s : List Knot), bins (fun p q => a p + a q) (z :: s) + a z ≤
      2 * ((z :: s).map a).sum
  | z, [] => by simp; linarith [ha z]
  | p, q :: s => by
    have := bins_ends' a ha q s
    simp only [bins_cons₂, List.map_cons, List.sum_cons] at this ⊢
    linarith [ha p]

/-- Each knot is in at most two bins. -/
theorem bins_ends (a : Knot → ℝ) (ha : ∀ z, 0 ≤ a z) :
    ∀ l : List Knot, bins (fun p q => a p + a q) l ≤ 2 * (l.map a).sum
  | [] => by simp
  | z :: s => by linarith [bins_ends' a ha z s, ha z]

/-! ## The loss against a constant density -/

/-- The count at a knot minus the count of the constant density. -/
def lev (n : ℕ) (c : ℝ) (z : Knot) : ℝ := z.2 - n * c * z.1

/-- `n` times the distribution function of `f` minus that of the constant density. -/
def flow (f : ℝ → ℝ) (n : ℕ) (c t : ℝ) : ℝ := n * (∫ x in (0 : ℝ)..t, f x) - n * c * t

/-- The part of `n²` times the loss of a bin that matters. -/
def tau (f : ℝ → ℝ) (n : ℕ) (c : ℝ) (p q : Knot) : ℝ :=
  ((lev n c q - lev n c p) ^ 2 - 2 * (lev n c q - lev n c p) * (flow f n c q.1 - flow f n c p.1)) /
    (q.1 - p.1)

/-- What adds up along a chain. -/
def pot (f : ℝ → ℝ) (n : ℕ) (c : ℝ) (z : Knot) : ℝ :=
  n ^ 2 * c ^ 2 * z.1 + 2 * n * c * flow f n c z.1

theorem binLoss_tau (hf : Integrable f) (hn : 0 < n) (h : p.1 < q.1) :
    n ^ 2 * binLoss f n p q = tau f n c p q - (pot f n c q - pot f n c p) := by
  have e : ∫ x in p.1..q.1, f x = (∫ x in (0 : ℝ)..q.1, f x) - ∫ x in (0 : ℝ)..p.1, f x :=
    (intervalIntegral.integral_interval_sub_left hf.intervalIntegrable
      hf.intervalIntegrable).symm
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have d0 : q.1 - p.1 ≠ 0 := (sub_pos.2 h).ne'
  simp only [binLoss, height, tau, pot, flow, lev, e]
  field_simp
  ring

theorem loss_tau (hf : Integrable f) (hn : 0 < n) :
    ∀ (p : Knot) (m : List Knot) (q : Knot), (p :: (m ++ [q])).Pairwise Rel →
      n ^ 2 * loss f n (p :: (m ++ [q])) = bins (tau f n c) (p :: (m ++ [q])) -
        (pot f n c q - pot f n c p)
  | p, [], q, h => by
    simp only [List.nil_append, loss, bins_cons₂, bins_one, add_zero]
    exact binLoss_tau hf hn ((List.pairwise_cons.1 h).1 q (by simp)).1
  | p, a :: m, q, h => by
    have h1 := ((List.pairwise_cons.1 h).1 a (by simp)).1
    have ih := loss_tau hf hn a m q (List.pairwise_cons.1 h).2
    simp only [List.cons_append, loss, bins_cons₂] at ih ⊢
    rw [mul_add, ih, binLoss_tau hf hn h1]; ring

/-! ## Comparing two chains -/

theorem loss_split (u : List Knot) (p : Knot) (m : List Knot) (q : Knot) (v : List Knot) :
    loss f n (u ++ p :: (m ++ q :: v)) =
      loss f n (u ++ [p]) + loss f n (p :: (m ++ [q])) + loss f n (q :: v) := by
  rw [FreeCuts.loss_append u p, show p :: (m ++ q :: v) = (p :: m) ++ q :: v by simp,
    FreeCuts.loss_append (p :: m) q v]
  simp only [List.cons_append]; ring

/-- Another chain between the same two knots gives a core. -/
theorem core_swap (h : IsCore D X (u ++ p :: (m ++ q :: v))) (h1 : (p :: (m' ++ [q])).Pairwise Rel)
    (h2 : ∀ z ∈ m', z ∈ knots D X) : IsCore D X (u ++ p :: (m' ++ q :: v)) := by
  obtain ⟨-, g1, g2, g3, g4⟩ := core_iff.1 h
  have hu : ∀ a ∈ u, Rel a p := fun a ha =>
    (List.pairwise_append.1 g1).2.2 a ha p (by simp)
  have g1' : (p :: (m ++ q :: v)).Pairwise Rel := (List.pairwise_append.1 g1).2.1
  have hv : ∀ b ∈ v, Rel q b := by
    have := (List.pairwise_cons.1 g1').2
    rw [List.pairwise_append] at this
    exact fun b hb => (List.pairwise_cons.1 this.2.1).1 b hb
  have hvv : v.Pairwise Rel := by
    have := (List.pairwise_cons.1 g1').2
    exact (List.pairwise_cons.1 (List.pairwise_append.1 this).2.1).2
  have hpq := (List.pairwise_cons.1 h1).1 q (by simp)
  have hm : ∀ z ∈ m', Rel p z ∧ Rel z q := fun z hz =>
    ⟨(List.pairwise_cons.1 h1).1 z (by simp [hz]),
      (List.pairwise_append.1 (List.pairwise_cons.1 h1).2).2.2 z hz q (by simp)⟩
  have hmm : m'.Pairwise Rel := (List.pairwise_append.1 (List.pairwise_cons.1 h1).2).1
  have T {a b c : Knot} (x : Rel a b) (y : Rel b c) : Rel a c := ⟨x.1.trans y.1, x.2.trans y.2⟩
  refine core_iff.2 ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_append.1 g1).1, ?_, ?_⟩
    · rw [List.pairwise_cons, List.pairwise_append]
      refine ⟨fun z hz => ?_, hmm, List.pairwise_cons.2 ⟨hv, hvv⟩, fun z hz b hb => ?_⟩
      · rcases List.mem_append.1 hz with hz | hz
        · exact (hm z hz).1
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact hpq
          · exact T hpq (hv z hz)
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact (hm z hz).2
        · exact T (hm z hz).2 (hv b hb)
    · intro a ha z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hu a ha
      rcases List.mem_append.1 hz with hz | hz
      · exact T (hu a ha) (hm z hz).1
      rcases List.mem_cons.1 hz with rfl | hz
      · exact T (hu a ha) hpq
      · exact T (T (hu a ha) hpq) (hv z hz)
  · intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | hz | rfl | hz
    · exact g2 z (by simp [hz])
    · exact g2 z (by simp)
    · exact h2 z hz
    · exact g2 z (by simp)
    · exact g2 z (by simp [hz])
  · cases u with
    | nil => simpa using g3
    | cons a u => simpa using g3
  · have e1 : u ++ p :: (m' ++ q :: v) = (u ++ p :: m') ++ q :: v := by simp
    have e2 : u ++ p :: (m ++ q :: v) = (u ++ p :: m) ++ q :: v := by simp
    rw [e2, List.getLast?_append_of_ne_nil _ (by simp)] at g4
    rw [e1, List.getLast?_append_of_ne_nil _ (by simp)]
    exact g4

/-- **A best core against another chain** between two of its knots. -/
theorem best_tau (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X (u ++ p :: (m ++ q :: v)))
    (h1 : (p :: (m' ++ [q])).Pairwise Rel) (h2 : ∀ z ∈ m', z ∈ knots D X) :
    bins (tau f n c) (p :: (m ++ [q])) ≤ bins (tau f n c) (p :: (m' ++ [q])) := by
  have h3 := h.2 _ (core_swap h.1 h1 h2)
  rw [loss_split, loss_split] at h3
  have g1 := (core_iff.1 h.1).2.1
  have g0 : (p :: (m ++ [q])).Pairwise Rel := by
    have := (List.pairwise_append.1 g1).2.1
    rw [show p :: (m ++ q :: v) = (p :: (m ++ [q])) ++ v by simp] at this
    exact (List.pairwise_append.1 this).1
  have e1 := loss_tau (c := c) hf hn p m q g0
  have e2 := loss_tau (c := c) hf hn p m' q h1
  have n2 : (0 : ℝ) < n ^ 2 := by positivity
  nlinarith

/-! ## Cauchy-Schwarz along a chain -/

theorem cs_two {a b A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (a + b) ^ 2 / (A + B) ≤ a ^ 2 / A + b ^ 2 / B := by
  rw [div_add_div _ _ hA.ne' hB.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a * B - b * A), mul_pos hA hB]

theorem chain_sq (Y : Knot → ℝ) : ∀ (p : Knot) (m : List Knot) (q : Knot),
    (p :: (m ++ [q])).Pairwise Rel →
      (Y q - Y p) ^ 2 / (q.1 - p.1) ≤
        bins (fun a b => (Y b - Y a) ^ 2 / (b.1 - a.1)) (p :: (m ++ [q]))
  | p, [], q, _ => by simp
  | p, a :: m, q, h => by
    have h1 := ((List.pairwise_cons.1 h).1 a (by simp)).1
    have h2 := ((List.pairwise_cons.1 h).2)
    have h3 := ((List.pairwise_cons.1 h2).1 q (by simp)).1
    have ih := chain_sq Y a m q h2
    simp only [List.cons_append, bins_cons₂] at ih ⊢
    have := cs_two (a := Y a - Y p) (b := Y q - Y a) (sub_pos.2 h1) (sub_pos.2 h3)
    rw [show Y a - Y p + (Y q - Y a) = Y q - Y p by ring,
      show a.1 - p.1 + (q.1 - a.1) = q.1 - p.1 by ring] at this
    linarith

/-- **Cauchy-Schwarz along a chain**, where `flow` is the constant `F₀` at all knots up to errors
`φ z` at knots that are at least `d z` away from all others. -/
theorem tau_chain (hc : (p :: (m ++ [q])).Pairwise Rel) {F₀ W : ℝ} {φ d : Knot → ℝ}
    (hφ : ∀ z, 0 ≤ φ z) (hd : ∀ z, 0 < d z)
    (hF : ∀ z ∈ p :: (m ++ [q]), |flow f n c z.1 - F₀| ≤ φ z ∧
      (flow f n c z.1 ≠ F₀ → ∀ z' ∈ p :: (m ++ [q]), z'.1 ≠ z.1 → d z ≤ |z'.1 - z.1|))
    (hW : ∀ z ∈ p :: (m ++ [q]), ∀ z' ∈ p :: (m ++ [q]), z.1 < z'.1 →
      |lev n c z' - lev n c z| ≤ W) :
    (lev n c q - lev n c p) ^ 2 / (q.1 - p.1) -
        4 * W * ((p :: (m ++ [q])).map fun z => φ z / d z).sum ≤
      bins (tau f n c) (p :: (m ++ [q])) := by
  set l := p :: (m ++ [q])
  have hW0 : 0 ≤ W := by
    have := hW p (by simp [l]) q (by simp [l]) ((List.pairwise_cons.1 hc).1 q (by simp)).1
    exact (abs_nonneg _).trans this
  have ha z (hz : z ∈ l) (z' : Knot) (hz' : z' ∈ l) (h : z.1 ≠ z'.1) :
      |flow f n c z.1 - F₀| ≤ |z'.1 - z.1| * (φ z / d z) := by
    obtain ⟨h1, h2⟩ := hF z hz
    by_cases e : flow f n c z.1 = F₀
    · rw [e, sub_self, abs_zero]; have := hφ z; have := hd z; positivity
    · have h3 := h2 e z' hz' (Ne.symm h)
      rw [mul_div_assoc', le_div_iff₀ (hd z)]
      calc |flow f n c z.1 - F₀| * d z ≤ φ z * |z'.1 - z.1| :=
            mul_le_mul h1 h3 (hd z).le (hφ z)
        _ = _ := by ring
  have step := bins_le (g := fun a b => (lev n c b - lev n c a) ^ 2 / (b.1 - a.1) +
      (-1) * (2 * W * (φ a / d a + φ b / d b))) (g' := tau f n c) hc fun a ha' b hb hab => by
    have d0 := sub_pos.2 hab.1
    have k1 := ha a ha' b hb hab.1.ne
    have k2 := ha b hb a ha' hab.1.ne'
    rw [abs_sub_comm a.1] at k2
    rw [abs_of_pos d0] at k1 k2
    have k3 : |flow f n c b.1 - flow f n c a.1| ≤ (b.1 - a.1) * (φ a / d a + φ b / d b) := by
      have := abs_sub_le (flow f n c b.1) F₀ (flow f n c a.1)
      rw [abs_sub_comm F₀] at this
      linarith
    have k4 := hW a ha' b hb hab.1
    have k5 : |2 * (lev n c b - lev n c a) * (flow f n c b.1 - flow f n c a.1)| ≤
        2 * W * ((b.1 - a.1) * (φ a / d a + φ b / d b)) := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [mul_le_mul k4 k3 (abs_nonneg _) hW0]
    have k6 := neg_abs_le (2 * (lev n c b - lev n c a) * (flow f n c b.1 - flow f n c a.1))
    unfold tau
    rw [neg_one_mul, ← sub_eq_add_neg, sub_div, sub_le_sub_iff_left, div_le_iff₀ d0]
    nlinarith [le_abs_self (2 * (lev n c b - lev n c a) * (flow f n c b.1 - flow f n c a.1))]
  rw [bins_add, bins_mul, bins_mul, bins_add] at step
  have k1 := chain_sq (lev n c) p m q hc
  have k2 := bins_ends (fun z => φ z / d z) (fun z => div_nonneg (hφ z) (hd z).le) l
  have k4 : 2 * W * (bins (fun a b => φ a / d a) l + bins (fun a b => φ b / d b) l) ≤
      2 * W * (2 * (l.map fun z => φ z / d z).sum) := by
    rw [← bins_add]; gcongr
  linarith

end TwoNormal.Decide
