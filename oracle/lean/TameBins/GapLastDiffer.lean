module

public import TameBins.GapLastDifferLimit
import Mathlib.Tactic

/-!
# The limit of second order

Lemma 8 of `oracle/notes/gap-critical-lean.md`: `Prim.second`. The places are divided by the right end
`x`, so the bins are in `[l,1]`. `node i` are the places of the list with equal heights, and `dev i` is
the mean of `1/y` over its bin `i` minus the mean over `[l,1]`.
-/

open Set Filter Finset
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Chain
open Edge (Kind)
open FreeCuts (Knot loss)

variable {k : Kind} {f F : ℝ → ℝ} {R l x : ℝ} {n : ℕ} {c : List ℕ}

/-- The common height of the list with equal heights. -/
def lev (n : ℕ) (c : List ℕ) (l : ℝ) : ℝ := (c.sum : ℝ) / n / (1 - l)

def node (n : ℕ) (c : List ℕ) (l : ℝ) (i : ℕ) : ℝ := l + ∑ j ∈ range i, con n c j / lev n c l

def dev (n : ℕ) (c : List ℕ) (l : ℝ) (i : ℕ) : ℝ :=
  av Real.log (node n c l i) (node n c l (i + 1)) - av Real.log l 1

/-- The least loss without its terms of order 0 and 1, divided by `ψ(x)²`. -/
def rest (f F : ℝ → ℝ) (n : ℕ) (c : List ℕ) (l x : ℝ) : ℝ :=
  (x * least f n c (x * l) x - (((c.sum : ℝ) / n) ^ 2 / (1 - l) -
    2 * ((c.sum : ℝ) / n) * av (fun y => F (x * y)) l 1)) / psi f x ^ 2

theorem lev_pos (hn : 0 < n) (hc : Full c) (hl1 : l < 1) : 0 < lev n c l := by
  obtain ⟨j, c, rfl⟩ := List.exists_cons_of_ne_nil hc.1
  have h1 : 0 < (j :: c).sum := by
    have := hc.2 j (by simp)
    simp only [List.sum_cons]; omega
  have : (0 : ℝ) < (j :: c).sum := by exact_mod_cast h1
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := sub_pos.2 hl1
  unfold lev; positivity

theorem node_zero : node n c l 0 = l := by simp [node]

theorem node_succ (i : ℕ) : node n c l (i + 1) = node n c l i + con n c i / lev n c l := by
  simp only [node, sum_range_succ]; ring

theorem node_last (hn : 0 < n) (hc : Full c) (hl1 : l < 1) : node n c l c.length = 1 := by
  have h1 := lev_pos hn hc hl1
  have h2 := (sub_pos.2 hl1).ne'
  have h3 : (c.sum : ℝ) / n = lev n c l * (1 - l) := by unfold lev; field_simp
  rw [node, ← sum_div, sum_con, h3]
  field_simp
  ring

theorem le_of_steps {t : ℕ → ℝ} {N : ℕ} (ht : ∀ i < N, t i < t (i + 1)) :
    ∀ i ≤ N, t 0 ≤ t i ∧ t i ≤ t N := by
  have h1 : ∀ i ≤ N, t 0 ≤ t i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => exact fun hi => (ih (by omega)).trans (ht i hi).le
  refine fun i hi => ⟨h1 i hi, ?_⟩
  induction N, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih =>
    exact (ih (fun j hj => ht j (by omega)) fun j hj => h1 j (by omega)).trans (ht N (by omega)).le

namespace Prim
variable (h : Prim k f F R)
include h

omit h in
theorem cost_scale {κ u v : ℝ} (hx : 0 < x) (huv : u < v) :
    x * cost F κ (x * u) (x * v) = cost (fun y => F (x * y)) κ u v := by
  have := (sub_pos.2 huv).ne'
  have e : x * v - x * u = x * (v - u) := by ring
  simp only [cost, av, e]
  field_simp

omit h in
/-- The loss of a list with the places `x τ i`. -/
theorem excess (hn : 0 < n) (hc : Full c) (hl1 : l < 1) (hx : 0 < x) (hψ : 0 < psi f x)
    {τ : ℕ → ℝ} (hτ : ∀ i < c.length, τ i < τ (i + 1)) (h0 : τ 0 = l) (h1 : τ c.length = 1) :
    (x * ∑ i ∈ range c.length, cost F (con n c i) (x * τ i) (x * τ (i + 1)) -
      (((c.sum : ℝ) / n) ^ 2 / (1 - l) - 2 * ((c.sum : ℝ) / n) * av (fun y => F (x * y)) l 1)) /
        psi f x ^ 2 = ∑ i ∈ range c.length,
      (lev n c l ^ 2 * ((τ (i + 1) - τ i - con n c i / lev n c l) / psi f x) ^ 2 / (τ (i + 1) - τ i) +
        2 * lev n c l * ((τ (i + 1) - τ i - con n c i / lev n c l) / psi f x) *
          (av (fun y => F (x * y)) (τ i) (τ (i + 1)) / psi f x -
            av (fun y => F (x * y)) l 1 / psi f x)) := by
  have hl := (sub_pos.2 hl1).ne'
  rw [mul_sum, sum_congr rfl fun i hi => cost_scale hx (hτ i (Finset.mem_range.1 hi)),
    sum_cost hτ (lev_pos hn hc hl1).ne' (sum_con c) (L := 1 - l) (by rw [h0, h1]) hl
      (by unfold lev; field_simp) (fun i => rfl), h0, h1, add_sub_cancel_left, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have := (sub_pos.2 (hτ i (Finset.mem_range.1 hi))).ne'
  field_simp

/-- **Lemma 8.** -/
theorem second (hn : 0 < n) (hc : Full c) (hl : 0 < l) (hl1 : l < 1) :
    Tendsto (rest f F n c l) (tipFilter k)
      (𝓝 (-∑ i ∈ range c.length, con n c i / lev n c l * dev n c l i ^ 2)) := by
  have hH := lev_pos hn hc hl1
  set H := lev n c l
  set N := c.length
  have hκ (i) (hi : i < N) : 0 < con n c i := con_pos hn hc.2 hi
  have hstep (i) (hi : i < N) : node n c l i < node n c l (i + 1) := by
    rw [node_succ]; exact lt_add_of_pos_right _ (div_pos (hκ i hi) hH)
  have hN := node_last hn hc hl1
  have hnode (i) (hi : i ≤ N) : l ≤ node n c l i ∧ node n c l i ≤ 1 := by
    have := le_of_steps hstep i hi
    rwa [node_zero, hN] at this
  have hcl := h.close hl hl1 one_pos
  have hbar : Tendsto (fun x => av (fun y => F (x * y)) l 1 / psi f x) (tipFilter k)
      (𝓝 (av Real.log l 1)) :=
    h.means hl hl1 tendsto_const_nhds tendsto_const_nhds hl hl1 (.of_forall fun _ => ⟨le_rfl, hl1, le_rfl⟩)
  -- the means for places that converge to the nodes
  have hmean {τ : ℝ → ℕ → ℝ} (h1 : ∀ i ≤ N, Tendsto (fun x => τ x i) (tipFilter k) (𝓝 (node n c l i)))
      (h2 : ∀ᶠ x in tipFilter k, (∀ i < N, τ x i < τ x (i + 1)) ∧ τ x 0 = l ∧ τ x N = 1) (i)
      (hi : i < N) : Tendsto (fun x => av (fun y => F (x * y)) (τ x i) (τ x (i + 1)) / psi f x -
        av (fun y => F (x * y)) l 1 / psi f x) (tipFilter k) (𝓝 (dev n c l i)) := by
    refine (h.means hl hl1 (h1 i hi.le) (h1 (i + 1) hi) (hl.trans_le (hnode i hi.le).1) (hstep i hi)
      ?_).sub hbar
    filter_upwards [h2] with x ⟨g1, g2, g3⟩
    refine ⟨?_, g1 i hi, ?_⟩
    · rw [← g2]; exact (le_of_steps g1 i hi.le).1
    · rw [← g3]; exact (le_of_steps g1 (i + 1) hi).2
  have hlen {τ : ℝ → ℕ → ℝ}
      (h1 : ∀ i ≤ N, Tendsto (fun x => τ x i) (tipFilter k) (𝓝 (node n c l i))) (i) (hi : i < N) :
      Tendsto (fun x => τ x (i + 1) - τ x i) (tipFilter k) (𝓝 (con n c i / H)) := by
    have := (h1 (i + 1) hi).sub (h1 i hi.le)
    rwa [node_succ, add_sub_cancel_left] at this
  -- any list gives an upper bound
  have hle (x : ℝ) (hx : 0 < x) (hz : ∀ y ∈ Icc l 1, x * y ∈ zone R k) {τ : ℕ → ℝ}
      (h1 : ∀ i < N, τ i < τ (i + 1)) (h2 : τ 0 = l) (h3 : τ N = 1) :
      least f n c (x * l) x ≤ ∑ i ∈ range N, cost F (con n c i) (x * τ i) (x * τ (i + 1)) := by
    obtain ⟨s, s1, s2⟩ := h.exists_list hn (c := c) (m := 0) (t := fun i => x * τ i)
      (fun i hi => hz _ (by have := le_of_steps h1 i hi; rwa [h2, h3] at this))
      fun i hi => mul_lt_mul_of_pos_left (h1 i hi) hx
    rw [h2, show τ c.length = 1 from h3, mul_one] at s1
    have hx1 : x ∈ zone R k := by simpa using hz 1 ⟨hl1.le, le_rfl⟩
    rw [← s2]
    exact ((chainLeast k f R n c h.near hn hc).2 _ (hz l ⟨le_rfl, hl1.le⟩) x hx1
      (by nlinarith)).1 0 s s1
  -- the best lists
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℕ → ℝ, ∀ᶠ x in tipFilter k, (∀ i < N, T x i < T x (i + 1)) ∧
      T x 0 = l ∧ T x N = 1 ∧
      least f n c (x * l) x = ∑ i ∈ range N, cost F (con n c i) (x * T x i) (x * T x (i + 1)) := by
    have : ∀ x, ∃ t : ℕ → ℝ, (0 < x ∧ ∀ y ∈ Icc l 1, x * y ∈ zone R k) → (∀ i < N, t i < t (i + 1)) ∧
        t 0 = l ∧ t N = 1 ∧
        least f n c (x * l) x = ∑ i ∈ range N, cost F (con n c i) (x * t i) (x * t (i + 1)) := by
      intro x
      by_cases hx : 0 < x ∧ ∀ y ∈ Icc l 1, x * y ∈ zone R k
      · have hx1 : x ∈ zone R k := by simpa using hx.2 1 ⟨hl1.le, le_rfl⟩
        have hxl := hx.2 l ⟨le_rfl, hl1.le⟩
        obtain ⟨s, ⟨s1, s2⟩, -⟩ := ((chainLeast k f R n c h.near hn hc).2 _ hxl x hx1
          (by nlinarith [hx.1])).2.1 0
        obtain ⟨t, t1, t2, t3, t4⟩ := h.exists_places hn hx1 hxl s1
        have hx0 := hx.1.ne'
        have e (y : ℝ) : x * (y / x) = y := by field_simp
        refine ⟨fun i => t i / x, fun _ => ⟨fun i hi => div_lt_div_of_pos_right (t3 i hi) hx.1, ?_,
          ?_, ?_⟩⟩
        · simp only [t1]; field_simp
        · simp only [N, t2]; field_simp
        · simp only [e]; rw [← s2, t4]
      · exact ⟨fun _ => 0, fun h => (hx h).elim⟩
    choose T hT using this
    exact ⟨T, hcl.mono fun x hx => hT x ⟨hx.1, hx.2.1⟩⟩
  have hT' : ∀ᶠ x in tipFilter k, (∀ i < N, T x i < T x (i + 1)) ∧ T x 0 = l ∧ T x N = 1 :=
    hT.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩
  let v : ℝ → ℕ → ℝ := fun x i => T x (i + 1) - T x i - con n c i / H
  let μ : ℝ → ℕ → ℝ := fun x i => av (fun y => F (x * y)) (T x i) (T x (i + 1)) / psi f x -
    av (fun y => F (x * y)) l 1 / psi f x
  have hrest : ∀ᶠ x in tipFilter k, rest f F n c l x = ∑ i ∈ range N,
      (H ^ 2 * (v x i / psi f x) ^ 2 / (T x (i + 1) - T x i) + 2 * H * (v x i / psi f x) * μ x i) := by
    filter_upwards [hT, hcl] with x ⟨g1, g2, g3, g4⟩ ⟨g5, _, g6, _⟩
    rw [rest, g4]
    exact excess hn hc hl1 g5 g6 g1 g2 g3
  have hneg : ∀ᶠ x in tipFilter k, rest f F n c l x ≤ 0 := by
    filter_upwards [hcl] with x ⟨g5, g7, g6, _⟩
    have e := excess (F := F) hn hc hl1 g5 g6 hstep node_zero hN
    have e0 : ∑ i ∈ range c.length, (lev n c l ^ 2 * ((node n c l (i + 1) - node n c l i -
        con n c i / lev n c l) / psi f x) ^ 2 / (node n c l (i + 1) - node n c l i) +
        2 * lev n c l * ((node n c l (i + 1) - node n c l i - con n c i / lev n c l) / psi f x) *
          (av (fun y => F (x * y)) (node n c l i) (node n c l (i + 1)) / psi f x -
            av (fun y => F (x * y)) l 1 / psi f x)) = 0 :=
      sum_eq_zero fun i _ => by
        have : node n c l (i + 1) - node n c l i - con n c i / lev n c l = 0 := by
          rw [node_succ]; ring
        rw [this]; simp
    rw [e0] at e
    rw [← e, rest]
    have := hle x g5 g7 hstep node_zero hN
    gcongr
  -- the best places converge to the nodes
  set K : ℝ := 1 / l + 2
  have hK : 0 < K := by positivity
  have hμ : ∀ᶠ x in tipFilter k, ∀ i < N, |μ x i| ≤ 2 * K := by
    filter_upwards [hT, hcl] with x ⟨g1, g2, g3, _⟩ ⟨_, _, _, g4⟩ i hi
    have i1 : l ≤ T x i := by rw [← g2]; exact (le_of_steps g1 i hi.le).1
    have i2 : T x (i + 1) ≤ 1 := by rw [← g3]; exact (le_of_steps g1 (i + 1) hi).2
    have q1 := abs_le.1 (g4 _ _ i1 (g1 i hi) i2)
    have q2 := abs_le.1 (g4 _ _ le_rfl hl1 le_rfl)
    have q3 := av_log hl i1 (g1 i hi)
    have q4 := av_log hl le_rfl hl1
    simp only [μ, K]
    rw [abs_le]
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
  have hvb : ∀ᶠ x in tipFilter k, ∀ i < N, v x i ^ 2 ≤ 16 * N * K ^ 2 / H ^ 2 * psi f x ^ 2 := by
    filter_upwards [hT, hcl, hrest, hneg, hμ] with x ⟨g1, g2, g3, _⟩ ⟨_, _, g4, _⟩ e1 e2 e3 i hi
    rw [e1] at e2
    have hlen' (i) (hi : i < N) : 0 < T x (i + 1) - T x i ∧ T x (i + 1) - T x i ≤ 1 := by
      refine ⟨sub_pos.2 (g1 i hi), ?_⟩
      have i1 : l ≤ T x i := by rw [← g2]; exact (le_of_steps g1 i hi.le).1
      have i2 : T x (i + 1) ≤ 1 := by rw [← g3]; exact (le_of_steps g1 (i + 1) hi).2
      linarith
    have q1 : ∑ i ∈ range N, (H ^ 2 * (v x i / psi f x) ^ 2 / 2 - 8 * K ^ 2) ≤ 0 := by
      refine le_trans (sum_le_sum fun i hi => ?_) e2
      have hi := Finset.mem_range.1 hi
      obtain ⟨p1, p2⟩ := hlen' i hi
      set p := T x (i + 1) - T x i
      set w := v x i / psi f x
      have p3 : H ^ 2 * w ^ 2 ≤ H ^ 2 * w ^ 2 / p := by
        rw [le_div_iff₀ p1]
        exact mul_le_of_le_one_right (by positivity) p2
      have p4 : μ x i ^ 2 ≤ (2 * K) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (e3 i hi) 2
      nlinarith [sq_nonneg (H * w + 2 * μ x i)]
    have q2 : H ^ 2 * (v x i / psi f x) ^ 2 / 2 ≤
        ∑ i ∈ range N, H ^ 2 * (v x i / psi f x) ^ 2 / 2 :=
      single_le_sum (f := fun i => H ^ 2 * (v x i / psi f x) ^ 2 / 2) (fun i _ => by positivity)
        (Finset.mem_range.2 hi)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at q1
    have q3 : H ^ 2 * (v x i / psi f x) ^ 2 ≤ 16 * N * K ^ 2 := by linarith
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at q3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hv (i) (hi : i < N) : Tendsto (fun x => v x i) (tipFilter k) (𝓝 0) := by
    have h1 : Tendsto (fun x => 16 * N * K ^ 2 / H ^ 2 * psi f x ^ 2) (tipFilter k) (𝓝 0) := by
      simpa using (h.near.small.pow 2).const_mul (16 * N * K ^ 2 / H ^ 2)
    have h2 : Tendsto (fun x => v x i ^ 2) (tipFilter k) (𝓝 0) :=
      squeeze_zero' (.of_forall fun x => sq_nonneg _) (hvb.mono fun x hx => hx i hi) h1
    have h3 := h2.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h3
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h3
  have hTn : ∀ i ≤ N, Tendsto (fun x => T x i) (tipFilter k) (𝓝 (node n c l i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [node_zero]
      exact tendsto_const_nhds.congr' (hT'.mono fun x hx => hx.2.1.symm)
    | succ i ih =>
      intro hi
      have := ((ih (by omega)).add_const (con n c i / H)).add (hv i hi)
      rw [add_zero, ← node_succ] at this
      exact this.congr fun x => by simp only [v]; ring
  -- the lower bound
  have hlow : Tendsto (fun x => -∑ i ∈ range N, (T x (i + 1) - T x i) * μ x i ^ 2) (tipFilter k)
      (𝓝 (-∑ i ∈ range N, con n c i / H * dev n c l i ^ 2)) :=
    (tendsto_finsetSum _ fun i hi => (hlen hTn i (Finset.mem_range.1 hi)).mul
      ((hmean hTn hT' i (Finset.mem_range.1 hi)).pow 2)).neg
  have hlow' : ∀ᶠ x in tipFilter k,
      -∑ i ∈ range N, (T x (i + 1) - T x i) * μ x i ^ 2 ≤ rest f F n c l x := by
    filter_upwards [hrest, hT] with x e ⟨g1, _⟩
    rw [e, ← sum_neg_distrib]
    refine sum_le_sum fun i hi => ?_
    have p1 := sub_pos.2 (g1 i (Finset.mem_range.1 hi))
    set p := T x (i + 1) - T x i
    set w := v x i / psi f x
    have : 0 ≤ (H * w + p * μ x i) ^ 2 / p := by positivity
    have e : (H * w + p * μ x i) ^ 2 / p = H ^ 2 * w ^ 2 / p + 2 * H * w * μ x i + p * μ x i ^ 2 := by
      field_simp; ring
    linarith
  -- the upper bound
  let w : ℕ → ℝ := fun i => -(con n c i / H * dev n c l i) / H
  have hw : ∑ i ∈ range N, w i = 0 := by
    have e (i) (hi : i ∈ range N) : w i = -(Real.log (node n c l (i + 1)) -
        Real.log (node n c l i) - av Real.log l 1 * (node n c l (i + 1) - node n c l i)) / H := by
      have h1 := (sub_pos.2 (hstep i (Finset.mem_range.1 hi))).ne'
      have h2 : con n c i / H = node n c l (i + 1) - node n c l i := by rw [node_succ]; ring
      simp only [w, dev, h2]
      rw [av]
      field_simp
    have hl2 := (sub_pos.2 hl1).ne'
    rw [sum_congr rfl e, ← sum_div, sum_neg_distrib, sum_sub_distrib,
      sum_range_sub (fun i => Real.log (node n c l i)), ← mul_sum, sum_range_sub, hN, node_zero, av]
    field_simp
    simp
  let U : ℝ → ℕ → ℝ := fun x i => node n c l i + psi f x * ∑ j ∈ range i, w j
  have hUs (x i) : U x (i + 1) - U x i = con n c i / H + psi f x * w i := by
    simp only [U, node_succ, sum_range_succ]; ring
  have hUn : ∀ i ≤ N, Tendsto (fun x => U x i) (tipFilter k) (𝓝 (node n c l i)) := fun i _ => by
    simpa using (h.near.small.mul_const (∑ j ∈ range i, w j)).const_add (node n c l i)
  have hU' : ∀ᶠ x in tipFilter k, (∀ i < N, U x i < U x (i + 1)) ∧ U x 0 = l ∧ U x N = 1 := by
    have : ∀ᶠ x in tipFilter k, ∀ i ∈ range N, U x i < U x (i + 1) :=
      (eventually_all_finset _).2 fun i hi => by
        have hi := Finset.mem_range.1 hi
        exact (hUn i hi.le).eventually_lt (hUn (i + 1) hi) (hstep i hi)
    filter_upwards [this] with x hx
    exact ⟨fun i hi => hx i (Finset.mem_range.2 hi), by simp [U, node_zero],
      by simp only [U, hw, mul_zero, add_zero]; exact hN⟩
  have hup : Tendsto (fun x => ∑ i ∈ range N, (H ^ 2 * w i ^ 2 / (U x (i + 1) - U x i) +
      2 * H * w i * (av (fun y => F (x * y)) (U x i) (U x (i + 1)) / psi f x -
        av (fun y => F (x * y)) l 1 / psi f x))) (tipFilter k)
      (𝓝 (-∑ i ∈ range N, con n c i / H * dev n c l i ^ 2)) := by
    rw [← sum_neg_distrib]
    refine tendsto_finsetSum _ fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have h0 := div_pos (hκ i hi) hH
    have := ((tendsto_const_nhds (x := H ^ 2 * w i ^ 2)).div (hlen hUn i hi) h0.ne').add
      ((hmean hUn hU' i hi).const_mul (2 * H * w i))
    convert this using 2
    have := (hκ i hi).ne'
    simp only [w]
    field_simp
    ring
  have hup' : ∀ᶠ x in tipFilter k, rest f F n c l x ≤
      ∑ i ∈ range N, (H ^ 2 * w i ^ 2 / (U x (i + 1) - U x i) +
        2 * H * w i * (av (fun y => F (x * y)) (U x i) (U x (i + 1)) / psi f x -
          av (fun y => F (x * y)) l 1 / psi f x)) := by
    filter_upwards [hcl, hU'] with x ⟨g5, g7, g6, _⟩ ⟨g1, g2, g3⟩
    have e := excess (F := F) hn hc hl1 g5 g6 g1 g2 g3
    have e2 (i) : (U x (i + 1) - U x i - con n c i / lev n c l) / psi f x = w i := by
      change (U x (i + 1) - U x i - con n c i / H) / psi f x = w i
      rw [hUs, add_sub_cancel_left, mul_div_cancel_left₀ _ g6.ne']
    simp only [e2] at e
    refine le_trans ?_ e.le
    rw [rest]
    have := hle x g5 g7 g1 g2 g3
    gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup hlow' hup'

end Prim
end TameBins.Last.Chain
