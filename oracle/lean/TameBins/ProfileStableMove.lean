module

public import TameBins.ProfileInterface
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# The finite problem: packings move with the points

If the points move a little, a map `φ` that is close to the identity in the Lipschitz sense carries
the points to the new points, and so each packing to a packing with the same counts. The cost of a
bin is `p - m` with `p, m ≥ 0`. Lengths and increments of `S` change by factors near 1, so `p` and
`m` do, and the sum of all `m` is bounded. No lower bound on the length of a bin is needed.
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Move

variable {x y : ℕ → ℝ} {N K c : ℕ} {s t : ℝ} {P : List (ℕ × ℝ × ℝ)} {φ S S' : ℝ → ℝ}

/-- Move the ends of the bins. -/
def move (φ : ℝ → ℝ) (P : List (ℕ × ℝ × ℝ)) : List (ℕ × ℝ × ℝ) :=
  P.map fun e => (e.1, φ e.2.1, φ e.2.2)

theorem counts_move (φ : ℝ → ℝ) (P : List (ℕ × ℝ × ℝ)) : counts (move φ P) = counts P := by
  simp [counts, move]

/-- A strictly increasing map that carries the points to the new points carries packings to
packings. -/
theorem pack_move (hφ : StrictMono φ) (h : ∀ k ≤ N, φ (x k) = y k) :
    ∀ {P : List (ℕ × ℝ × ℝ)} {K t}, Pack x N s K t P → Pack y N (φ s) K (φ t) (move φ P)
  | [], _, _, hP => ⟨hP.1, hφ.monotone hP.2⟩
  | (c, l, r) :: P, K, t, hP => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
    refine ⟨h1, h2, hφ.monotone h3, hφ h4, ?_, ?_, fun hK => ?_, pack_move hφ h h8⟩
    · rw [← h _ (by omega)]; exact hφ.monotone h5
    · rw [← h _ h2]; exact hφ.monotone h6
    · rw [← h _ (by omega)]; exact hφ.monotone (h7 hK)

/-- All bins lie between the two ends. -/
theorem pack_mem : ∀ {P : List (ℕ × ℝ × ℝ)} {K t}, Pack x N s K t P →
    t ≤ s ∧ ∀ e ∈ P, t ≤ e.2.1 ∧ e.2.1 < e.2.2 ∧ e.2.2 ≤ s
  | [], _, _, hP => ⟨hP.2, by simp⟩
  | (c, l, r) :: P, K, t, hP => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
    obtain ⟨h9, h10⟩ := pack_mem h8
    refine ⟨by linarith, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h3, h4, h9⟩
    · obtain ⟨g1, g2, g3⟩ := h10 e he
      exact ⟨by linarith, g2, g3⟩

theorem pack_sum : ∀ {P : List (ℕ × ℝ × ℝ)} {K t}, Pack x N s K t P →
    K + (P.map Prod.fst).sum = N
  | [], _, _, hP => by simpa using hP.1
  | (c, l, r) :: P, K, t, hP => by
    have := pack_sum hP.2.2.2.2.2.2.2
    simp only [List.map_cons, List.sum_cons]; omega

/-- The points in the new places, by a map that changes lengths by factors `1 ± k` only. -/
theorem exists_map (x x' : Fin (N + 1) → ℝ) (hx : Function.Injective x) {k g : ℝ} (hk : 0 ≤ k)
    (hs : ∀ i j, i ≠ j → g ≤ |x i - x j|) (hn : ∀ i, |x' i - x i| ≤ k * g / 2) :
    ∃ φ : ℝ → ℝ, (∀ i, φ (x i) = x' i) ∧ ∀ a b, |(φ b - φ a) - (b - a)| ≤ k * |b - a| := by
  let f : ℝ → ℝ := Function.extend x (fun i => x' i - x i) 0
  have hf : ∀ i, f (x i) = x' i - x i := fun i => hx.extend_apply _ _ i
  have hL : LipschitzOnWith ⟨k, hk⟩ f (range x) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hf, hf, Real.dist_eq, Real.dist_eq]
    change _ ≤ k * _
    by_cases hij : i = j
    · subst hij; simp
    · have h1 := abs_sub (x' i - x i) (x' j - x j)
      have h2 := mul_le_mul_of_nonneg_left (hs i j hij) hk
      linarith [hn i, hn j]
  obtain ⟨u, hu, he⟩ := hL.extend_real
  refine ⟨fun a => a + u a, fun i => ?_, fun a b => ?_⟩
  · change x i + u (x i) = x' i
    rw [← he ⟨i, rfl⟩, hf]; ring
  · have := hu.dist_le_mul b a
    rw [Real.dist_eq, Real.dist_eq] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring

/-! ### The cost of one bin -/

section bin
variable {n D D' e e' A q b : ℝ}

/-- `e`, `e'` are the lengths and `D`, `D'` the increments of `S`. -/
structure Alike (A q e D e' D' : ℝ) : Prop where
  pos : 0 < e ∧ 0 < D ∧ 0 < e' ∧ 0 < D'
  up : D' ≤ q * (A * D)
  down : A * D ≤ q * D'
  len : e ≤ q * e'
  len' : e' ≤ q * e

theorem bin_le (hn : 0 ≤ n) (hA : 0 < A) (hq : 1 ≤ q) (h : Alike A q e D e' D')
    (hb : 2 * e ≤ b * D) :
    A * (n * (n - 2 * e') / D') ≤ q * (n * (n - 2 * e) / D) + (q ^ 3 - 1) * (n * b) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  have hq0 : 0 < q := by linarith
  have h9 : A / D' ≤ q / D := by
    rw [div_le_div_iff₀ h4 h2]; exact h6
  have h10 : 1 / D ≤ q * (A / D') := by
    rw [← mul_div_assoc, div_le_div_iff₀ h2 h4, one_mul, mul_assoc]; exact h5
  have hm : 2 * e / D ≤ b := by rw [div_le_iff₀ h2]; exact hb
  have hm0 : 0 ≤ 2 * e / D := by positivity
  -- the negative part falls by the factor `q ^ 2` at most
  have g1 : 2 * e / D ≤ q ^ 2 * (2 * e' * (A / D')) := by
    calc 2 * e / D = 2 * e * (1 / D) := by ring
      _ ≤ 2 * (q * e') * (q * (A / D')) :=
        mul_le_mul (by linarith) h10 (by positivity) (by positivity)
      _ = _ := by ring
  have g2 : q * (2 * e / D) - (q ^ 3 - 1) * b ≤ 2 * e' * (A / D') := by
    have h0 : 0 ≤ 2 * e' * (A / D') := by positivity
    have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
    have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq
    rcases le_total (q ^ 3 * (2 * e / D)) ((q ^ 3 - 1) * b * q ^ 2) with hc | hc
    · have : q * (2 * e / D) ≤ (q ^ 3 - 1) * b := by
        have : q ^ 2 * (q * (2 * e / D)) ≤ q ^ 2 * ((q ^ 3 - 1) * b) := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      linarith
    · have h11 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ q ^ 3 - 1)
      have h12 : 0 ≤ (q ^ 3 - 1) * b := mul_nonneg (by linarith) (hm0.trans hm)
      have h13 := mul_le_mul_of_nonneg_right hq2 h12
      have : q ^ 2 * (q * (2 * e / D) - (q ^ 3 - 1) * b) ≤ q ^ 2 * (2 * e' * (A / D')) := by
        linarith
      exact le_of_mul_le_mul_left this (by positivity)
  have k1 := mul_le_mul_of_nonneg_left h9 (sq_nonneg n)
  have k3 := mul_le_mul_of_nonneg_left g2 hn
  calc A * (n * (n - 2 * e') / D') = n ^ 2 * (A / D') - n * (2 * e' * (A / D')) := by ring
    _ ≤ n ^ 2 * (q / D) - n * (q * (2 * e / D) - (q ^ 3 - 1) * b) := by linarith
    _ = _ := by ring
end bin

/-- The cost of the moved packing. `b` bounds twice the ratio of the length to the increment. -/
theorem cost_le {A q b : ℝ} (hA : 0 < A) (hq : 1 ≤ q) :
    ∀ (P : List (ℕ × ℝ × ℝ)), (∀ e ∈ P, Alike A q (e.2.2 - e.2.1) (S e.2.2 - S e.2.1)
      (φ e.2.2 - φ e.2.1) (S' (φ e.2.2) - S' (φ e.2.1)) ∧
      2 * (e.2.2 - e.2.1) ≤ b * (S e.2.2 - S e.2.1)) →
    A * packCost S' (move φ P) ≤
        q * packCost S P + (q ^ 3 - 1) * ((P.map Prod.fst).sum * b)
  | [], _ => by simp [packCost, move]
  | (c, l, r) :: P, h => by
    have h1 := cost_le hA hq P fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨g, g'⟩ := h (c, l, r) List.mem_cons_self
    have h3 := bin_le (n := c) (Nat.cast_nonneg c) hA hq g g'
    simp only [packCost, move, List.map_cons, List.sum_cons, Nat.cast_add] at h1 h3 ⊢
    linarith

/-! ### The model -/

/-- Convexity of `exp`: if `u' ≤ θ u`, then `e^u' - 1 ≤ θ e^((θ - 1) u) (e^u - 1)`. -/
theorem exp_sub_one_le {θ u u' : ℝ} (hθ : 1 ≤ θ) (h : u' ≤ θ * u) :
    Real.exp u' - 1 ≤ θ * Real.exp ((θ - 1) * u) * (Real.exp u - 1) := by
  have h0 : 0 < θ := by linarith
  have h1 := convexOn_exp.right (mem_univ (-(θ * u))) (mem_univ 0)
    (by positivity : 0 ≤ 1 / θ) (by rw [sub_nonneg, div_le_one h0]; exact hθ : 0 ≤ 1 - 1 / θ)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h1
  have e1 : 1 / θ * -(θ * u) = -u := by field_simp
  rw [e1] at h1
  have h2 : θ * Real.exp (-u) ≤ Real.exp (-(θ * u)) + (θ - 1) := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    have e2 : θ * (1 / θ * Real.exp (-(θ * u)) + (1 - 1 / θ)) =
      Real.exp (-(θ * u)) + (θ - 1) := by field_simp
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (θ * u)).le
  have e3 : Real.exp (θ * u) * Real.exp (-(θ * u)) = 1 := by rw [← Real.exp_add]; simp
  have e4 : Real.exp (θ * u) * Real.exp (-u) = Real.exp ((θ - 1) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have e5 : Real.exp ((θ - 1) * u) * Real.exp u = Real.exp (θ * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 := Real.exp_le_exp.2 h
  nlinarith

/-- The increments of the model on two intervals with nearly the same ends and lengths. -/
theorem model_le {lam θ d U l r l' r' : ℝ} (hl : 0 < lam) (hθ : 1 ≤ θ) (h1 : l ≤ r)
    (h2 : r' - l' ≤ θ * (r - l)) (h3 : l' - l ≤ d) (h4 : r - l ≤ U) :
    model lam r' - model lam l' ≤
      θ * Real.exp ((d + (θ - 1) * U) / lam) * (model lam r - model lam l) := by
  have e : ∀ a b, model lam b - model lam a =
      Real.exp (a / lam) * (Real.exp ((b - a) / lam) - 1) := fun a b => by
    rw [model, model, mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
  rw [e, e]
  have h5 := exp_sub_one_le (u := (r - l) / lam) (u' := (r' - l') / lam) hθ
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hl.le)
  have h6 : 0 ≤ Real.exp ((r - l) / lam) - 1 := by
    rw [sub_nonneg]; exact Real.one_le_exp (div_nonneg (sub_nonneg.2 h1) hl.le)
  refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans ?_
  have h7 : Real.exp (l' / lam) * Real.exp ((θ - 1) * ((r - l) / lam)) ≤
      Real.exp ((d + (θ - 1) * U) / lam) * Real.exp (l / lam) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← mul_div_assoc, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hl.le
    have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hθ)
    linarith
  have h8 := mul_le_mul_of_nonneg_right h7
    (mul_nonneg (by linarith : 0 ≤ θ) h6)
  linarith

/-- The lengths are bounded by the increments of the model. -/
theorem model_len {lam a l r : ℝ} (hl : 0 < lam) (h1 : a ≤ l) (h2 : l ≤ r) :
    r - l ≤ lam * Real.exp (-(a / lam)) * (model lam r - model lam l) := by
  have e : model lam r - model lam l = Real.exp (l / lam) * (Real.exp ((r - l) / lam) - 1) := by
    rw [model, model, mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
  have h3 := Real.add_one_le_exp ((r - l) / lam)
  have h4 : 1 ≤ Real.exp (-(a / lam)) * Real.exp (l / lam) := by
    rw [← Real.exp_add]; refine Real.one_le_exp ?_
    have := div_le_div_of_nonneg_right h1 hl.le
    linarith
  have h5 : 0 ≤ (r - l) / lam := div_nonneg (sub_nonneg.2 h2) hl.le
  rw [e]
  calc r - l = lam * ((r - l) / lam) := by field_simp
    _ ≤ lam * (1 * (Real.exp ((r - l) / lam) - 1)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) hl.le
    _ ≤ lam * (Real.exp (-(a / lam)) * Real.exp (l / lam) * (Real.exp ((r - l) / lam) - 1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by linarith)) hl.le
    _ = _ := by ring

theorem model_lt {lam l r : ℝ} (hl : 0 < lam) (h : l < r) : model lam l < model lam r :=
  Real.exp_lt_exp.2 (div_lt_div_of_pos_right h hl)

end TameBins.Profile.Move
