module

public import Count.Energy
import Mathlib.Tactic

/-! # Descriptions of curves by dyadic trees

A description of depth d is a tree. A leaf carries one bit. An inner node carries an integer, the
jump from the value at the left end to the value at the middle. The weights of all descriptions
have the sum at most one (`Desc.sum_wt`). A union bound over descriptions with these weights costs
the logarithm of the inverse weight, and this is small if the tree has few nodes. -/

open Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

/-- The weight of a jump. -/
def jumpWt (k : ℤ) : ℝ := 1/(2*((|k|:ℝ)+1)*((|k|:ℝ)+2))

theorem jumpWt_pos (k : ℤ) : 0 < jumpWt k := by unfold jumpWt; positivity

theorem jump_partial (N : ℕ) : ∑ i ∈ Finset.range N, 1/(2*((i:ℝ)+1)*((i:ℝ)+2)) =
    1/2 - 1/(2*((N:ℝ)+1)) := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring

theorem jumpWt_sum : ∑' k : ℤ, ENNReal.ofReal (jumpWt k) ≤ 1 := by
  let F (z : Bool × ℕ) : ℝ≥0∞ := ENNReal.ofReal (1/(2*((z.2:ℝ)+1)*((z.2:ℝ)+2)))
  let e (k : ℤ) : Bool × ℕ := (decide (k < 0), k.natAbs)
  have he : Function.Injective e := by
    intro a b h
    simp only [e, Prod.mk.injEq, decide_eq_decide] at h
    omega
  have h1 (k : ℤ) : ENNReal.ofReal (jumpWt k) = F (e k) := by
    simp only [F, e, jumpWt, Nat.cast_natAbs, Int.cast_abs]
  simp only [h1]
  refine (tsum_comp_le_tsum_of_injective he F).trans ?_
  have h2 : ∑' i : ℕ, ENNReal.ofReal (1/(2*((i:ℝ)+1)*((i:ℝ)+2))) ≤ ENNReal.ofReal (1/2) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, jump_partial]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 1/(2*((N:ℝ)+1)) := by positivity
    linarith
  have h3 := tsum_prod (f := fun (_ : Bool) (i : ℕ) =>
    ENNReal.ofReal (1/(2*((i:ℝ)+1)*((i:ℝ)+2))))
  change ∑' z : Bool × ℕ, ENNReal.ofReal (1/(2*((z.2:ℝ)+1)*((z.2:ℝ)+2))) ≤ 1
  rw [h3, tsum_bool]
  refine (add_le_add h2 h2).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The cost of a jump of size at most 1 + Δ. -/
theorem jump_cost {k : ℤ} {Δ : ℝ} (h0 : 0 ≤ Δ) (hk : |(k:ℝ)| ≤ 1 + Δ) :
    1/(36+4*Δ^2) ≤ jumpWt k := by
  unfold jumpWt
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 : 0 ≤ |(k:ℝ)| := abs_nonneg _
  nlinarith [mul_nonneg h1 h1, sq_nonneg (Δ-3), mul_le_mul hk hk h1 (by linarith)]

/-- The logarithm of the cost, with a free parameter R. -/
theorem log_cost {R Δ : ℝ} (hR : 1 ≤ R) : log (36+4*Δ^2) ≤ log R + 36 + 4*Δ^2/R := by
  have h0 : 0 < R := by linarith
  have h1 : 0 < 36+4*Δ^2 := by positivity
  have h2 := log_le_sub_one_of_pos (div_pos h1 h0)
  rw [log_div h1.ne' h0.ne'] at h2
  have h3 : (36+4*Δ^2)/R = 36/R + 4*Δ^2/R := by ring
  have h4 : 36/R ≤ 36 := div_le_self (by norm_num) hR
  linarith

/-- Trees of depth at most d. -/
def Desc : ℕ → Type
  | 0 => Bool
  | d+1 => Bool ⊕ (ℤ × Desc d × Desc d)

instance Desc.countable : ∀ d, Countable (Desc d)
  | 0 => inferInstanceAs (Countable Bool)
  | d+1 => by
    have := Desc.countable d
    exact inferInstanceAs (Countable (Bool ⊕ (ℤ × Desc d × Desc d)))

/-- The weight of a tree. -/
def Desc.wt : (d : ℕ) → Desc d → ℝ≥0∞
  | 0, _ => ENNReal.ofReal (1/4)
  | _+1, .inl _ => ENNReal.ofReal (1/4)
  | d+1, .inr z => ENNReal.ofReal (1/2) * (ENNReal.ofReal (jumpWt z.1) *
      (Desc.wt d z.2.1 * Desc.wt d z.2.2))

theorem two_quarters : ENNReal.ofReal (1/4) + ENNReal.ofReal (1/4) = ENNReal.ofReal (1/2) := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

theorem Desc.sum_wt : ∀ d, ∑' x : Desc d, Desc.wt d x ≤ 1
  | 0 => by
    change ∑' _ : Bool, ENNReal.ofReal (1/4) ≤ 1
    rw [tsum_bool, two_quarters]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  | d+1 => by
    have ih := Desc.sum_wt d
    let G (z : ℤ × Desc d × Desc d) : ℝ≥0∞ := ENNReal.ofReal (1/2) *
      (ENNReal.ofReal (jumpWt z.1) * (Desc.wt d z.2.1 * Desc.wt d z.2.2))
    let g : Bool ⊕ (ℤ × Desc d × Desc d) → ℝ≥0∞ := Sum.elim (fun _ => ENNReal.ofReal (1/4)) G
    have hg (x : Bool ⊕ (ℤ × Desc d × Desc d)) : Desc.wt (d+1) x = g x := by
      rcases x with x | x <;> rfl
    have h2 : ∑' z, G z ≤ ENNReal.ofReal (1/2) := by
      simp only [G]
      rw [ENNReal.tsum_mul_left]
      refine mul_le_of_le_one_right' ?_
      rw [tsum_prod (f := fun (k : ℤ) (y : Desc d × Desc d) =>
        ENNReal.ofReal (jumpWt k) * (Desc.wt d y.1 * Desc.wt d y.2))]
      simp only [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      refine mul_le_one jumpWt_sum ?_
      rw [tsum_prod (f := fun (x y : Desc d) => Desc.wt d x * Desc.wt d y)]
      simp only [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
      exact mul_le_one ih ih
    calc ∑' x : Desc (d+1), Desc.wt (d+1) x = ∑' x : Bool ⊕ (ℤ × Desc d × Desc d), g x :=
          tsum_congr hg
      _ = ∑' b : Bool, g (.inl b) + ∑' z, g (.inr z) :=
          Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable
      _ ≤ ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) := by
          refine add_le_add (le_of_eq ?_) h2
          change ∑' _ : Bool, ENNReal.ofReal (1/4) = _
          rw [tsum_bool, two_quarters]
      _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- The function described by a tree on the cell from a to b, with the values A and B at the ends.
A leaf with bit `true` is constant. For a leaf with bit `false` the sum of the function and m t is
affine in the variable ψ t. -/
def Desc.val (ψ : ℝ → ℝ) (m : ℝ) : (d : ℕ) → Desc d → ℝ → ℝ → ℤ → ℤ → ℝ → ℝ
  | 0, true, _, _, A, _, _ => A
  | 0, false, a, b, A, B, t => A + m*a + (B + m*b - (A + m*a))*((ψ t - ψ a)/(ψ b - ψ a)) - m*t
  | _+1, .inl true, _, _, A, _, _ => A
  | _+1, .inl false, a, b, A, B, t =>
      A + m*a + (B + m*b - (A + m*a))*((ψ t - ψ a)/(ψ b - ψ a)) - m*t
  | d+1, .inr z, a, b, A, B, t =>
      if t < (a+b)/2 then Desc.val ψ m d z.2.1 a ((a+b)/2) A (A+z.1) t
      else Desc.val ψ m d z.2.2 ((a+b)/2) b (A+z.1) B t

/-- A leaf with the right bit describes a curve with small oscillation, or a curve of the affine
kind. -/
theorem leaf_exists {ψ u : ℝ → ℝ} {m a b : ℝ} (hab : a < b) (hψ : ∀ t ∈ Icc a b, ψ a ≤ ψ t ∧
    ψ t ≤ ψ b) (hψ' : ψ a < ψ b)
    (h : (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |u s - u t| ≤ 1) ∨
      ∃ α β : ℝ, ∀ t ∈ Icc a b, u t + m*t = α + β*ψ t) :
    ∃ e : Bool, ∀ t ∈ Ico a b, |u t - (if e then (round (u a):ℝ) else
      round (u a) + m*a + (round (u b) + m*b - (round (u a) + m*a))*((ψ t - ψ a)/(ψ b - ψ a))
        - m*t)| ≤ 3/2 := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have ra := abs_le.mp (abs_sub_round (u a))
  have rb := abs_le.mp (abs_sub_round (u b))
  rcases h with h | ⟨α, β, h⟩
  · refine ⟨true, fun t ht => ?_⟩
    have h1 := abs_le.mp (h t (Ico_subset_Icc_self ht) a ha)
    rw [ite_eq_left rfl, abs_le]
    constructor <;> linarith [h1.1, h1.2, ra.1, ra.2]
  · refine ⟨false, fun t ht => ?_⟩
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨p1, p2⟩ := hψ t ht'
    have h0 : 0 < ψ b - ψ a := sub_pos.mpr hψ'
    obtain ⟨s, hs⟩ : ∃ s, s = (ψ t - ψ a)/(ψ b - ψ a) := ⟨_, rfl⟩
    have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) h0.le
    have s1 : s ≤ 1 := by rw [hs, div_le_one h0]; linarith
    have hst : ψ t = ψ a + s*(ψ b - ψ a) := by rw [hs]; field_simp; ring
    have e1 := h t ht'
    have e2 := h a ha
    have e3 := h b hb
    have e4 : u t + m*t = u a + m*a + s*(u b + m*b - (u a + m*a)) := by
      rw [e1, e2, e3, hst]; ring
    rw [← hs, ite_eq_right (by simp)]
    have e5 : u t - (round (u a) + m*a + (round (u b) + m*b - (round (u a) + m*a))*s - m*t) =
        (1-s)*(u a - round (u a)) + s*(u b - round (u b)) := by linear_combination e4
    rw [e5, abs_le]
    constructor <;> nlinarith [ra.1, ra.2, rb.1, rb.2]

end OracleCount.Tolerance
