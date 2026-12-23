module

public import Tolerance.NetSum
import Mathlib.Tactic

/-! # The tree of a curve

A dyadic cell of [0,1] is split if a rule `Sp` says so. If the curve has a small oscillation or is
of the affine kind on every cell that is not split, then some tree describes it with an error of at
most 3/2, and the logarithm of the inverse weight is at most a sum of costs over the split cells
(`tree_exists`). -/

open Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {ψ u : ℝ → ℝ} {m : ℝ} {Sp : ℕ → ℕ → Prop}

/-- The left end of the dyadic cell with index i at level j. -/
def dy (j i : ℕ) : ℝ := (i:ℝ)/2^j

theorem dy_left (j i : ℕ) : dy (j+1) (2*i) = dy j i := by
  unfold dy; rw [pow_succ]; push_cast; field_simp

theorem dy_right (j i : ℕ) : dy (j+1) (2*i+1+1) = dy j (i+1) := by
  rw [← dy_left j (i+1)]; ring_nf

theorem dy_mid (j i : ℕ) : dy (j+1) (2*i+1) = (dy j i + dy j (i+1))/2 := by
  unfold dy; rw [pow_succ]; push_cast; field_simp; ring

theorem dy_succ (j i : ℕ) : dy j (i+1) = dy j i + 1/2^j := by
  unfold dy; push_cast; ring

theorem dy_mem {j i : ℕ} (h : i ≤ 2^j) : dy j i ∈ Icc (0:ℝ) 1 := by
  have h2 : (0:ℝ) < 2^j := by positivity
  refine ⟨by unfold dy; positivity, ?_⟩
  unfold dy
  rw [div_le_one h2]; exact_mod_cast h

theorem dy_lt (j i : ℕ) : dy j i < dy j (i+1) := by
  rw [dy_succ]; linarith [show (0:ℝ) < 1/2^j by positivity]

/-- The jump from the left end to the middle. -/
def halfJump (u : ℝ → ℝ) (j i : ℕ) : ℝ := |u (dy (j+1) (2*i+1)) - u (dy j i)|

/-- The cost of a split cell. -/
def nodeCost (u : ℝ → ℝ) (j i : ℕ) : ℝ := log 8 + log (36+4*halfJump u j i^2)

theorem nodeCost_nonneg (u : ℝ → ℝ) (j i : ℕ) : 0 ≤ nodeCost u j i := by
  refine add_nonneg (log_nonneg (by norm_num)) (log_nonneg ?_)
  linarith [sq_nonneg (halfJump u j i)]

open Classical in
/-- The cost of the split cells at depth e below a cell. -/
def levelCost (u : ℝ → ℝ) (Sp : ℕ → ℕ → Prop) (j i e : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (i*2^e) ((i+1)*2^e), if Sp (j+e) k then nodeCost u (j+e) k else 0

theorem levelCost_nonneg (u : ℝ → ℝ) (Sp : ℕ → ℕ → Prop) (j i e : ℕ) :
    0 ≤ levelCost u Sp j i e := by
  refine Finset.sum_nonneg fun k _ => ?_
  split
  · exact nodeCost_nonneg u _ _
  · exact le_rfl

theorem levelCost_split (u : ℝ → ℝ) (Sp : ℕ → ℕ → Prop) (j i e : ℕ) :
    levelCost u Sp j i (e+1) =
      levelCost u Sp (j+1) (2*i) e + levelCost u Sp (j+1) (2*i+1) e := by
  have h1 : i*2^(e+1) = 2*i*2^e := by ring
  have h2 : (i+1)*2^(e+1) = (2*i+1+1)*2^e := by ring
  have h3 : j+(e+1) = j+1+e := by ring
  unfold levelCost
  rw [h1, h2, h3, Finset.sum_Ico_consecutive]
  · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)

/-- The cost of the tree. -/
def treeCost (u : ℝ → ℝ) (Sp : ℕ → ℕ → Prop) (d j i : ℕ) : ℝ :=
  log 4 + ∑ e ∈ Finset.range d, levelCost u Sp j i e

theorem treeCost_ge (u : ℝ → ℝ) (Sp : ℕ → ℕ → Prop) (d j i : ℕ) :
    log 4 ≤ treeCost u Sp d j i :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => levelCost_nonneg u Sp j i e)

theorem treeCost_split {j i : ℕ} (h : Sp j i) (d : ℕ) : treeCost u Sp (d+1) j i + log 4 =
    nodeCost u j i + treeCost u Sp d (j+1) (2*i) + treeCost u Sp d (j+1) (2*i+1) := by
  classical
  unfold treeCost
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun e _ => levelCost_split u Sp j i e,
    Finset.sum_add_distrib]
  have h0 : levelCost u Sp j i 0 = nodeCost u j i := by
    unfold levelCost
    rw [pow_zero, mul_one, mul_one, Nat.Ico_succ_singleton, Finset.sum_singleton, add_zero,
      ite_eq_left h]
  rw [h0]; ring

theorem quarter_exp : ENNReal.ofReal (exp (-log 4)) = ENNReal.ofReal (1/4) := by
  rw [exp_neg, exp_log (by norm_num)]; norm_num

/-- The rounded value of the curve at a dyadic point. -/
def rd (u : ℝ → ℝ) (j i : ℕ) : ℤ := round (u (dy j i))

theorem leaf_bool (hψ : StrictMonoOn ψ (Icc 0 1)) {j i : ℕ} (hi : i < 2^j)
    (h : (∀ s ∈ Icc (dy j i) (dy j (i+1)), ∀ t ∈ Icc (dy j i) (dy j (i+1)), |u s - u t| ≤ 1) ∨
      ∃ α β : ℝ, ∀ t ∈ Icc (dy j i) (dy j (i+1)), u t + m*t = α + β*ψ t) :
    ∃ e : Bool, ∀ t ∈ Ico (dy j i) (dy j (i+1)), |u t - Desc.val ψ m 0 e (dy j i) (dy j (i+1))
      (rd u j i) (rd u j (i+1)) t| ≤ 3/2 := by
  have m1 := dy_mem hi.le
  have m2 := dy_mem (j := j) (i := i+1) hi
  have hlt := dy_lt j i
  obtain ⟨e, he⟩ := leaf_exists (ψ := ψ) hlt (fun t ht => by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨m1.1.trans ht.1, ht.2.trans m2.2⟩
    exact ⟨hψ.monotoneOn m1 ht' ht.1, hψ.monotoneOn ht' m2 ht.2⟩) (hψ m1 m2 hlt) h
  refine ⟨e, fun t ht => ?_⟩
  have := he t ht
  cases e <;> simpa [Desc.val, rd] using this

theorem tree_exists (hψ : StrictMonoOn ψ (Icc 0 1)) {J : ℕ}
    (hleaf : ∀ j i, j ≤ J → i < 2^j → ¬ Sp j i →
      (∀ s ∈ Icc (dy j i) (dy j (i+1)), ∀ t ∈ Icc (dy j i) (dy j (i+1)), |u s - u t| ≤ 1) ∨
      ∃ α β : ℝ, ∀ t ∈ Icc (dy j i) (dy j (i+1)), u t + m*t = α + β*ψ t)
    (hJ : ∀ i < 2^J, ¬ Sp J i) : ∀ d j i, j + d = J → i < 2^j → ∃ x : Desc d,
      (∀ t ∈ Ico (dy j i) (dy j (i+1)), |u t - Desc.val ψ m d x (dy j i) (dy j (i+1))
        (rd u j i) (rd u j (i+1)) t| ≤ 3/2) ∧
      ENNReal.ofReal (exp (-treeCost u Sp d j i)) ≤ Desc.wt d x := by
  intro d
  induction d with
  | zero =>
    intro j i hj hi
    rw [add_zero] at hj; subst hj
    obtain ⟨e, he⟩ := leaf_bool hψ hi (hleaf j i le_rfl hi (hJ i hi))
    refine ⟨e, he, ?_⟩
    change _ ≤ ENNReal.ofReal (1/4)
    simp [treeCost, quarter_exp]
  | succ d ih =>
    intro j i hj hi
    by_cases hs : Sp j i
    · have i1 : 2*i < 2^(j+1) := by rw [pow_succ]; omega
      have i2 : 2*i+1 < 2^(j+1) := by rw [pow_succ]; omega
      obtain ⟨x, x1, x2⟩ := ih (j+1) (2*i) (by omega) i1
      obtain ⟨y, y1, y2⟩ := ih (j+1) (2*i+1) (by omega) i2
      have e0 : rd u (j+1) (2*i) = rd u j i := by unfold rd; rw [dy_left]
      have e2 : rd u (j+1) (2*i+1+1) = rd u j (i+1) := by unfold rd; rw [dy_right]
      rw [e0, dy_left] at x1
      rw [e2, dy_right] at y1
      obtain ⟨k, hk⟩ : ∃ k, k = rd u (j+1) (2*i+1) - rd u j i := ⟨_, rfl⟩
      have hk' : rd u (j+1) (2*i+1) = rd u j i + k := by omega
      rw [hk'] at x1 y1
      refine ⟨.inr (k, x, y), fun t ht => ?_, ?_⟩
      · change |u t - if t < (dy j i + dy j (i+1))/2 then _ else _| ≤ 3/2
        rw [← dy_mid]
        split
        · next h => exact x1 t ⟨ht.1, h⟩
        · next h => exact y1 t ⟨not_lt.mp h, ht.2⟩
      · change _ ≤ ENNReal.ofReal (1/2) * (ENNReal.ofReal (jumpWt k) *
          (Desc.wt d x * Desc.wt d y))
        have h1 : |(k:ℝ)| ≤ 1 + halfJump u j i := by
          have r1 := abs_le.mp (abs_sub_round (u (dy (j+1) (2*i+1))))
          have r2 := abs_le.mp (abs_sub_round (u (dy j i)))
          have r3 := le_abs_self (u (dy (j+1) (2*i+1)) - u (dy j i))
          have r4 := neg_abs_le (u (dy (j+1) (2*i+1)) - u (dy j i))
          rw [hk]; unfold rd halfJump; push_cast
          rw [abs_le]; constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]
        have h2 := jump_cost (abs_nonneg _) h1
        have h3 := treeCost_split (u := u) hs d
        have h4 : -treeCost u Sp (d+1) j i = log (1/2) + (-log (36+4*halfJump u j i^2) +
            (-treeCost u Sp d (j+1) (2*i) + -treeCost u Sp d (j+1) (2*i+1))) := by
          have e8 : log 8 = log 4 + log 2 := by
            rw [← log_mul (by norm_num) (by norm_num)]; norm_num
          have e2 : log (1/2) = -log 2 := by rw [one_div, log_inv]
          unfold nodeCost at h3
          rw [e2]; linarith
        rw [h4, exp_add, exp_add, exp_add, exp_log (by norm_num), exp_neg (log _),
          exp_log (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (exp_pos _).le]
        gcongr
        rw [← one_div]; exact h2
    · obtain ⟨e, he⟩ := leaf_bool hψ hi (hleaf j i (by omega) hi hs)
      refine ⟨.inl e, fun t ht => ?_, ?_⟩
      · have := he t ht
        cases e <;> exact this
      · change _ ≤ ENNReal.ofReal (1/4)
        rw [← quarter_exp]
        exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (treeCost_ge u Sp _ j i)))

end OracleCount.Tolerance
