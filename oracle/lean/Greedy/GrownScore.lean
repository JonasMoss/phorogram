import Greedy.Grown
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Scores of trees, and what a price per bin can cost

`lsScore_eq` and `logScore_eq` say that the scores of a tree are the integral of nH^2 and the sum of
2 log H(X_i). `prune_loss` compares a pruning P with the tree T. The loss of P is at most twice that
of T, plus twice the drop of the integral of H^2. If the heights are bounded, both scores control
that drop (`score_drop`).
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck

variable {X : List ℝ} {A : Rule X} {l c r : Cut X} {T P : Tree X} {f : ℝ → ℝ}
  {s : Cut X → Cut X → ℝ}

/-- The integral of H^2 over one bin. -/
def sq (l r : Cut X) : ℝ := height l r ^ 2 * (r.x - l.x)

/-- The share of the observations in one bin. -/
def mass (l r : Cut X) : ℝ := ((r.k:ℝ) - l.k) / X.length

theorem height_mul (h : l.x < r.x) : height l r * (r.x - l.x) = mass l r :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'

theorem lsScore_sq (hX : X ≠ []) (h : l.x < r.x) : lsScore l r = X.length * sq l r := by
  have h1 := (sub_pos.mpr h).ne'
  have h2 : (X.length:ℝ) ≠ 0 := by simpa using hX
  unfold lsScore sq height
  field_simp

theorem Legal.inside (h : Legal A l T r) (hA : ∀ l c r, A l c r → Inside l c r) (hlr : l.x < r.x) :
    Leaves (fun l r => l.x < r.x) l T r :=
  h.leaves (S := fun l r => l.x < r.x) (fun _ _ _ hc _ => hA _ _ _ hc) hlr

/-- The least-squares score of a tree is n times the integral of H^2. -/
theorem lsScore_eq (hX : X ≠ []) (h : Legal A l T r) (hA : ∀ l c r, A l c r → Inside l c r)
    (hlr : l.x < r.x) :
    T.sum lsScore l r = X.length * ∫ x in l.x..r.x, hist l T.cuts r x ^ 2 := by
  have h1 := treeLoss_eq (f := fun _ => 0) h hA hlr (by simp) (by simp)
  simp only [treeLoss, loss, sub_zero, hist, intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [h1, ← sum_mul]
  have e := h.inside hA hlr
  refine le_antisymm (sum_le (e.mono fun l r h => ?_)) (sum_le (e.mono fun l r h => ?_)) <;>
    rw [lsScore_sq hX h, sq] <;> exact le_of_eq (by ring)

/-- One bin with any constant v, against the bins of a tree. -/
theorem const_loss (hf : Continuous f) (v : ℝ) (h : Leaves (fun l r => l.x < r.x) l T r) :
    ∫ x in l.x..r.x, (v - f x)^2 ≤ 2 * T.sum (fun l r => loss f l [] r) l r +
      2 * (T.sum sq l r - 2 * v * mass l r + v^2 * (r.x - l.x)) := by
  have i1 (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable _ _
  have i2 (a b : ℝ) : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable _ _
  induction T generalizing l r with
  | leaf =>
    have h0 : 0 ≤ ∫ x in l.x..r.x, ((2 * height l r - v) - f x)^2 :=
      intervalIntegral.integral_nonneg_of_forall (le_of_lt h) fun _ => sq_nonneg _
    have hm := height_mul h
    simp only [Tree.sum, loss, hist, sq] at *
    rw [bin_eq (i1 _ _) (i2 _ _)] at h0 ⊢
    rw [bin_eq (i1 _ _) (i2 _ _), ← hm]
    nlinarith
  | node c L R hL hR =>
    have h1 := hL h.1
    have h2 := hR h.2
    have h3 (a b : ℝ) : IntervalIntegrable (fun x => (v - f x)^2) volume a b :=
      ((continuous_const.sub hf).pow 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (h3 l.x c.x) (h3 c.x r.x)]
    have h4 : mass l r = mass l c + mass c r := by unfold mass; ring
    simp only [Tree.sum, h4]
    linarith

/-- The drop of the integral of H^2 is a squared distance, so it is not negative. -/
theorem sq_drop (v : ℝ) (h : Leaves (fun l r => l.x < r.x) l T r) :
    0 ≤ T.sum sq l r - 2 * v * mass l r + v^2 * (r.x - l.x) := by
  induction T generalizing l r with
  | leaf =>
    have hm := height_mul h
    have := mul_nonneg (sq_nonneg (height l r - v)) (sub_pos.mpr h).le
    simp only [Tree.sum, sq, ← hm]
    linarith
  | node c L R hL hR =>
    have h4 : mass l r = mass l c + mass c r := by unfold mass; ring
    simp only [Tree.sum, h4]
    linarith [hL h.1, hR h.2]

theorem sum_lt (h : Leaves (fun l r => l.x < r.x) l T r) : l.x < r.x := by
  induction T generalizing l r with
  | leaf => exact h
  | node c L R hL hR => exact (hL h.1).trans (hR h.2)

theorem own_height (h : l.x < r.x) :
    2 * height l r * mass l r - height l r ^ 2 * (r.x - l.x) = sq l r := by
  rw [← height_mul h, sq]; ring

/-- A pruning P of T has at most twice the loss of T, plus twice the drop of the integral of H^2. -/
theorem prune_loss (hf : Continuous f) (hP : Prunes P T)
    (h : Leaves (fun l r => l.x < r.x) l T r) :
    P.sum (fun l r => loss f l [] r) l r ≤ 2 * T.sum (fun l r => loss f l [] r) l r +
      2 * (T.sum sq l r - P.sum sq l r) := by
  induction hP generalizing l r with
  | stop T =>
    have := const_loss hf (height l r) h
    have e := own_height (sum_lt h)
    simp only [Tree.sum]
    rw [show loss f l [] r = ∫ x in l.x..r.x, (height l r - f x)^2 from rfl]
    linarith
  | keep c _ _ hL hR =>
    simp only [Tree.sum]
    linarith [hL h.1, hR h.2]

/-- Relative entropy against a squared distance, for heights up to M. -/
theorem entropy_ge {h v M : ℝ} (h0 : 0 ≤ h) (hv : 0 < v) (hM : h ≤ M) (hM' : v ≤ M) :
    (h - v)^2 / (4 * M) ≤ h * Real.log h - h * Real.log v - h + v := by
  have hM0 : 0 < M := hv.trans_le hM'
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ a^2 = h := ⟨√h, Real.sqrt_nonneg _, Real.sq_sqrt h0⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ b^2 = v := ⟨√v, Real.sqrt_pos.mpr hv, Real.sq_sqrt hv.le⟩
  have h1 : (a^2 - b^2)^2 / (4*M) ≤ (a-b)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (a+b)^2 ≤ 4*M := by nlinarith [sq_nonneg (a-b)]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (a-b))]
  refine h1.trans ?_
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · have h2 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h2
    rw [Real.log_pow, Real.log_pow]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*a^2)
    have h4 : 2*a^2*(b/a - 1) = 2*a*b - 2*a^2 := by field_simp
    rw [h4] at h3
    push_cast
    nlinarith

theorem height_nonneg (h : l.x < r.x) : 0 ≤ height l r := by
  have := Cut.k_le h
  have h1 : (0:ℝ) ≤ (r.k:ℝ) - l.k := sub_nonneg.mpr (Nat.cast_le.mpr this)
  exact div_nonneg (div_nonneg h1 (Nat.cast_nonneg _)) (sub_pos.mpr h).le

theorem logScore_mass (hX : X ≠ []) (l r : Cut X) :
    logScore l r = 2 * X.length * (mass l r * Real.log (height l r)) := by
  have h2 : (X.length:ℝ) ≠ 0 := by simpa using hX
  unfold logScore mass; field_simp

theorem entropy_sum {v M : ℝ} (hv : 0 < v) (hM : v ≤ M)
    (h : Leaves (fun l r => l.x < r.x ∧ height l r ≤ M) l T r) :
    (T.sum sq l r - 2 * v * mass l r + v^2 * (r.x - l.x)) / (4*M) ≤
      T.sum (fun l r => mass l r * Real.log (height l r)) l r - mass l r * Real.log v -
        mass l r + v * (r.x - l.x) := by
  induction T generalizing l r with
  | leaf =>
    have h1 := entropy_ge (height_nonneg h.1) hv h.2 hM
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr h.1).le
    simp only [Tree.sum, sq, ← height_mul h.1]
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring
  | node c L R hL hR =>
    have h4 : mass l r = mass l c + mass c r := by unfold mass; ring
    have h1 := add_le_add (hL h.1) (hR h.2)
    simp only [Tree.sum, h4]
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_)) <;> ring

theorem mass_le {M : ℝ} (h : Leaves (fun l r => l.x < r.x ∧ height l r ≤ M) l T r) :
    mass l r ≤ M * (r.x - l.x) := by
  induction T generalizing l r with
  | leaf => rw [← height_mul h.1]; exact mul_le_mul_of_nonneg_right h.2 (sub_pos.mpr h.1).le
  | node c L R hL hR =>
    have h4 : mass l r = mass l c + mass c r := by unfold mass; ring
    linarith [hL h.1, hR h.2]

/-- In an empty bin all scores vanish. -/
theorem empty_sum (h : Leaves (fun l r => l.x < r.x) l T r) (h0 : mass l r = 0) :
    T.sum sq l r = 0 ∧ T.sum (fun l r => mass l r * Real.log (height l r)) l r = 0 := by
  induction T generalizing l r with
  | leaf =>
    have : height l r = 0 := by
      have := height_mul h
      rw [h0] at this
      exact (mul_eq_zero.mp this).resolve_right (sub_pos.mpr h).ne'
    simp [Tree.sum, sq, this, h0]
  | node c L R hL hR =>
    have h4 : mass l r = mass l c + mass c r := by unfold mass; ring
    have p {a b : Cut X} (h : a.x < b.x) : 0 ≤ mass a b := by
      rw [← height_mul h]; exact mul_nonneg (height_nonneg h) (sub_pos.mpr h).le
    have h5 := p (sum_lt h.1)
    have h6 := p (sum_lt h.2)
    obtain ⟨a1, a2⟩ := hL h.1 (by linarith)
    obtain ⟨b1, b2⟩ := hR h.2 (by linarith)
    simp only [Tree.sum, a1, a2, b1, b2, add_zero, and_self]

/-- If the heights are at most M, a drop of either score controls the drop of the integral of H^2. -/
theorem score_drop (hX : X ≠ []) (hs : s = lsScore ∨ s = logScore) {M : ℝ} (hM : 1 ≤ M)
    (hP : Prunes P T) (h : Leaves (fun l r => l.x < r.x ∧ height l r ≤ M) l T r) :
    X.length * (T.sum sq l r - P.sum sq l r) ≤ 2 * M * (T.sum s l r - P.sum s l r) := by
  have hn : (0:ℝ) < X.length := by simpa [Nat.pos_iff_ne_zero] using hX
  induction hP generalizing l r with
  | stop T =>
    have h' : Leaves (fun l r => l.x < r.x) l T r := h.mono fun _ _ h => h.1
    have hlr := sum_lt h'
    have e := own_height hlr
    rcases hs with rfl | rfl
    · have h1 : T.sum lsScore l r = X.length * T.sum sq l r := by
        rw [← sum_mul]
        exact le_antisymm (sum_le (h'.mono fun _ _ h => (lsScore_sq hX h).le))
          (sum_le (h'.mono fun _ _ h => (lsScore_sq hX h).ge))
      have h2 := sq_drop (height l r) h'
      simp only [Tree.sum]
      rw [h1, lsScore_sq hX hlr, ← mul_sub]
      have h3 : 0 ≤ T.sum sq l r - sq l r := by linarith
      nlinarith [mul_nonneg hn.le h3]
    · have h1 : T.sum logScore l r = 2 * X.length *
          T.sum (fun l r => mass l r * Real.log (height l r)) l r := by
        rw [← sum_mul]; congr 1; ext l r; exact logScore_mass hX l r
      simp only [Tree.sum]
      rw [h1, logScore_mass hX]
      have hM0 : 0 < M := by linarith
      rcases (height_nonneg hlr).eq_or_lt with h0 | h0
      · have hm : mass l r = 0 := by rw [← height_mul hlr, ← h0, zero_mul]
        obtain ⟨a1, a2⟩ := empty_sum h' hm
        simp [a1, a2, hm, sq, ← h0]
      · have hv : height l r ≤ M := by
          have := mass_le h
          rw [← height_mul hlr] at this
          exact le_of_mul_le_mul_right this (sub_pos.mpr hlr)
        have h3 := entropy_sum h0 hv h
        rw [height_mul hlr, div_le_iff₀ (by positivity)] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 hn.le
        nlinarith
  | keep c _ _ hL hR =>
    simp only [Tree.sum]
    linarith [hL h.1, hR h.2]

/-- With bins of width at least w there are at most (r-l)/w of them. -/
theorem leaves_le {w : ℝ} (h : Leaves (fun l r => w ≤ r.x - l.x) l T r) :
    T.leaves * w ≤ r.x - l.x := by
  induction T generalizing l r with
  | leaf => simpa [Tree.leaves] using (show w ≤ r.x - l.x from h)
  | node c L R hL hR =>
    simp only [Tree.leaves]; push_cast
    linarith [hL h.1, hR h.2]

/-! ### The likelihood score is 2 log H summed over the observations -/

theorem hist_append {a c r : Cut X} {cs ds : List (Cut X)} (hi : Cuts a cs c) (x : ℝ) :
    hist a (cs ++ c :: ds) r x = if x ≤ c.x then hist a cs c x else hist c ds r x := by
  induction cs generalizing a with
  | nil => rfl
  | cons b cs ih =>
    obtain ⟨_, hbc⟩ := increasing_cons.mp hi
    simp only [List.cons_append, hist, ih hbc]
    by_cases h1 : x ≤ b.x
    · simp [h1, h1.trans hbc.lt.le]
    · simp [h1]

theorem filter_split (Y : List ℝ) {a c r : ℝ} (h1 : a ≤ c) (h2 : c ≤ r) (g g' : ℝ → ℝ) :
    ((Y.filter fun x => a < x ∧ x ≤ c).map g).sum + ((Y.filter fun x => c < x ∧ x ≤ r).map g').sum =
      ((Y.filter fun x => a < x ∧ x ≤ r).map fun x => if x ≤ c then g x else g' x).sum := by
  induction Y with
  | nil => simp
  | cons y Y ih =>
    simp only [Bool.decide_and] at ih
    simp only [List.filter_cons]
    by_cases a1 : y ≤ c
    · have a3 := a1.trans h2
      by_cases a2 : a < y <;> simp [a1, a2, a3, not_lt.mpr a1, ← ih, add_assoc]
    · have a2 := h1.trans_lt (not_le.mp a1)
      by_cases a3 : y ≤ r <;> simp [a1, a2, a3, not_le.mp a1, ← ih, add_left_comm]

/-- If no observation lies on a cut, the likelihood score is the sum of 2 log H(X_i). -/
theorem logScore_eq (h : Legal A l T r) (hA : ∀ l c r, A l c r → Inside l c r) (hlr : l.x < r.x)
    (hk : ∀ c ∈ l :: r :: T.cuts, c.k = X.countP (fun y => y ≤ c.x)) :
    T.sum logScore l r = 2 * ((X.filter fun x => l.x < x ∧ x ≤ r.x).map
      fun x => Real.log (hist l T.cuts r x)).sum := by
  induction T generalizing l r with
  | leaf =>
    have h1 := hk l (by simp)
    have h2 := hk r (by simp)
    have h3 : ∀ Y : List ℝ, Y.countP (fun y => y ≤ r.x) =
        Y.countP (fun y => y ≤ l.x) + (Y.filter fun x => l.x < x ∧ x ≤ r.x).length := by
      intro Y
      induction Y with
      | nil => rfl
      | cons y Y ih =>
        rw [List.countP_cons, List.countP_cons, ih, List.filter_cons]
        by_cases a : y ≤ l.x
        · simp [a, a.trans hlr.le, not_lt.mpr a]; omega
        · by_cases b : y ≤ r.x <;> simp [a, b, not_le.mp a]; omega
    have h4 := h3 X
    rw [← h1, ← h2] at h4
    simp only [Tree.sum, Tree.cuts, hist, List.map_const', List.sum_replicate, nsmul_eq_mul,
      logScore, h4]
    push_cast; ring
  | node c L R hL hR =>
    obtain ⟨hc, hc'⟩ := hA _ _ _ h.1
    have e1 := hL h.2.1 hc fun d hd => hk d (by simp [Tree.cuts] at hd ⊢; tauto)
    have e2 := hR h.2.2 hc' fun d hd => hk d (by simp [Tree.cuts] at hd ⊢; tauto)
    have hi := h.2.1.increasing hA hc
    simp only [Tree.sum, e1, e2, Tree.cuts, hist_append hi]
    rw [← mul_add]; congr 1
    rw [filter_split X hc.le hc'.le]
    refine congrArg (fun t => (List.map t _).sum) ?_
    ext x
    split_ifs <;> rfl

end GrownTree
