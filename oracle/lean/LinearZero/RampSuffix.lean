module

public import LinearZero.RampComposition
public import LinearZero.RampGain

/-!
# Tracing two near-optimal compositions from the right

A discrepancy in squared heights controls the width discrepancy in
proportion to the mass of the bin. Charge this error to the part of the
sample already traced. The total error never exceeds 4 n⁴ a, even for
a suffix of singleton bins.
-/

noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral

open FreeCuts Scan Rigid

variable {n : ℕ} {X : Fin n → ℝ} {P Q u v w z : List Knot}
    {p q r t : Knot} {a e : ℝ}

/-- Moving from right to left, retain a displacement budget proportional
to the cumulative mass already scanned. -/
def budget (n : ℕ) (a : ℝ) (j : ℕ) := (1 - (j:ℝ) / n) * (4 * (n:ℝ)^4 * a)

private theorem reciprocal_error (hn : 0 < n) (ha : 0 < a)
    {g h : ℝ} (hg : 1/(n:ℝ) ≤ g) (hh : 1/(n:ℝ) ≤ h)
    (err : |g^2-h^2| ≤ 8*(n:ℝ)*a) :
    |1/h - 1/g| ≤ 4*(n:ℝ)^4*a := by
  have h0 : 0 < 1/(n:ℝ) := by positivity
  have g0 := h0.trans_le hg
  have h1 := h0.trans_le hh
  have lo : 2 * (1/(n:ℝ))^3 ≤ (g+h)*(h*g) := by
    rw [show 2 * (1/(n:ℝ))^3 = (1/n + 1/n)*((1/n)*(1/n:ℝ)) by ring]
    exact mul_le_mul (add_le_add hg hh) (mul_le_mul hh hg h0.le h1.le)
      (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (g+h)*(h*g) by positivity)
  have eq : (1/h-1/g)*((g+h)*(h*g)) = g^2-h^2 := by field_simp; ring
  rw [← abs_of_pos (show 0 < (g+h)*(h*g) by positivity),← abs_mul,eq,
    abs_of_pos (show 0 < (g+h)*(h*g) by positivity)]
  refine err.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lo
    (by positivity : 0 ≤ 4*(n:ℝ)^4*a)))
  field_simp
  norm_num

private theorem height_lower (hn : 0 < n) (h : IsPartition X (u ++ p :: q :: v))
    (lt : p.2 < q.2) : 1/(n:ℝ) ≤ height n p q := by
  obtain ⟨lo,pq,hi,_⟩ := step h
  have eq : height n p q * (q.1-p.1) = share n p.2 q.2 := height_mul hn pq
  exact (share_lb hn lt).trans (eq ▸
    mul_le_of_le_one_right (height_pos hn pq lt).le (by linarith : q.1-p.1 ≤ 1))

/-- Predict the width of the second bin using the first bin's level.
This is valid for a smaller trial share as well as for an equal share. -/
theorem trial_error (hn : 0 < n) (ha : 0 < a)
    (hp : IsPartition X (u ++ p :: q :: v)) (hr : IsPartition X (w ++ r :: t :: z))
    (eq : q.2 = t.2) (le : p.2 ≤ r.2) (lt : r.2 < t.2)
    (near : |q.1-t.1| ≤ budget n a q.2)
    (align : |level n p q - level n r t| ≤ 8*(n:ℝ)*a) :
    ∃ g : ℝ, 0 < g ∧ g^2 - height n p q ^ 2 = 2 * share n p.2 r.2 ∧
      |(q.1-r.1) - share n r.2 q.2 / g| ≤ budget n a r.2 := by
  have pq : p.2 < q.2 := by omega
  have hi := height_lower hn hp pq
  have hj := height_lower hn hr lt
  have h0 : 0 < 1/(n:ℝ) := by positivity
  have delta : 0 ≤ share n p.2 r.2 := by
    unfold share
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity))
  let g := √(height n p q ^ 2 + 2 * share n p.2 r.2)
  have eg : g^2 = height n p q ^ 2 + 2 * share n p.2 r.2 := Real.sq_sqrt (by positivity)
  have hg : 1/(n:ℝ) ≤ g :=
    hi.trans (le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _))
  have err : |g^2 - height n r t ^ 2| ≤ 8*(n:ℝ)*a := by
    have id : g^2 - height n r t ^ 2 = level n p q - level n r t := by
      rw [eg,level,level,share,eq]
      ring
    rwa [id]
  have reci := reciprocal_error hn ha hg hj err
  have mass : 0 ≤ share n r.2 q.2 := h0.le.trans (share_lb hn (by omega))
  have ht : height n r t * (t.1 - r.1) = share n r.2 q.2 := by
    rw [eq]; exact height_mul hn (step hr).2.1
  have hz := (h0.trans_le hj).ne'
  have id : q.1-r.1-share n r.2 q.2/g =
      (q.1-t.1) + share n r.2 q.2 * (1/height n r t - 1/g) := by
    rw [← ht]
    field_simp
    ring
  refine ⟨g,h0.trans_le hg,by linarith,?_⟩
  rw [id]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg mass]
  refine (add_le_add near (mul_le_mul_of_nonneg_left reci mass)).trans ?_
  unfold budget share
  exact le_of_eq (by ring)

theorem matched_error (hn : 0 < n) (ha : 0 < a)
    (hp : IsPartition X (u ++ p :: q :: v)) (hr : IsPartition X (w ++ r :: t :: z))
    (eq : q.2 = t.2) (same : p.2 = r.2) (lt : r.2 < t.2)
    (near : |q.1-t.1| ≤ budget n a q.2)
    (align : |level n p q - level n r t| ≤ 8*(n:ℝ)*a) :
    |p.1-r.1| ≤ budget n a p.2 := by
  obtain ⟨g,hg,eg,err⟩ := trial_error hn ha hp hr eq same.le lt near align
  have hs : share n p.2 r.2 = 0 := by simp [share,same]
  have H := height_pos hn (step hp).2.1 (by omega)
  have G : g = height n p q := by rw [hs] at eg; nlinarith
  have wid : share n r.2 q.2 / g = q.1-p.1 := by
    rw [G,← same,div_eq_iff H.ne',mul_comm]
    exact (height_mul hn (step hp).2.1).symm
  rw [wid,← same,show q.1-r.1-(q.1-p.1) = p.1-r.1 by ring] at err
  exact err

/-- A local implication for two bins ending at the same cumulative count.
The right endpoints can differ in position. -/
def Backstep (n : ℕ) (a : ℝ) (P Q : List Knot) : Prop :=
  ∀ u p q v w r t z, P = u ++ p :: q :: v → Q = w ++ r :: t :: z →
    q.2 = t.2 → 0 < q.2 → |q.1-t.1| ≤ budget n a q.2 →
    p.2 = r.2 ∧ |p.1-r.1| ≤ budget n a p.2

private theorem compare_prefix (hp : IsPartition X P) (hq : IsPartition X Q)
    (back : Backstep n a P Q) (ep : P = u ++ q :: v) (eq : Q = w ++ t :: z)
    (same : q.2 = t.2) (near : |q.1-t.1| ≤ budget n a q.2) :
    composition (u ++ [q]) = composition (w ++ [t]) := by
  induction u using List.reverseRecOn generalizing q v w t z with
  | nil =>
    have h0 : q = (0,0) := by simpa [ep] using hp.first
    have ht : t.2 = 0 := by rw [← same,h0]
    rw [prefix_zero (eq ▸ hq : IsPartition X (w ++ t :: z)) ht]
    rfl
  | append_singleton u p ih =>
    have h : IsPartition X ((u ++ [p]) ++ q :: v) := ep ▸ hp
    have h' : IsPartition X (w ++ t :: z) := eq ▸ hq
    by_cases zero : q.2 = 0
    · rw [prefix_zero h zero,prefix_zero h' (same.symm.trans zero)]
    have pos := Nat.pos_of_ne_zero zero
    obtain ⟨w,r,rfl⟩ : ∃ w' r, w = w' ++ [r] := by
      cases w using List.reverseRecOn with
      | nil =>
        have h0 : t = (0,0) := by simpa using h'.first
        simp [same,h0] at zero
      | append_singleton => exact ⟨_,_,rfl⟩
    rw [List.append_assoc,List.singleton_append] at ep eq ⊢
    rw [List.append_assoc,List.singleton_append]
    obtain ⟨er,nr⟩ := back _ _ _ _ _ _ _ _ ep eq same pos near
    have prev := ih ep eq er nr
    rw [composition_join u p,composition_join w r,prev]
    simp only [composition,List.map_cons,List.map_nil,er,same]

/-- All positive increments agree by induction starting from (1,n). -/
theorem same_composition (hn : 0 < n) (hp : IsPartition X P) (hq : IsPartition X Q)
    (back : Backstep n a P Q) : composition P = composition Q := by
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp hp.last
  obtain ⟨w,rfl⟩ := List.getLast?_eq_some_iff.mp hq.last
  exact compare_prefix (u := u) (w := w) (v := []) (z := []) hp hq back rfl rfl rfl
    (by simp [budget,show (n:ℝ) ≠ 0 by positivity])


/-- A smaller right share in the second fit would give an admissible
split of the first fit, whose gain exceeds the entire loss allowance. -/
private theorem no_smaller_share (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a) (ha' : a ≤ 1/(10000*(n:ℝ)^9))
    (he : e < 1/(625*(n:ℝ)^8)) (hp : Candidate X e (u ++ p :: q :: v))
    (hr : IsPartition X (w ++ r :: t :: z)) (eq : q.2 = t.2) (lt : r.2 < t.2)
    (near : |q.1-t.1| ≤ budget n a q.2)
    (align : |level n p q - level n r t| ≤ 8*(n:ℝ)*a) : r.2 ≤ p.2 := by
  by_contra! h
  obtain ⟨g,hg,eg,err⟩ := trial_error hn ha hp.feasible hr eq h.le lt near align
  refine gain_exclude hn inside inj ha ha' he hp (r := r) (hr.count r (by simp))
    h (by omega) hg eg (err.trans ?_)
  unfold budget
  have lo : 0 ≤ (r.2:ℝ) / n := by positivity
  have hi := mul_le_of_le_one_left (show 0 ≤ 4*(n:ℝ)^4*a by positivity)
    (sub_le_self (1:ℝ) lo)
  exact hi.trans (by gcongr; norm_num)

/-- The only information required about forces here is the alignment
of levels of bins ending at the same cumulative count. -/
theorem of_aligned (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a) (ha' : a ≤ 1/(10000*(n:ℝ)^9))
    (he : e < 1/(625*(n:ℝ)^8)) (hp : Minimum X e P) (hq : Minimum X e Q)
    (align : ∀ u p q v w r t z, P = u ++ p :: q :: v → Q = w ++ r :: t :: z →
      q.2 = t.2 → 0 < q.2 → |level n p q - level n r t| ≤ 8*(n:ℝ)*a) :
    composition P = composition Q := by
  apply same_composition (a := a) hn hp.feasible hq.feasible
  intro u p q v w r t z ep eq same pos near
  have levels := align u p q v w r t z ep eq same pos
  have lp := hp.occupied hn u p q v ep pos
  have lr := hq.occupied hn w r t z eq (same ▸ pos)
  subst P Q
  have first := no_smaller_share hn inside inj ha ha' he hp.toCandidate hq.feasible
    same lr near levels
  rw [abs_sub_comm,same] at near
  rw [abs_sub_comm] at levels
  have second := no_smaller_share hn inside inj ha ha' he hq.toCandidate hp.feasible
    same.symm lp near levels
  have left := le_antisymm first second
  refine ⟨left.symm, ?_⟩
  rw [abs_sub_comm,← left]
  exact matched_error hn ha hq.feasible hp.feasible same.symm left lp near levels

end LinearZero.GapIntegral
