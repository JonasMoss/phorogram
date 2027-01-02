module

public import LinearZero.RampSplit

/-!
# Cost of rounding the optimal ramp knots

For placements with the same cumulative counts the difference of reciprocal
costs is exactly the product of the two heights times the width decrease.
We apply this identity with one optimal placement. Its heights are at most
five, and a sufficiently small change in the knots at most doubles them.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Approx
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {a b c d : Knot} {P Q u v t w : List Knot} {η : ℝ}

/-- A count-preserving perturbation of one knot. -/
def close (η : ℝ) (a c : Knot) : Prop := a.2 = c.2 ∧ |c.1-a.1| ≤ η

private theorem formula (hn : 0 < n) (h : IsPartition X (u ++ a :: b :: v)) :
    binLoss ramp n a b = height n a b * ((b.2:ℝ)/n - (a.2:ℝ)/n) -
      2*((b.2:ℝ)/n - (a.2:ℝ)/n)*(a.1+b.1) := by
  obtain ⟨a0,ab,b1,_⟩ := step h
  rw [binLoss,integral_ramp a0 ab.le b1,← height_mul hn ab]
  ring

private theorem one_bin (hn : 0 < n) (h : IsOptimal ramp X (u ++ a :: b :: v))
    (hq : IsPartition X (t ++ c :: d :: w)) (hη : η ≤ 1/(20*(n:ℝ)))
    (ha : close η a c) (hb : close η b d) :
    binLoss ramp n c d - binLoss ramp n a b ≤
      (if a.2 < b.2 then (1:ℝ) else 0) * (104*η) := by
  obtain ⟨_,ab,_,cnt⟩ := step h.1
  obtain ⟨_,cd,_,cnt'⟩ := step hq
  rcases cnt.eq_or_lt with he | ho
  · have e := ha.1.symm.trans (he.trans hb.1)
    simp [binLoss,height_empty he,height_empty e,he.not_lt]
  have lb : 1/(n:ℝ) ≤ (b.2:ℝ)/n - (a.2:ℝ)/n := Scan.share_lb hn ho
  have hp : 0 ≤ (b.2:ℝ)/n - (a.2:ℝ)/n := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have hp1 : (b.2:ℝ)/n - (a.2:ℝ)/n ≤ 1 := by
    apply (sub_le_self _ (show 0 ≤ (a.2:ℝ)/n by positivity)).trans
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (h.1.count b (by simp)).2.trans (upto_le _ _)
  have m := height_mul hn ab
  have m' := height_mul hn cd
  rw [← ha.1,← hb.1] at m'
  have h5 := Scan.height_bound hn h
  have h0 := (height_pos hn ab ho).le
  have h0' := height_nonneg hn cd cnt'
  obtain ⟨a1,a2⟩ := abs_le.mp ha.2
  obtain ⟨b1,b2⟩ := abs_le.mp hb.2
  have w0 : 4*η ≤ b.1-a.1 := by
    have e : 1/(n:ℝ) = 20*(1/(20*(n:ℝ))) := by field_simp
    linarith [mul_le_mul_of_nonneg_right h5 (sub_pos.mpr ab).le]
  have h10 : height n c d ≤ 10 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr cd)
    linarith [mul_le_mul_of_nonneg_right h5 (sub_pos.mpr ab).le]
  let p := (b.2:ℝ)/n - (a.2:ℝ)/n
  have e : binLoss ramp n c d - binLoss ramp n a b =
      height n a b * height n c d * ((c.1-a.1)-(d.1-b.1)) +
      2*p * (-(c.1-a.1)-(d.1-b.1)) := by
    rw [formula hn hq,formula hn h.1,← ha.1,← hb.1]
    unfold p
    linear_combination height n a b * m' - height n c d * m
  have s0 := (abs_nonneg _).trans ha.2
  rw [e,ite_eq_left ho,one_mul]
  have A := mul_le_mul (show (c.1-a.1)-(d.1-b.1) ≤ 2*η by linarith)
    (mul_le_mul h5 h10 h0' (by norm_num)) (mul_nonneg h0 h0') (by positivity)
  have B := mul_le_mul (show -(c.1-a.1)-(d.1-b.1) ≤ 2*η by linarith)
    hp1 hp (by positivity)
  unfold p
  linarith only [A,B]

private theorem tail (hn : 0 < n) (h : IsOptimal ramp X (u ++ P))
    (hq : IsPartition X (t ++ Q)) (hη : η ≤ 1/(20*(n:ℝ)))
    (hc : List.Forall₂ (close η) P Q) :
    bins Q = bins P ∧ loss ramp n Q - loss ramp n P ≤ bins P * (104*η) := by
  induction P generalizing u t Q with
  | nil =>
    cases hc
    simp [bins,loss]
  | cons a P ih =>
    obtain ⟨c,Q,ha,hc1,rfl⟩ := List.forall₂_cons_left_iff.mp hc
    cases P with
    | nil =>
      cases hc1
      simp [bins,loss]
    | cons b P =>
      obtain ⟨d,Q,hb,hc2,rfl⟩ := List.forall₂_cons_left_iff.mp hc1
      obtain ⟨e,l⟩ := ih (u := u ++ [a]) (t := t ++ [c]) (by simpa using h)
        (by simpa using hq) (.cons hb hc2)
      constructor
      · rw [bins,bins, e,ha.1,hb.1]
      · rw [loss,loss,bins]
        simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
        linarith only [l,one_bin hn h hq hη ha hb]

/-- A bound for every feasible placement at the stated knot accuracy. -/
theorem loss_bound (hn : 0 < n) (h : IsOptimal ramp X P) (hq : IsPartition X Q)
    (hη : η ≤ 1/(20*(n:ℝ))) (h0 : 0 ≤ η) (hc : List.Forall₂ (close η) P Q) :
    bins Q = bins P ∧ 0 ≤ loss ramp n Q - loss ramp n P ∧
      loss ramp n Q - loss ramp n P ≤ 104*n*η := by
  obtain ⟨e,l⟩ := tail (u := []) (t := []) hn h hq hη hc
  refine ⟨e,sub_nonneg.mpr (h.2 Q hq),l.trans ?_⟩
  have hb : (bins P:ℝ) ≤ n := by exact_mod_cast h.1.bins_le
  linarith [mul_le_mul_of_nonneg_right hb h0]

def mesh (n b : ℕ) : ℝ := 4096*(n:ℝ)^2 * 2^b

/-- The mesh of the rational reconstruction gives better than the
requested precision, with no distance assumption between knots and data. -/
theorem certified (hn : 0 < n) (h : IsOptimal ramp X P) (hq : IsPartition X Q)
    (b : ℕ) (hc : List.Forall₂ (close (4*n/mesh n b)) P Q) :
    bins Q = bins P ∧ 0 ≤ loss ramp n Q - loss ramp n P ∧
      loss ramp n Q - loss ramp n P < 1/(2:ℝ)^b := by
  have hm : 0 < mesh n b := by unfold mesh; positivity
  have hη : 4*n/mesh n b ≤ 1/(20*(n:ℝ)) := by
    rw [div_le_div_iff₀ hm (by positivity)]
    unfold mesh
    nlinarith [mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b)) (sq_nonneg (n:ℝ))]
  obtain ⟨e,l,r⟩ := loss_bound hn h hq hη (by positivity) hc
  refine ⟨e,l,r.trans_lt ?_⟩
  unfold mesh
  field_simp
  norm_num

end LinearZero.Approx
