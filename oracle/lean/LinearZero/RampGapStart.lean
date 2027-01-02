module

public import LinearZero.RampGapDecision
public import LinearZero.RampCone

/-!
# A uniform deficit for a ramp partition starting at zero

If every bin is occupied, the sum of the widths is one. At least one
width then exceeds or equals the corresponding increment of √(count/n).
This gives a quantitative negative level without differentiating a
midpoint quadrature error.
-/

noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts Rigid GapMove

variable {n : ℕ} {X : Fin n → ℝ} {P u v : List Knot} {p q r : Knot}

def level (n : ℕ) (p q : Knot) :=
  height n p q ^ 2 - 2 * ((p.2:ℝ)/n + (q.2:ℝ)/n)

theorem jump (hn : 0 < n) (hp : IsPartition X (u ++ p :: q :: r :: v)) :
    force ramp n p q r = level n q r - level n p q := by
  obtain ⟨p0,pq,q1,_⟩ := step hp
  obtain ⟨q0,qr,r1,_⟩ := step (u := u ++ [p]) (a := q) (b := r) (v := v) (by simpa using hp)
  rw [force,edge_left q0 qr r1,edge_right p0 pq q1,level,level]
  linear_combination -2 * height_mul hn pq - 2 * height_mul hn qr

private theorem shorter (hn : 0 < n) (hp : IsPartition X (u ++ p :: q :: v))
    (occ : p.2 < q.2) (h : -(1/(2*(n:ℝ)))^2 < level n p q) :
    √((p.2:ℝ)/n) - p.1 < √((q.2:ℝ)/n) - q.1 := by
  obtain ⟨_,pq,_,_⟩ := step hp
  let x := √((p.2:ℝ)/n)
  let y := √((q.2:ℝ)/n)
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have xx : x^2 = (p.2:ℝ)/n := Real.sq_sqrt (by positivity)
  have yy : y^2 = (q.2:ℝ)/n := Real.sq_sqrt (by positivity)
  have xy : x < y := Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  have yn := (hp.count q (by simp)).2.trans (upto_le X _)
  have y1 : y ≤ 1 := le_of_sq_le_sq (by
    rw [yy,one_pow,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast yn) zero_le_one
  have e : (y-x)*(y+x) = (q.2:ℝ)/n - (p.2:ℝ)/n := by
    rw [mul_comm, ← sq_sub_sq,xx,yy]
  have lb : 1/(2*(n:ℝ)) ≤ y-x := by
    have b : 1/(n:ℝ) ≤ (q.2:ℝ)/n - (p.2:ℝ)/n := Scan.share_lb hn occ
    have m : 1/(n:ℝ) = 2*(1/(2*(n:ℝ))) := by field_simp
    linarith [mul_le_mul_of_nonneg_left (show y+x ≤ 2 by linarith) (sub_pos.mpr xy).le]
  have hs : x+y < height n p q := by
    apply lt_of_pow_lt_pow_left₀ 2 (height_pos hn pq occ).le
    unfold level at h
    linarith [pow_le_pow_left₀ (by positivity) lb 2]
  have le := mul_lt_mul_of_pos_right hs (sub_pos.mpr pq)
  rw [height_mul hn pq,← e] at le
  rw [show x+y = y+x by ring, mul_comm (y+x)] at le
  change x - _ < y - _
  linarith [lt_of_mul_lt_mul_right le (by linarith : 0 ≤ y+x)]

theorem negative_level (hn : 0 < n) (hp : IsPartition X P)
    (occ : ∀ u p q v, P = u ++ p :: q :: v → p.2 < q.2) :
    ∃ u p q v, P = u ++ p :: q :: v ∧ level n p q ≤ -(1/(2*(n:ℝ)))^2 := by
  by_contra! h
  let d (p : Knot) := √((p.2:ℝ)/n) - p.1
  let : Trans (fun p q => d p < d q) (fun p q => d p < d q)
      (fun p q => d p < d q) := ⟨fun a b => lt_trans a b⟩
  have hc : P.IsChain (fun p q => d p < d q) := by
    refine chain_of _ fun u p q v e => shorter hn (u := u) (v := v) (e ▸ hp)
      (occ u p q v e) (h u p q v e)
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp hp.first
  have mem : ((1,n) : Knot) ∈ s := by
    have m := List.mem_of_getLast? hp.last
    simpa using m
  have lt := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hc)).1 _ mem
  simp [d,show (n:ℝ) ≠ 0 by positivity] at lt

/-- A fixed-composition minimum starting at zero cannot improve by
inserting a short empty interval before its first bin. -/
theorem first_nonneg (hn : 0 < n) (hx : ∀ i, 0 < X i)
    (hp : IsPartition X (p :: q :: v)) (occ : p.2 < q.2)
    (best : ∀ Q, IsPartition X Q → composition Q = composition (p :: q :: v) →
      loss ramp n (p :: q :: v) ≤ loss ramp n Q) : 0 ≤ level n p q := by
  have hz : p = (0,0) := by simpa using hp.first
  subst p
  obtain ⟨_,hw,h1,_⟩ := step (u := []) hp
  let m := (q.2:ℝ)/n
  have h0 : 0 < q.1 := hw
  have m0 : 0 < m := div_pos (by exact_mod_cast occ) (by positivity)
  have prod : height n (0,0) q * q.1 = m := by
    simpa [m] using height_mul hn hw
  by_contra! neg
  simp only [level,Nat.cast_zero,zero_div,zero_add] at neg
  have hh : m < 2*q.1*q.1 := by
    have lt := mul_lt_mul_of_pos_right neg (sq_pos_of_pos h0)
    apply lt_of_mul_lt_mul_left _ m0.le
    change m*m < m*(2*q.1*q.1)
    unfold m at *
    linarith only [lt,congrArg (fun x : ℝ => x^2) prod]
  let δ := (2*q.1*q.1-m)/(2*q.1)
  have hd : 0 < δ := div_pos (sub_pos.mpr hh) (by positivity)
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image X (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)
  obtain ⟨t,t0,ht⟩ := exists_between (lt_min hd (lt_min h0 (hx j)))
  obtain ⟨htd,htq,htj⟩ := (show t < δ ∧ t < q.1 ∧ t < X j by simpa [lt_min_iff] using ht)
  have hb : below X t = 0 := by
    simp only [below,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun k hk => (htj.trans_le (hj k hk)).not_gt
  have ins := IsPartition.insert (u := []) (z := (t,0)) hp t0 htq ⟨hb.le,Nat.zero_le _⟩
  have le := best _ ins (by simp [composition,increments])
  rw [loss_insert [] v (0,0) (t,0) q,binLoss_empty (p := (0,0)) (q := (t,0)) rfl,zero_add,
    Cone.bin_formula hn le_rfl hw h1,Cone.bin_formula (a := (t,0)) hn t0.le htq h1] at le
  simp only [List.nil_append,Nat.cast_zero,zero_div,sub_zero,zero_add] at le
  have small := (lt_div_iff₀ (by positivity : 0 < 2*q.1)).mp htd
  have improve : m^2 / (q.1-t) - m^2 / q.1 < 2*m*t := by
    rw [div_sub_div _ _ (sub_pos.mpr htq).ne' h0.ne',
      div_lt_iff₀ (mul_pos (sub_pos.mpr htq) h0)]
    linarith only [mul_lt_mul_of_pos_left small (mul_pos m0 t0)]
  unfold m at improve
  linarith

private theorem accumulate (hn : 0 < n) (hx : ∀ i, 0 < X i)
    (hp : IsPartition X P) (hc : StationaryOff X P)
    (occ : ∀ u p q v, P = u ++ p :: q :: v → p.2 < q.2)
    (best : ∀ Q, IsPartition X Q → composition Q = composition P →
      loss ramp n P ≤ loss ramp n Q)
    {δ : ℝ} (hd : 0 < δ) (small : ∀ i, |slope X i P| ≤ δ)
    (e : P = u ++ p :: q :: v) : -(p.2:ℝ)*δ ≤ level n p q := by
  induction u using List.reverseRecOn generalizing p q v with
  | nil =>
    rw [List.nil_append] at e
    subst P
    exact le_trans (by have : 0 ≤ (p.2:ℝ)*δ := by positivity
                       linarith) (first_nonneg hn hx hp (occ [] p q v rfl) best)
  | append_singleton u r ih =>
    rw [List.append_assoc,List.singleton_append] at e
    have prev := ih (p := r) (q := p) (v := q :: v) e
    have c : (r.2:ℝ)+1 ≤ p.2 := by exact_mod_cast occ u r p (q :: v) e
    have part : IsPartition X (u ++ r :: p :: q :: v) := e ▸ hp
    have l : -δ ≤ force ramp n r p q := by
      by_cases h : ∃ i, X i = p.1
      · obtain ⟨i,hi⟩ := h
        rw [← slope_at i part hi,← e]
        exact (abs_le.mp (small i)).1
      rw [hc u r p q v e (not_exists.mp h)]
      linarith
    rw [jump hn part] at l
    linarith [mul_le_mul_of_nonneg_right c hd.le]

/-- In the absence of a leading empty interval at a composition minimum,
one observation has a slope of magnitude greater than δ. -/
theorem large_slope (hn : 0 < n) (hx : ∀ i, 0 < X i)
    (hp : IsPartition X P)
    (occ : ∀ u p q v, P = u ++ p :: q :: v → p.2 < q.2)
    (best : ∀ Q, IsPartition X Q → composition Q = composition P →
      loss ramp n P ≤ loss ramp n Q)
    {δ : ℝ} (hd : 0 < δ) (bound : (n:ℝ)*δ < (1/(2*(n:ℝ)))^2) :
    ∃ i, δ < |slope X i P| := by
  by_contra! h
  obtain ⟨u,p,q,v,e,le⟩ := negative_level hn hp occ
  have hc := (candidate_of_fixed (e := loss ramp n P - value X) hn hp
    (fun Q hq eq => best Q hq (congrArg increments eq)) (by linarith)).stationary
  have lo := accumulate hn hx hp hc occ best hd h e
  have pn : (p.2:ℝ) ≤ n := by
    exact_mod_cast (hp.count p (by rw [e]; simp)).2.trans (upto_le X _)
  linarith [mul_le_mul_of_nonneg_right pn hd.le]

end LinearZero.GapIntegral
