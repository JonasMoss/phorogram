module

public import LinearZero.RampGapStart

/-!
# Comparing ramp levels along the ranks of the observations

Label each observation rank by the level of its occupied bin. A jump
of this sequence either vanishes, or is the force of a cut at the
corresponding cumulative count. If either jump is large, both placements
have the same observed cut. Thus, in the absence of separated slopes, the
difference of their rank sequences changes by at most `4a` per rank.

A single large force suffices to align the levels at one rank by exchanging
tails. If all forces are small, the first occupied bin supplies the bound.
-/

noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts Rigid GapMove

variable {n k : ℕ} {X : Fin n → ℝ} {P Q u v u' v' : List Knot}
  {p q r t z : Knot} {e a : ℝ}

/-- Level of the bin containing rank `k`, with ranks starting at one. -/
def rankLevel (n k : ℕ) : List Knot → ℝ
  | p :: q :: v => if k ≤ q.2 then level n p q else rankLevel n k (q :: v)
  | _ => 0

private theorem at_bin_aux (w : List Knot) (hp : IsPartition X (w ++ (u ++ p :: q :: v)))
    (hl : p.2 < k) (hr : k ≤ q.2) :
    rankLevel n k (u ++ p :: q :: v) = level n p q := by
  induction u generalizing w with
  | nil => simp [rankLevel,hr]
  | cons b u ih =>
    have h := ih (w ++ [b]) (by simpa using hp)
    cases u with
    | nil =>
      rw [List.singleton_append,rankLevel,ite_eq_right hl.not_ge]
      exact h
    | cons c u =>
      have chain := (List.pairwise_append.mp (Notch.pairwise hp)).2.1
      have htail : (c :: (u ++ p :: q :: v)).Pairwise Notch.Rel :=
        (List.pairwise_cons.mp chain).2
      have le : c.2 ≤ p.2 := ((List.pairwise_cons.mp htail).1 p (by simp)).2
      simp only [List.cons_append] at h ⊢
      rw [rankLevel,ite_eq_right (le.trans_lt hl).not_ge,h]

theorem rankLevel_at (hp : IsPartition X (u ++ p :: q :: v))
    (hl : p.2 < k) (hr : k ≤ q.2) :
    rankLevel n k (u ++ p :: q :: v) = level n p q :=
  at_bin_aux [] hp hl hr

private theorem has_bin_tail (hl : p.2 < k) (hr : k ≤ n)
    (he : (p :: v).getLast? = some (1,n)) :
    ∃ u x y w, p :: v = u ++ x :: y :: w ∧ x.2 < k ∧ k ≤ y.2 := by
  induction v generalizing p with
  | nil =>
    have eq : p = (1,n) := by simpa using he
    exact absurd ((show p.2 = n by rw [eq]) ▸ hl : n < k) hr.not_gt
  | cons q v ih =>
    rcases le_or_gt k q.2 with h|h
    · exact ⟨[],p,q,v,rfl,hl,h⟩
    obtain ⟨u,x,y,w,eq,hx,hy⟩ := ih h (by simpa using he)
    exact ⟨p :: u,x,y,w,by rw [eq];rfl,hx,hy⟩

private theorem has_bin (hp : IsPartition X P) (hl : 0 < k) (hr : k ≤ n) :
    ∃ u x y v, P = u ++ x :: y :: v ∧ x.2 < k ∧ k ≤ y.2 := by
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp hp.first
  exact has_bin_tail hl hr hp.last

private theorem position_unique (hp : IsPartition X (u ++ z :: v))
    (h : p ∈ u ++ z :: v) (he : p.1 = z.1) : p = z := by
  have hchain := (List.pairwise_append.mp (Notch.pairwise hp)).2
  rcases List.mem_append.mp h with hu|hw
  · exact False.elim ((hchain.2 p hu z (by simp)).1.ne he)
  rcases List.mem_cons.mp hw with h'|hv
  · exact h'
  exact False.elim (((List.pairwise_cons.mp hchain.1).1 p hv).1.ne he.symm)

private def Occupied (P : List Knot) : Prop :=
  ∀ w x y v, P = w ++ x :: y :: v → 0 < y.2 → x.2 < y.2

private def Best (X : Fin n → ℝ) (P : List Knot) : Prop :=
  ∀ S, IsPartition X S → composition S = composition P → loss ramp n P ≤ loss ramp n S

private theorem Best.fixed (h : Best X P) :
    ∀ S, IsPartition X S → S.map Prod.snd = P.map Prod.snd → loss ramp n P ≤ loss ramp n S :=
  fun S hs eq => h S hs (congrArg increments eq)

private theorem jump_at (hn : 0 < n)
    (hp : IsPartition X (u ++ p :: z :: q :: v)) (op : Occupied (u ++ p :: z :: q :: v))
    (hz : 0 < z.2) :
    rankLevel n (z.2+1) (u ++ p :: z :: q :: v) -
      rankLevel n z.2 (u ++ p :: z :: q :: v) = force ramp n p z q := by
  have part : IsPartition X ((u ++ [p]) ++ z :: q :: v) := by simpa using hp
  have hpz := op u p z (q :: v) rfl hz
  have hq := hz.trans_le (step part).2.2.2
  have hzq := op (u ++ [p]) z q v (by simp) hq
  have hr := rankLevel_at part (Nat.lt_succ_self _) hzq
  simp only [List.append_assoc,List.singleton_append] at hr
  rw [hr,rankLevel_at hp hpz le_rfl,jump hn hp]

/-- A large change between successive occupied ranks is a large observed force. -/
private theorem large_jump (hn : 0 < n) (hk : 0 < k) (hkn : k < n)
    (hp : Candidate X e P) (op : Occupied P) (ha : 0 < a)
    (hj : 2*a ≤ |rankLevel n (k+1) P - rankLevel n k P|) :
    ∃ i z, z ∈ P ∧ z.1 = X i ∧ z.2 = k ∧ 2*a ≤ |slope X i P| := by
  obtain ⟨u,x,y,w,rfl,hx,hy⟩ := has_bin hp.feasible hk hkn.le
  rcases hy.eq_or_lt with eq|lt
  · cases w with
    | nil =>
      have e : y = (1,n) := by simpa using hp.feasible.last
      exact False.elim (hkn.ne (eq.trans (by rw [e])))
    | cons z w =>
      subst k
      rw [jump_at hn hp.feasible op hk] at hj
      by_cases h : ∃ i, X i = y.1
      · obtain ⟨i,hi⟩ := h
        exact ⟨i,y,by simp,hi.symm,rfl,by rw [slope_at i hp.feasible hi];exact hj⟩
      rw [hp.stationary u x y z w rfl (not_exists.mp h),abs_zero] at hj
      linarith
  · rw [rankLevel_at hp.feasible (Nat.lt_succ_of_lt hx) lt,
      rankLevel_at hp.feasible hx hy,sub_self,abs_zero] at hj
    linarith

/-- The two competitors and all single exchanges at a common observed knot.
The common knot includes its cumulative count. -/
inductive SpliceFamily (X : Fin n → ℝ) (P Q : List Knot) : List Knot → Prop
  | left : SpliceFamily X P Q P
  | right : SpliceFamily X P Q Q
  | splice {u v w t : List Knot} {z : Knot}
      (hp : P = u ++ z :: v) (hq : Q = w ++ z :: t) (hit : ∃ i, X i = z.1) :
      SpliceFamily X P Q (u ++ z :: t)
  | reverse {u v w t : List Knot} {z : Knot}
      (hp : P = u ++ z :: v) (hq : Q = w ++ z :: t) (hit : ∃ i, X i = z.1) :
      SpliceFamily X P Q (w ++ z :: v)

theorem SpliceFamily.symm {R : List Knot} (h : SpliceFamily X P Q R) :
    SpliceFamily X Q P R := by
  cases h with
  | left => exact .right
  | right => exact .left
  | splice hp hq hit => exact .reverse hq hp hit
  | reverse hp hq hit => exact .splice hq hp hit

theorem SpliceFamily.candidate {R : List Knot} (h : SpliceFamily X P Q R)
    (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (he : 0 ≤ e) (hp : Candidate X e P)
    (hq : Candidate X e Q) : Candidate X (2*e) R := by
  cases h with
  | left => exact hp.weaken he
  | right => exact hq.weaken he
  | splice ep eq hit =>
    subst P Q
    exact hp.splice hn inj inside hq hit
  | reverse ep eq hit =>
    subst P Q
    exact hq.splice hn inj inside hp hit

/-- Separation among a specified pair and its single splices, without
quantifying over unrelated near-optimal placements. -/
def LocalSeparated (X : Fin n → ℝ) (a : ℝ) (P Q : List Knot) : Prop :=
  ∃ A B i, SpliceFamily X P Q A ∧ SpliceFamily X P Q B ∧ a ≤ slope X i B - slope X i A

theorem LocalSeparated.symm (h : LocalSeparated X a P Q) : LocalSeparated X a Q P := by
  obtain ⟨A,B,i,hA,hB,hsep⟩ := h
  exact ⟨A,B,i,hA.symm,hB.symm,hsep⟩

theorem LocalSeparated.mem_separated (h : LocalSeparated X a P Q)
    (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (he : 0 ≤ e) (hp : Candidate X e P)
    (hq : Candidate X e Q) : X ∈ separated n e a := by
  obtain ⟨A,B,i,hA,hB,hsep⟩ := h
  exact ⟨A,B,i,hA.candidate hn inside inj he hp hq,hB.candidate hn inside inj he hp hq,hsep⟩

private theorem close_slopes {A B : List Knot} (no : ¬ LocalSeparated X a P Q)
    (hA : SpliceFamily X P Q A) (hB : SpliceFamily X P Q B)
    (i : Fin n) : |slope X i B - slope X i A| < a := by
  rw [abs_lt]
  constructor
  · by_contra! h
    exact no ⟨B,A,i,hB,hA,by linarith⟩
  · exact lt_of_not_ge fun h => no ⟨A,B,i,hA,hB,h⟩

private def gap (n k : ℕ) (P Q : List Knot) := rankLevel n k P - rankLevel n k Q

private theorem paired_jump (hn : 0 < n) (hk : 0 < k) (hkn : k < n)
    (inj : Function.Injective X) (ha : 0 < a)
    (no : ¬ LocalSeparated X a P Q) (hp : Candidate X e P) (hq : Candidate X e Q)
    (bp : Best X P) (bq : Best X Q) (op : Occupied P) (oq : Occupied Q)
    (hj : 2*a ≤ |rankLevel n (k+1) P - rankLevel n k P|) :
    |gap n (k+1) P Q - gap n k P Q| < a := by
  obtain ⟨i,z,hz,hi,eq,mark⟩ := large_jump hn hk hkn hp op ha hj
  have close := close_slopes no .left .right i
  obtain ⟨y,u,p,q,v,u',r,t,v',hy,rfl,rfl⟩ :=
    marked_common inj hp.feasible hq.feasible bp.fixed bq.fixed i mark close
  have hzy : z = y := position_unique (u := u ++ [p]) (z := y) (v := q :: v)
    (by simpa using hp.feasible) (by simpa using hz) (hi.trans hy.symm)
  subst z k
  rw [slope_at i hq.feasible hy.symm,slope_at i hp.feasible hy.symm,
    ← jump_at hn hq.feasible oq hk,← jump_at hn hp.feasible op hk] at close
  unfold gap
  rw [abs_sub_comm]
  convert close using 2
  ring

/-- Large jumps in one placement are matched by the other placement.
For small jumps the triangle inequality is enough. -/
private theorem gap_step (hn : 0 < n) (hk : 0 < k) (hkn : k < n)
    (inj : Function.Injective X) (ha : 0 < a)
    (no : ¬ LocalSeparated X a P Q) (hp : Candidate X e P) (hq : Candidate X e Q)
    (bp : Best X P) (bq : Best X Q) (op : Occupied P) (oq : Occupied Q) :
    |gap n (k+1) P Q - gap n k P Q| ≤ 4*a := by
  rcases le_or_gt (2*a) |rankLevel n (k+1) P - rankLevel n k P| with h|h
  · exact (paired_jump hn hk hkn inj ha no hp hq bp bq op oq h).le.trans (by linarith)
  rcases le_or_gt (2*a) |rankLevel n (k+1) Q - rankLevel n k Q| with h'|h'
  · have hb := paired_jump hn hk hkn inj ha (fun h => no h.symm) hq hp bq bp oq op h'
    rw [abs_sub_comm]
    unfold gap at *
    have e : rankLevel n k P - rankLevel n k Q - (rankLevel n (k+1) P - rankLevel n (k+1) Q) =
        rankLevel n (k+1) Q - rankLevel n (k+1) P - (rankLevel n k Q - rankLevel n k P) := by ring
    rw [e]
    linarith
  unfold gap
  rw [abs_le]
  constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2,(abs_lt.mp h').1,(abs_lt.mp h').2]

private theorem occupied_right (hn : 0 < n) (hp : Candidate X e (u ++ p :: z :: q :: v))
    (op : Occupied (u ++ p :: z :: q :: v)) {i : Fin n}
    (hz : X i = z.1) (h : slope X i (u ++ p :: z :: q :: v) ≠ 0) : z.2 < q.2 := by
  by_cases pos : 0 < q.2
  · exact op (u ++ [p]) z q v (by simp) pos
  have h₁ := (step hp.feasible).2.2.2
  have h₂ : z.2 ≤ q.2 := (step (u := u ++ [p]) (a := z) (b := q) (v := v)
    (by simpa using hp.feasible)).2.2.2
  have p0 : p.2 = 0 := by omega
  have z0 : z.2 = 0 := by omega
  have q0 : q.2 = 0 := by omega
  rw [slope_at i hp.feasible hz,jump hn hp.feasible] at h
  simp [level,height_empty (p0.trans z0.symm),height_empty (z0.trans q0.symm),p0,z0,q0] at h

/-- A single marked cut anchors the level difference on the rank to its right.
This also covers a mark at count zero. -/
private theorem mark_bound (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a) (he : 0 ≤ e)
    (no : ¬ LocalSeparated X a P Q) (hp : Candidate X e P) (hq : Candidate X e Q)
    (bp : Best X P) (bq : Best X Q) (op : Occupied P) (oq : Occupied Q)
    (i : Fin n) (mark : 2*a ≤ |slope X i P|) :
    ∃ j, 0 < j ∧ j ≤ n ∧ |gap n j P Q| < a := by
  have close := close_slopes no .left .right i
  have ne : slope X i P ≠ 0 := by
    intro h
    rw [h,abs_zero] at mark
    linarith
  have ne' : slope X i Q ≠ 0 := by
    intro h
    rw [h,zero_sub,abs_neg] at close
    linarith
  obtain ⟨z,u,p,q,v,u',r,t,v',hz,rfl,rfl⟩ :=
    marked_common inj hp.feasible hq.feasible bp.fixed bq.fixed i mark close
  have hpz := occupied_right hn hp op hz.symm ne
  have hqz := occupied_right hn hq oq hz.symm ne'
  have hqn := (hp.feasible.count q (by simp)).2.trans (upto_le X _)
  refine ⟨z.2+1,Nat.succ_pos _,hpz.trans_le hqn,?_⟩
  have hm : SpliceFamily X (u ++ p :: z :: q :: v) (u' ++ r :: z :: t :: v')
      (u ++ p :: z :: t :: v') := by
    simpa using (SpliceFamily.splice (P := u ++ p :: z :: q :: v)
      (Q := u' ++ r :: z :: t :: v') (u := u ++ [p]) (w := u' ++ [r])
      (v := q :: v) (t := t :: v') (z := z) (by simp) (by simp) ⟨i,hz.symm⟩)
  have hmix := (hm.candidate hn inside inj he hp hq).feasible
  have hr := close_slopes no hm .left i
  rw [slope_at i hp.feasible hz.symm,slope_at i hmix hz.symm,
    jump hn hp.feasible,jump hn hmix,sub_sub_sub_cancel_right] at hr
  have e₁ := rankLevel_at (u := u ++ [p]) (p := z) (q := q) (v := v)
    (by simpa using hp.feasible) (Nat.lt_succ_self _) hpz
  have e₂ := rankLevel_at (u := u' ++ [r]) (p := z) (q := t) (v := v')
    (by simpa using hq.feasible) (Nat.lt_succ_self _) hqz
  simp only [List.append_assoc,List.singleton_append] at e₁ e₂
  rw [gap,e₁,e₂]
  exact hr

/-- With all slopes small, rank one follows a leading empty interval.
The first level equals the force at its left endpoint. -/
private theorem first_bound (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (ha : 0 < a) (hsmall : (n:ℝ)*(2*a) < (1/(2*(n:ℝ)))^2)
    (hp : Candidate X e P) (bp : Best X P) (op : Occupied P)
    (small : ∀ i, |slope X i P| < 2*a) : |rankLevel n 1 P| < 2*a := by
  obtain ⟨u,p,q,v,rfl,hp0,hq⟩ := has_bin hp.feasible Nat.zero_lt_one hn
  rw [rankLevel_at hp.feasible hp0 hq]
  cases u using List.reverseRecOn with
  | nil =>
    rw [List.nil_append] at *
    have full : ∀ w x y t, p :: q :: v = w ++ x :: y :: t → x.2 < y.2 := by
      intro w x y t eq
      apply op w x y t eq
      have hy : y ∈ q :: v := by
        cases w with
        | nil =>
          simp only [List.nil_append,List.cons.injEq] at eq
          rw [eq.2.1]
          simp
        | cons r w =>
          simp only [List.cons_append,List.cons.injEq] at eq
          rw [eq.2]
          simp
      rcases List.mem_cons.mp hy with rfl|h
      · exact hq
      have pw := (List.pairwise_cons.mp (Notch.pairwise hp.feasible)).2
      exact Nat.lt_of_lt_of_le hq ((List.pairwise_cons.mp pw).1 y h).2
    obtain ⟨i,hi⟩ := large_slope hn (fun j => (inside j).1) hp.feasible full bp
      (by positivity) hsmall
    exact False.elim (hi.not_ge (small i).le)
  | append_singleton u r =>
    rw [List.append_assoc,List.singleton_append] at *
    have hr := (step hp.feasible).2.2.2
    have rp : r.2 = p.2 := by omega
    have l0 : level n r p = 0 := by
      have h0 : p.2 = 0 := by omega
      simp [level,height_empty rp,rp,h0]
    have hforce : |force ramp n r p q| < 2*a := by
      by_cases hit : ∃ i, X i = p.1
      · obtain ⟨i,hi⟩ := hit
        rw [← slope_at i hp.feasible hi]
        exact small i
      rw [hp.stationary u r p q v rfl (not_exists.mp hit),abs_zero]
      positivity
    rw [jump hn hp.feasible,l0,sub_zero] at hforce
    exact hforce

private theorem anchor_bound (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a)
    (hsmall : (n:ℝ)*(2*a) < (1/(2*(n:ℝ)))^2) (he : 0 ≤ e)
    (no : ¬ LocalSeparated X a P Q) (hp : Candidate X e P) (hq : Candidate X e Q)
    (bp : Best X P) (bq : Best X Q) (op : Occupied P) (oq : Occupied Q) :
    ∃ j, 0 < j ∧ j ≤ n ∧ |gap n j P Q| ≤ 4*a := by
  by_cases mp : ∃ i, 2*a ≤ |slope X i P|
  · obtain ⟨i,mark⟩ := mp
    obtain ⟨j,hj,hjn,h⟩ := mark_bound hn inside inj ha he no hp hq bp bq op oq i mark
    exact ⟨j,hj,hjn,h.le.trans (by linarith)⟩
  by_cases mq : ∃ i, 2*a ≤ |slope X i Q|
  · obtain ⟨i,mark⟩ := mq
    obtain ⟨j,hj,hjn,h⟩ := mark_bound hn inside inj ha he (fun h => no h.symm) hq hp bq bp oq op i mark
    refine ⟨j,hj,hjn,?_⟩
    rw [gap,abs_sub_comm]
    exact h.le.trans (by linarith)
  push Not at mp mq
  have h₁ := first_bound hn inside ha hsmall hp bp op mp
  have h₂ := first_bound hn inside ha hsmall hq bq oq mq
  exact ⟨1,Nat.zero_lt_one,hn,
    (abs_sub _ _).trans (by linarith)⟩

private theorem propagate {f : ℕ → ℝ} (ha : 0 < a)
    (steps : ∀ j, 0 < j → j < n → |f (j+1) - f j| ≤ 4*a)
    (anchor : ∃ j, 0 < j ∧ j ≤ n ∧ |f j| ≤ 4*a)
    (hk : 0 < k) (hkn : k ≤ n) : |f k| ≤ 4*n*a := by
  have accum {i j : ℕ} (hi : 0 < i) (le : i ≤ j) (hj : j ≤ n) :
      |f j - f i| ≤ 4*((j:ℝ)-i)*a := by
    induction j, le using Nat.le_induction with
    | base => simp
    | succ j le ih =>
      have local_step := steps j (hi.trans_le le) hj
      rw [Nat.cast_succ]
      apply (abs_sub_le (f (j+1)) (f j) (f i)).trans
      linarith [ih (Nat.le_of_succ_le hj)]
  have far {i j : ℕ} (hi : 0 < i) (le : i ≤ j) (hj : j ≤ n) :
      |f j - f i| ≤ 4*((n:ℝ)-1)*a := by
    have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
    have h2 : (j:ℝ) ≤ n := by exact_mod_cast hj
    exact (accum hi le hj).trans
      (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  obtain ⟨j,hj,hjn,h⟩ := anchor
  have hkj : |f k - f j| ≤ 4*((n:ℝ)-1)*a := by
    rcases le_total j k with le|le
    · exact far hj le hkn
    rw [abs_sub_comm]
    exact far hk le hjn
  linarith [abs_sub_abs_le_abs_sub (f k) (f j)]

/-- Uniform level alignment for any pair of occupied bins containing
the same rank. The bin endpoints and even their counts may differ. -/
theorem rank_levels_close_local (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a)
    (hsmall : (n:ℝ)*(2*a) < (1/(2*(n:ℝ)))^2) (he : 0 ≤ e)
    (no : ¬ LocalSeparated X a P Q) (hp : Candidate X e P) (hq : Candidate X e Q)
    (bp : ∀ S, IsPartition X S → composition S = composition P → loss ramp n P ≤ loss ramp n S)
    (bq : ∀ S, IsPartition X S → composition S = composition Q → loss ramp n Q ≤ loss ramp n S)
    (op : ∀ w x y v, P = w ++ x :: y :: v → 0 < y.2 → x.2 < y.2)
    (oq : ∀ w x y v, Q = w ++ x :: y :: v → 0 < y.2 → x.2 < y.2)
    (hk : 0 < k) (hkn : k ≤ n) :
    |rankLevel n k P - rankLevel n k Q| ≤ 4*(n:ℝ)*a :=
  propagate (f := fun j => gap n j P Q) ha
    (fun _ hj hjn => gap_step hn hj hjn inj ha no hp hq bp bq op oq)
    (anchor_bound hn inside inj ha hsmall he no hp hq bp bq op oq) hk hkn

/-- In particular, compare the last occupied bins of two prefixes ending
at the same count. The slack here matches the subsequent split estimate. -/
theorem levels_close_local (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a)
    (hsmall : (n:ℝ)*(2*a) < (1/(2*(n:ℝ)))^2) (he : 0 ≤ e)
    (no : ¬ LocalSeparated X a (u ++ p :: q :: v) (u' ++ r :: t :: v'))
    (hp : Candidate X e (u ++ p :: q :: v)) (hq : Candidate X e (u' ++ r :: t :: v'))
    (bp : ∀ S, IsPartition X S → composition S = composition (u ++ p :: q :: v) →
      loss ramp n (u ++ p :: q :: v) ≤ loss ramp n S)
    (bq : ∀ S, IsPartition X S → composition S = composition (u' ++ r :: t :: v') →
      loss ramp n (u' ++ r :: t :: v') ≤ loss ramp n S)
    (op : ∀ w x y z, u ++ p :: q :: v = w ++ x :: y :: z → 0 < y.2 → x.2 < y.2)
    (oq : ∀ w x y z, u' ++ r :: t :: v' = w ++ x :: y :: z → 0 < y.2 → x.2 < y.2)
    (eq : q.2 = t.2) (hpos : 0 < q.2) : |level n p q - level n r t| ≤ 8*(n:ℝ)*a := by
  have hkn := (hp.feasible.count q (by simp)).2.trans (upto_le X _)
  have h := rank_levels_close_local hn inside inj ha hsmall he no hp hq bp bq op oq hpos hkn
  have rt := oq u' r t v' rfl (hpos.trans_eq eq)
  rw [rankLevel_at hp.feasible (op u p q v rfl hpos) le_rfl,
    rankLevel_at hq.feasible (rt.trans_eq eq.symm) eq.le] at h
  linarith [show 0 ≤ (n:ℝ)*a by positivity]

/-- Uniform alignment from nonseparation among all near-optimal candidates. -/
theorem rank_levels_close (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a)
    (hsmall : (n:ℝ)*(2*a) < (1/(2*(n:ℝ)))^2) (he : 0 ≤ e)
    (no : X ∉ separated n e a) (hp : Candidate X e P) (hq : Candidate X e Q)
    (bp : ∀ S, IsPartition X S → composition S = composition P → loss ramp n P ≤ loss ramp n S)
    (bq : ∀ S, IsPartition X S → composition S = composition Q → loss ramp n Q ≤ loss ramp n S)
    (op : ∀ w x y v, P = w ++ x :: y :: v → 0 < y.2 → x.2 < y.2)
    (oq : ∀ w x y v, Q = w ++ x :: y :: v → 0 < y.2 → x.2 < y.2)
    (hk : 0 < k) (hkn : k ≤ n) :
    |rankLevel n k P - rankLevel n k Q| ≤ 4*(n:ℝ)*a :=
  rank_levels_close_local hn inside inj ha hsmall he
    (fun h => no (h.mem_separated hn inside inj he hp hq)) hp hq bp bq op oq hk hkn

/-- Nonseparation among all candidates implies the common-count bound. -/
theorem levels_close (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (inj : Function.Injective X) (ha : 0 < a)
    (hsmall : (n:ℝ)*(2*a) < (1/(2*(n:ℝ)))^2) (he : 0 ≤ e)
    (no : X ∉ separated n e a)
    (hp : Candidate X e (u ++ p :: q :: v)) (hq : Candidate X e (u' ++ r :: t :: v'))
    (bp : ∀ S, IsPartition X S → composition S = composition (u ++ p :: q :: v) →
      loss ramp n (u ++ p :: q :: v) ≤ loss ramp n S)
    (bq : ∀ S, IsPartition X S → composition S = composition (u' ++ r :: t :: v') →
      loss ramp n (u' ++ r :: t :: v') ≤ loss ramp n S)
    (op : ∀ w x y z, u ++ p :: q :: v = w ++ x :: y :: z → 0 < y.2 → x.2 < y.2)
    (oq : ∀ w x y z, u' ++ r :: t :: v' = w ++ x :: y :: z → 0 < y.2 → x.2 < y.2)
    (eq : q.2 = t.2) (hpos : 0 < q.2) : |level n p q - level n r t| ≤ 8*(n:ℝ)*a :=
  levels_close_local hn inside inj ha hsmall he
    (fun h => no (h.mem_separated hn inside inj he hp hq)) hp hq bp bq op oq eq hpos

end LinearZero.GapIntegral
