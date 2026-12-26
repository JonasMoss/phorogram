module

public import LinearZero.RampApproxLoss
public import FreeCuts.Exists
public import LinearZero.RampCone

/-!
# Dyadic witnesses with the optimal occupied counts

Round each coordinate upward to the first grid point or observation, whichever
comes first. The grid has an exponential number of points in the precision.
The result here is an existence and output-size theorem, independent of how a
search algorithm locates the knots.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Approx
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {P Q : List Knot} {D : ℕ}

def counts (P : List Knot) := (P.map Prod.snd).filter (fun k => 0 < k)

def Trimmed (P : List Knot) := ∀ u a b v, P = u ++ a :: b :: v → a.2 = b.2 → a.1 = 0

/-- Drop redundant cuts in the leading empty interval. -/
theorem trim (hn : 0 < n) (h : IsOptimal ramp X P) :
    ∃ Q, IsOptimal ramp X Q ∧ counts Q = counts P ∧ bins Q = bins P ∧ Trimmed Q := by
  classical
  let ok (k : ℕ) := ∃ Q, IsOptimal ramp X Q ∧ counts Q = counts P ∧
    bins Q = bins P ∧ Q.length = k
  have ex : ∃ k, ok k := ⟨P.length,P,h,rfl,rfl,rfl⟩
  obtain ⟨Q,hq,hc,hb,hl⟩ := Nat.find_spec ex
  refine ⟨Q,hq,hc,hb,?_⟩
  rintro u a b v rfl he
  cases u using List.reverseRecOn with
  | nil =>
    have ha : a = (0,0) := by simpa using hq.1.first
    simp [ha]
  | append_singleton u c =>
    have hz : b.2 = 0 := by
      by_contra hne
      exact he.not_lt (occupied hn _ a b v hq (Nat.pos_of_ne_zero hne))
    have ho : IsOptimal ramp X (u ++ c :: a :: b :: v) := by simpa using hq
    have hca : c.2 = a.2 := by
      have le := (step ho.1).2.2.2
      omega
    have hcb := hca.trans he
    have hr := ho.1.remove
    have hopt : IsOptimal ramp X (u ++ c :: b :: v) := by
      apply ho.of_le hr
      rw [loss_insert, binLoss_empty he, binLoss_empty hca, binLoss_empty hcb]
      simp
    have hcount : counts (u ++ c :: b :: v) = counts P := by
      rw [← hc]
      simp [counts,hca,he,hz]
    have hbins : bins (u ++ c :: b :: v) = bins P := by
      rw [← hb,List.append_assoc,List.singleton_append]
      simpa [he.not_lt,hca.not_lt,hcb.not_lt] using (bins_insert u v c a b).symm
    have hmin := Nat.find_min' ex (m := (u ++ c :: b :: v).length)
      ⟨_,hopt,hcount,hbins,rfl⟩
    simp only [List.length_append,List.length_cons,List.length_nil] at hl hmin
    omega

/-- The grid denominator has at most `b + 12 + floor(log₂ n)` bits. -/
def denominator (n b : ℕ) := 2 ^ (11 + Nat.log 2 n + b)

theorem denominator_bounds (hn : 0 < n) (b : ℕ) :
    1024*(n:ℝ)*2^b ≤ denominator n b ∧ (denominator n b:ℝ) ≤ 2048*n*2^b := by
  have l : (n:ℝ) < 2 ^ (Nat.log 2 n).succ := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have u : (2:ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ] at l
  unfold denominator
  push_cast
  rw [pow_add,pow_add]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (by positivity) <;> linarith

def grid (D : ℕ) (x : ℝ) := (⌈x * D⌉₊:ℝ)/D

def anchors (X : Fin n → ℝ) (D : ℕ) (x : ℝ) :=
  insert (grid D x) ((Finset.univ.image X).filter (fun t => x ≤ t))

/-- Upward rounding, stopped at the next sample location. -/
def snap (X : Fin n → ℝ) (D : ℕ) (x : ℝ) :=
  (anchors X D x).min' ⟨grid D x, by simp [anchors]⟩

private theorem snap_cases (X : Fin n → ℝ) (D : ℕ) (x : ℝ) :
    snap X D x = grid D x ∨ (∃ i, X i = snap X D x) ∧ x ≤ snap X D x := by
  have h : snap X D x ∈ anchors X D x := Finset.min'_mem _ _
  simpa [anchors] using h

theorem snap_le (X : Fin n → ℝ) (D : ℕ) (x : ℝ) : snap X D x ≤ grid D x :=
  Finset.min'_le (anchors X D x) _ (by simp [anchors])

theorem le_snap (X : Fin n → ℝ) (hD : 0 < D) (x : ℝ) : x ≤ snap X D x := by
  rcases snap_cases X D x with e|h
  · rw [e,grid,le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  · exact h.2

theorem snap_lt (X : Fin n → ℝ) (hD : 0 < D) {x : ℝ} (hx : 0 ≤ x) :
    snap X D x < x + 1/(D:ℝ) := by
  apply (snap_le X D x).trans_lt
  rw [grid,div_lt_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact Nat.ceil_lt_add_one (by positivity)

theorem snap_count (X : Fin n → ℝ) (hD : 0 < D) (x : ℝ) :
    below X (snap X D x) ≤ below X x ∧ upto X x ≤ upto X (snap X D x) := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    simp at hi ⊢
    by_contra! hc
    exact hi.not_ge (Finset.min'_le (anchors X D x) (X i) (by simp [anchors,hc]))
  · apply Finset.card_le_card
    intro i hi
    simp at hi ⊢
    exact hi.trans (le_snap X hD x)

theorem snap_zero (X : Fin n → ℝ) (hD : 0 < D) : snap X D 0 = 0 :=
  le_antisymm (by simpa [grid] using snap_le X D 0) (le_snap X hD _)

theorem snap_one (X : Fin n → ℝ) (hD : 0 < D) : snap X D 1 = 1 :=
  le_antisymm (by simpa [grid,div_self (show (D:ℝ) ≠ 0 by positivity)] using snap_le X D 1)
    (le_snap X hD _)

def rounded (X : Fin n → ℝ) (D : ℕ) (a : Knot) : Knot := (snap X D a.1,a.2)

def OnGrid (X : Fin n → ℝ) (D : ℕ) (Q : List Knot) :=
  ∀ a ∈ Q, (∃ i, X i = a.1) ∨ ∃ k : ℕ, k ≤ D ∧ a.1 = (k:ℝ)/D

theorem onGrid (h : IsPartition X P) (D : ℕ) : OnGrid X D (P.map (rounded X D)) := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  rcases snap_cases X D a.1 with e|hc
  · refine Or.inr ⟨⌈a.1*D⌉₊,Nat.ceil_le.mpr ?_,e⟩
    exact mul_le_of_le_one_left (by positivity) (h.mem_Icc a ha).2
  · exact Or.inl hc.1


/-- Occupied bins cannot collapse. Any leading empty bin still begins at zero. -/
theorem rounded_partition (hn : 0 < n) (h : IsOptimal ramp X P) (ht : Trimmed P)
    (hD : 0 < D) (hbig : 5*n ≤ (D:ℝ)) : IsPartition X (P.map (rounded X D)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    refine chain_of P ?_
    intro u a b v e
    subst P
    obtain ⟨a0,ab,_,hc⟩ := step h.1
    refine ⟨?_,hc⟩
    change snap X D a.1 < snap X D b.1
    apply lt_of_lt_of_le _ (le_snap X hD b.1)
    rcases hc.eq_or_lt with he | ho
    · rw [ht u a b v rfl he,snap_zero X hD]
      exact a0.trans_lt ab
    apply (snap_lt X hD a0).trans_le
    have lb : 1/(n:ℝ) ≤ (b.2:ℝ)/n - (a.2:ℝ)/n := Scan.share_lb hn ho
    rw [← height_mul hn ab] at lb
    have st := lb.trans (mul_le_mul_of_nonneg_right (Scan.height_bound hn h) (sub_pos.mpr ab).le)
    rw [div_le_iff₀ (by positivity)] at st
    apply le_sub_iff_add_le'.mp
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hbig (sub_pos.mpr ab).le]
  · simp [List.head?_map,h.1.first,rounded,snap_zero X hD]
  · simp [List.getLast?_map,h.1.last,rounded,snap_one X hD]
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,r⟩ := h.1.count a ha
    obtain ⟨l',r'⟩ := snap_count X hD a.1
    exact ⟨l'.trans l, r.trans r'⟩

/-- Every optimum has a nearby grid placement with the same composition.
The cumulative counts omit all zeros, including any redundant leading knots. -/
theorem dyadic (hn : 0 < n) (h : IsOptimal ramp X P) (b : ℕ) :
    ∃ Q, IsPartition X Q ∧ OnGrid X (denominator n b) Q ∧
      counts Q = counts P ∧ bins Q = bins P ∧
      0 ≤ loss ramp n Q - loss ramp n P ∧ loss ramp n Q - loss ramp n P < 1/(2:ℝ)^b := by
  obtain ⟨R,hr,hc,hb,ht⟩ := trim hn h
  have he : loss ramp n R = loss ramp n P :=
    le_antisymm (hr.2 _ h.1) (h.2 _ hr.1)
  let D := denominator n b
  have hD : 0 < D := by unfold D denominator; positivity
  have l : 1024*(n:ℝ)*2^b ≤ D := (denominator_bounds hn b).1
  have hbig : 5*n ≤ (D:ℝ) := by
    have z : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) n)]
  have hq := rounded_partition hn hr ht hD hbig
  have acc : 1/(D:ℝ) ≤ 4*n/mesh n b := by
    unfold mesh
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) n)]
  have hm : List.Forall₂ (close (4*n/mesh n b)) R (R.map (rounded X D)) := by
    rw [List.forall₂_map_right_iff,List.forall₂_same]
    intro a ha
    refine ⟨rfl,?_⟩
    change |snap X D a.1 - a.1| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (le_snap X hD a.1))]
    linarith [snap_lt X hD (hr.1.mem_Icc a ha).1]
  obtain ⟨e,h0,h1⟩ := certified hn hr hq b hm
  rw [he] at h0 h1
  refine ⟨_,hq,onGrid hr.1 D,?_,e.trans hb,h0,h1⟩
  rw [← hc]
  unfold counts
  rw [List.map_map]
  rfl

theorem OnGrid.rational (hg : OnGrid X D Q) (hx : ∀ i, ∃ x : ℚ, (x:ℝ) = X i) :
    ∀ p ∈ Q, ∃ x : ℚ, (x:ℝ) = p.1 := by
  intro p hp
  rcases hg p hp with ⟨i,e⟩|⟨k,_,e⟩
  · rw [← e]
    exact hx i
  · refine ⟨(k:ℚ)/D, ?_⟩
    rw [e]
    push_cast
    rfl

private theorem rational_tail {u : List Knot} (hn : 0 < n) (h : IsPartition X (u ++ Q))
    (hr : ∀ p ∈ Q, ∃ x : ℚ, (x:ℝ) = p.1) :
    ∃ l : ℚ, (l:ℝ) = loss ramp n Q := by
  induction Q generalizing u with
  | nil => exact ⟨0,by simp [loss]⟩
  | cons a Q ih =>
    cases Q with
    | nil => exact ⟨0,by simp [loss]⟩
    | cons b Q =>
      obtain ⟨x,hx⟩ := hr a (by simp)
      obtain ⟨y,hy⟩ := hr b (by simp)
      obtain ⟨l,hL⟩ := ih (u := u ++ [a]) (by simpa using h)
        (fun p hp => hr p (List.mem_cons_of_mem a hp))
      obtain ⟨a0,ab,b1,_⟩ := step h
      let p : ℚ := (b.2:ℚ)/n - (a.2:ℚ)/n
      refine ⟨p^2/(y-x) - 2*p*(x+y) + l, ?_⟩
      rw [loss,Cone.bin_formula hn a0 ab b1]
      unfold p
      push_cast
      rw [hx,hy,hL]

/-- For rational samples, both the witness and its reduced cost are rational.
The reported cost is an upper bound less than `2⁻ᵇ` above the optimum. -/
theorem rational_witness (hn : 0 < n) (h : IsOptimal ramp X P)
    (hx : ∀ i, ∃ x : ℚ, (x:ℝ) = X i) (b : ℕ) :
    ∃ (Q : List Knot) (U : ℚ), IsPartition X Q ∧
      OnGrid X (denominator n b) Q ∧ (∀ p ∈ Q, ∃ x : ℚ, (x:ℝ) = p.1) ∧
      counts Q = counts P ∧ bins Q = bins P ∧ (U:ℝ) = loss ramp n Q ∧
      (U:ℝ) - 1/(2:ℝ)^b < loss ramp n P ∧ loss ramp n P ≤ U := by
  obtain ⟨Q,hq,hg,c,k,l,r⟩ := dyadic hn h b
  have hr := hg.rational hx
  obtain ⟨U,hU⟩ := rational_tail (u := []) hn hq hr
  exact ⟨Q,U,hq,hg,hr,c,k,hU,by linarith,by linarith⟩

end LinearZero.Approx
