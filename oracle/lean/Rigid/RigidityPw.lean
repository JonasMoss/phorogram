module

public import Rigid.Interface

/-!
# Rigidity: functions given bin by bin

A list of knots from `p` to `q` is written as `p :: (w ++ [q])` with the inner knots `w`. `pw F q p w`
is the function that is `F l r` on the bin from `l` to `r`. A bin contains its left end, and the
last bin also its right end.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {F F' : Knot → Knot → ℝ → ℝ} {p q : Knot} {w : List Knot}

/-- The function that is `F l r` on the bin from `l` to `r`. -/
def pw (F : Knot → Knot → ℝ → ℝ) (q : Knot) : Knot → List Knot → ℝ → ℝ
  | p, [], x => F p q x
  | p, z :: w, x => if x < z.1 then F p z x else pw F q z w x

/-- `l` and `r` are the ends of a bin, and `v` are the knots after it. -/
def Bin (q p : Knot) (w : List Knot) (l r : Knot) (v : List Knot) : Prop :=
  ∃ u, p :: (w ++ [q]) = u ++ l :: r :: v

/-- The places increase. -/
def Ord (q p : Knot) (w : List Knot) : Prop := ∀ l r v, Bin q p w l r v → l.1 < r.1

theorem Bin.cons {z l r : Knot} {v : List Knot} (h : Bin q z w l r v) : Bin q p (z :: w) l r v := by
  obtain ⟨u, hu⟩ := h
  exact ⟨p :: u, by simp [hu]⟩

theorem bin_nil : Bin q p [] p q [] := ⟨[], rfl⟩

theorem bin_head (z : Knot) : Bin q p (z :: w) p z (w ++ [q]) := ⟨[], rfl⟩

theorem Ord.tail {z : Knot} (h : Ord q p (z :: w)) : Ord q z w := fun l r v hb => h l r v hb.cons

theorem Ord.lt (h : Ord q p w) : p.1 < q.1 := by
  induction w generalizing p with
  | nil => exact h _ _ _ bin_nil
  | cons z w ih => exact (h _ _ _ (bin_head z)).trans (ih h.tail)

theorem bin_nil_iff {l r : Knot} {v : List Knot} : Bin q p [] l r v ↔ l = p ∧ r = q ∧ v = [] := by
  constructor
  · rintro ⟨u, hu⟩
    rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp at hu; grind
    · simp at hu
    · simp at hu
  · rintro ⟨rfl, rfl, rfl⟩; exact bin_nil

theorem bin_cons_iff {z l r : Knot} {v : List Knot} :
    Bin q p (z :: w) l r v ↔ (l = p ∧ r = z ∧ v = w ++ [q]) ∨ Bin q z w l r v := by
  constructor
  · rintro ⟨u, hu⟩
    rcases u with _ | ⟨a, u⟩
    · simp at hu; exact .inl ⟨hu.1.symm, hu.2.1.symm, hu.2.2.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at hu
      exact .inr ⟨u, by simpa using hu.2⟩
  · rintro (⟨rfl, rfl, rfl⟩ | h)
    · exact bin_head _
    · exact h.cons

/-- A bin lies between the ends. -/
theorem Bin.mem {l r : Knot} {v : List Knot} (h : Bin q p w l r v) (ho : Ord q p w) :
    p.1 ≤ l.1 ∧ r.1 ≤ q.1 := by
  induction w generalizing p with
  | nil => obtain ⟨rfl, rfl, -⟩ := bin_nil_iff.1 h; exact ⟨le_rfl, le_rfl⟩
  | cons z w ih =>
    rcases bin_cons_iff.1 h with ⟨rfl, rfl, -⟩ | h'
    · exact ⟨le_rfl, ho.tail.lt.le⟩
    · have := ih h' ho.tail
      exact ⟨(ho _ _ _ (bin_head z)).le.trans this.1, this.2⟩

theorem Bin.eq {l r : Knot} {v : List Knot} (h : Bin q p w l r v) (ho : Ord q p w) {x : ℝ}
    (h1 : l.1 ≤ x) (h2 : x < r.1 ∨ v = []) : pw F q p w x = F l r x := by
  induction w generalizing p with
  | nil => obtain ⟨rfl, rfl, -⟩ := bin_nil_iff.1 h; rfl
  | cons z w ih =>
    rcases bin_cons_iff.1 h with ⟨rfl, rfl, rfl⟩ | h'
    · have : x < r.1 := by simpa using h2
      simp [pw, this]
    · have := (h'.mem ho.tail).1.trans h1
      simp only [pw, this.not_gt, ite_false]
      exact ih h' ho.tail

theorem exists_bin (ho : Ord q p w) {x : ℝ} (h1 : p.1 ≤ x) (h2 : x ≤ q.1) :
    ∃ l r v, Bin q p w l r v ∧ l.1 ≤ x ∧ x ≤ r.1 ∧ (x < r.1 ∨ v = []) := by
  induction w generalizing p with
  | nil => exact ⟨p, q, [], bin_nil, h1, h2, .inr rfl⟩
  | cons z w ih =>
    by_cases hx : x < z.1
    · exact ⟨p, z, _, bin_head z, h1, hx.le, .inl hx⟩
    · obtain ⟨l, r, v, h, h3⟩ := ih ho.tail (not_lt.1 hx)
      exact ⟨l, r, v, h.cons, h3⟩

theorem Bin.last {l r : Knot} (h : Bin q p w l r []) : r = q := by
  obtain ⟨u, hu⟩ := h
  have := congrArg (fun s => s.reverse.head?) hu
  simpa [eq_comm] using this

theorem exists_bin_lt (ho : Ord q p w) {x : ℝ} (h1 : p.1 ≤ x) (h2 : x < q.1) :
    ∃ l r v, Bin q p w l r v ∧ l.1 ≤ x ∧ x < r.1 := by
  obtain ⟨l, r, v, h, a, b, c⟩ := exists_bin ho h1 h2.le
  refine ⟨l, r, v, h, a, c.elim id ?_⟩
  rintro rfl
  rwa [h.last]

/-- The first two bins. -/
theorem exists_second (q p z : Knot) (w : List Knot) :
    ∃ r v, Bin q z w z r v ∧ Bin q p (z :: w) p z (r :: v) := by
  cases w with
  | nil => exact ⟨q, [], bin_nil, bin_head z⟩
  | cons y w => exact ⟨y, _, bin_head y, bin_head z⟩

theorem pw_mul (F : Knot → Knot → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    pw F q p w x * g x = pw (fun l r x => F l r x * g x) q p w x := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih => simp only [pw]; split_ifs <;> simp [ih]

/-- A function that is continuous on each bin and agrees at the inner knots is continuous. -/
theorem continuousOn_pw (ho : Ord q p w)
    (hc : ∀ l r v, Bin q p w l r v → ContinuousOn (F l r) (Icc l.1 r.1))
    (hk : ∀ l z r v, Bin q p w l z (r :: v) → F l z z.1 = F z r z.1) :
    ContinuousOn (pw F q p w) (Icc p.1 q.1) := by
  induction w generalizing p with
  | nil => exact hc _ _ _ bin_nil
  | cons z w ih =>
    have a := ho _ _ _ (bin_head z)
    have b := ho.tail.lt
    rw [← Icc_union_Icc_eq_Icc a.le b.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (hc _ _ _ (bin_head z)).congr fun x hx => ?_
      rcases hx.2.lt_or_eq with h | h
      · simp [pw, h]
      · obtain ⟨r, v, h1, h2⟩ := exists_second q p z w
        rw [h, hk _ _ _ _ h2, pw, ite_eq_right (lt_irrefl _)]
        exact h1.eq ho.tail le_rfl (.inl (ho.tail _ _ _ h1))
    · refine (ih ho.tail (fun l r v h => hc l r v h.cons) fun l z r v h => hk l z r v h.cons).congr
        fun x hx => ?_
      simp [pw, hx.1.not_gt]

theorem hasDeriv_pw (ho : Ord q p w) {x : ℝ} (hx : x ∈ Ico p.1 q.1)
    (hd : ∀ l r v, Bin q p w l r v → HasDerivWithinAt (F l r) (F' l r x) (Ioi x) x) :
    HasDerivWithinAt (pw F q p w) (pw F' q p w x) (Ioi x) x := by
  obtain ⟨l, r, v, h, h1, h2⟩ := exists_bin_lt ho hx.1 hx.2
  rw [h.eq ho h1 (.inl h2)]
  refine (hd l r v h).congr_of_eventuallyEq ?_ (h.eq ho h1 (.inl h2))
  filter_upwards [Ioo_mem_nhdsGT h2] with y hy
  exact h.eq ho (h1.trans hy.1.le) (.inl hy.2)

theorem integrable_pw (ho : Ord q p w)
    (hc : ∀ l r v, Bin q p w l r v → IntervalIntegrable (F l r) volume p.1 q.1) :
    IntervalIntegrable (pw F q p w) volume p.1 q.1 := by
  induction w generalizing p with
  | nil => exact hc _ _ _ bin_nil
  | cons z w ih =>
    have a := ho _ _ _ (bin_head z)
    have b := ho.tail.lt
    have hz : z.1 ∈ uIcc p.1 q.1 := by rw [uIcc_of_le (a.trans b).le]; exact ⟨a.le, b.le⟩
    refine IntervalIntegrable.trans (b := z.1) ?_ ?_
    · have := (hc _ _ _ (bin_head z)).mono_set (uIcc_subset_uIcc_left hz)
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le a.le] at this ⊢
      refine this.congr_fun (fun x hx => ?_) measurableSet_Ico
      simp [pw, hx.2]
    · have := ih ho.tail fun l r v h => (hc l r v h.cons).mono_set (uIcc_subset_uIcc_right hz)
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le b.le] at this ⊢
      refine this.congr_fun (fun x hx => ?_) measurableSet_Ico
      simp [pw, hx.1.not_gt]

/-! ## Variation -/

/-- The knot after the first one. -/
def nx (q : Knot) (w : List Knot) : Knot := w.headD q

/-- Sum of the jumps of the heights. -/
def var (n : ℕ) (q : Knot) : Knot → List Knot → ℝ
  | _, [] => 0
  | p, z :: w => |height n p z - height n z (nx q w)| + var n q z w

theorem bin_nx (q p : Knot) (w : List Knot) :
    Bin q p w p (nx q w) (w.tail ++ if w = [] then [] else [q]) := by
  cases w with
  | nil => exact bin_nil
  | cons z w => simpa [nx] using bin_head z

theorem var_nonneg (n : ℕ) (q p : Knot) (w : List Knot) : 0 ≤ var n q p w := by
  induction w generalizing p with
  | nil => exact le_rfl
  | cons z w ih => exact add_nonneg (abs_nonneg _) (ih z)

/-- The height as a function of the place. -/
def hgt (n : ℕ) (q p : Knot) (w : List Knot) : ℝ → ℝ := pw (fun l r _ => height n l r) q p w

theorem hgt_first (n : ℕ) (ho : Ord q p w) : hgt n q p w p.1 = height n p (nx q w) :=
  (bin_nx q p w).eq ho le_rfl (.inl (ho _ _ _ (bin_nx q p w)))

theorem hgt_near (n : ℕ) (ho : Ord q p w) {x : ℝ} (h1 : p.1 ≤ x) :
    |hgt n q p w x - hgt n q p w p.1| ≤ var n q p w := by
  induction w generalizing p with
  | nil => simp [hgt, pw, var]
  | cons z w ih =>
    have a := ho _ _ _ (bin_head z)
    have e : hgt n q p (z :: w) p.1 = height n p z := hgt_first n ho
    rw [e, var]
    by_cases hx : x < z.1
    · have : hgt n q p (z :: w) x = height n p z := by simp [hgt, pw, hx]
      rw [this, sub_self, abs_zero]
      exact add_nonneg (abs_nonneg _) (var_nonneg _ _ _ _)
    · have : hgt n q p (z :: w) x = hgt n q z w x := by simp [hgt, pw, hx]
      have h := ih ho.tail (not_lt.1 hx)
      rw [hgt_first n ho.tail] at h
      rw [this, abs_sub_comm (height n p z)]
      exact (abs_sub_le _ (height n z (nx q w)) _).trans (by linarith)

/-- Integration by parts against the heights. -/
theorem hgt_parts (n : ℕ) (ho : Ord q p w) {D D' : ℝ → ℝ} {C t : ℝ}
    (hD : ContinuousOn D (Icc p.1 q.1))
    (hd : ∀ x ∈ Ioo p.1 q.1, HasDerivWithinAt D (D' x) (Ioi x) x)
    (hi : IntervalIntegrable D' volume p.1 q.1) (hb : ∀ x ∈ Icc p.1 q.1, |D x| ≤ C)
    (ht : t ∈ Icc p.1 q.1) :
    |(∫ x in p.1..t, D' x * hgt n q p w x) -
      (D t * hgt n q p w t - D p.1 * hgt n q p w p.1)| ≤ C * var n q p w := by
  -- the integral on a piece of one bin
  have piece (H : ℝ) (a b : ℝ) (h1 : p.1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ q.1) (g : ℝ → ℝ)
      (hg : ∀ x ∈ Ico a b, g x = H) : ∫ x in a..b, D' x * g x = H * (D b - D a) := by
    have e : ∫ x in a..b, D' x * g x = ∫ x in a..b, D' x * H := by
      rw [intervalIntegral.integral_of_le h2, intervalIntegral.integral_of_le h2,
        ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [hg x hx]
    rw [e, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h2 (hD.mono (Icc_subset_Icc h1 h3))
        (fun x hx => hd x ⟨h1.trans_lt hx.1, hx.2.trans_le h3⟩)
        (hi.mono_set (by
          rw [uIcc_of_le h2, uIcc_of_le (h1.trans (h2.trans h3))]; exact Icc_subset_Icc h1 h3))]
    ring
  induction w generalizing p with
  | nil =>
    rw [piece (height n p q) p.1 t le_rfl ht.1 ht.2 (hgt n q p []) fun x _ => rfl]
    simp only [hgt, pw, var]
    rw [show height n p q * (D t - D p.1) - (D t * height n p q - D p.1 * height n p q) = 0 by ring]
    simp
  | cons z w ih =>
    have a := ho _ _ _ (bin_head z)
    have b := ho.tail.lt
    have e : hgt n q p (z :: w) p.1 = height n p z := hgt_first n ho
    have C0 : 0 ≤ C := (abs_nonneg _).trans (hb t ht)
    rw [e, var]
    by_cases hx : t < z.1
    · have e2 : hgt n q p (z :: w) t = height n p z := by simp [hgt, pw, hx]
      rw [e2, piece (height n p z) p.1 t le_rfl ht.1 ht.2 _ fun x hx' => by
        simp [hgt, pw, hx'.2.trans hx]]
      rw [show height n p z * (D t - D p.1) - (D t * height n p z - D p.1 * height n p z) = 0 by
        ring, abs_zero]
      exact mul_nonneg C0 (add_nonneg (abs_nonneg _) (var_nonneg _ _ _ _))
    · have hx := not_lt.1 hx
      have sub : Icc z.1 q.1 ⊆ Icc p.1 q.1 := Icc_subset_Icc_left a.le
      have hz : z.1 ∈ Icc p.1 q.1 := ⟨a.le, b.le⟩
      have e2 (x : ℝ) (h : z.1 ≤ x) : hgt n q p (z :: w) x = hgt n q z w x := by
        simp [hgt, pw, h.not_gt]
      have h := ih ho.tail (hD.mono sub) (fun x hx => hd x ⟨a.trans hx.1, hx.2⟩)
        (hi.mono_set (by rw [uIcc_of_le b.le, uIcc_of_le (a.trans b).le]; exact sub))
        (fun x hx => hb x (sub hx)) ⟨hx, ht.2⟩ fun H a' b' h1 => piece H a' b' (a.le.trans h1)
      have hii : IntervalIntegrable (fun x => D' x * hgt n q p (z :: w) x) volume p.1 q.1 := by
        have : (fun x => D' x * hgt n q p (z :: w) x) =
            pw (fun l r x => height n l r * D' x) q p (z :: w) := by
          ext x; rw [mul_comm]; exact pw_mul _ _ _
        rw [this]
        exact integrable_pw ho fun l r v _ => hi.const_mul _
      have hs : ∀ {a b : ℝ}, a ∈ Icc p.1 q.1 → b ∈ Icc p.1 q.1 →
          IntervalIntegrable (fun x => D' x * hgt n q p (z :: w) x) volume a b := fun ha hb =>
        hii.mono_set (by rw [uIcc_of_le (a.trans b).le]; exact uIcc_subset_Icc ha hb)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hs ⟨le_rfl, (a.trans b).le⟩ hz)
        (hs hz ht), piece (height n p z) p.1 z.1 le_rfl a.le b.le _ fun x hx' => by
        simp [hgt, pw, hx'.2], e2 t hx,
        intervalIntegral.integral_congr (g := fun x => D' x * hgt n q z w x) fun x hx' => by
          rw [uIcc_of_le hx] at hx'
          simp only [e2 x hx'.1]]
      rw [hgt_first n ho.tail] at h
      have h3 := mul_le_mul_of_nonneg_right (hb z.1 hz)
        (abs_nonneg (height n p z - height n z (nx q w)))
      rw [← abs_mul] at h3
      rw [show height n p z * (D z.1 - D p.1) + (∫ x in z.1..t, D' x * hgt n q z w x) -
          (D t * hgt n q z w t - D p.1 * height n p z) =
          D z.1 * (height n p z - height n z (nx q w)) + ((∫ x in z.1..t, D' x * hgt n q z w x) -
          (D t * hgt n q z w t - D z.1 * height n z (nx q w))) by ring]
      exact (abs_add_le _ _).trans (by linarith)

end Rigid
