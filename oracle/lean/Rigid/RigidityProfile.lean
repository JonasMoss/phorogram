module

public import Rigid.RigidityPw
public import Rigid.RigidityCore

/-!
# Rigidity: the functions of one list

`cum` is the curve of the counts, `gap` is `H G`. Together with the heights and `edge` they form a
`Profile`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {f f' : ℝ → ℝ} {p q l z r : Knot} {v w : List Knot} {T x : ℝ}

/-- The polygon through the points `(place, count / n)`. -/
def cum (n : ℕ) (q p : Knot) (w : List Knot) : ℝ → ℝ :=
  pw (fun l r x => (l.2 : ℝ) / n + height n l r * (x - l.1)) q p w

/-- `H ∫ (mean - f)` from the left end of the bin. -/
def gap (f : ℝ → ℝ) (n : ℕ) (q p : Knot) (w : List Knot) : ℝ → ℝ :=
  pw (fun l r x => height n l r * ∫ t in l.1..x, (mean f l r - f t)) q p w

theorem chord_end (h : l.1 < r.1) :
    (l.2 : ℝ) / n + height n l r * (r.1 - l.1) = r.2 / n := by
  have := (sub_pos.2 h).ne'
  unfold height
  rcases eq_or_ne (n : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp; ring

theorem gap_end (h : l.1 < r.1) (hf : IntervalIntegrable f volume l.1 r.1) :
    ∫ t in l.1..r.1, (mean f l r - f t) = 0 := by
  have := (sub_pos.2 h).ne'
  rw [intervalIntegral.integral_sub (by simp) hf, intervalIntegral.integral_const, smul_eq_mul, mean]
  field_simp
  ring

/-- A knot is the left end of a bin or the right end of the last bin. -/
theorem knot_cases (hz : z ∈ p :: (w ++ [q])) :
    (∃ r v, Bin q p w z r v) ∨ (z = q ∧ ∃ l, Bin q p w l z []) := by
  induction w generalizing p with
  | nil =>
    simp at hz
    rcases hz with rfl | rfl
    · exact .inl ⟨_, _, bin_nil⟩
    · exact .inr ⟨rfl, _, bin_nil⟩
  | cons y w ih =>
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inl ⟨_, _, bin_head y⟩
    · rcases ih (by simpa using hz) with ⟨r, v, h⟩ | ⟨h, l, h'⟩
      · exact .inl ⟨r, v, h.cons⟩
      · exact .inr ⟨h, l, h'.cons⟩

theorem Bin.left_mem (h : Bin q p w l r v) : l ∈ p :: (w ++ [q]) := by
  obtain ⟨u, hu⟩ := h; rw [hu]; simp

theorem Bin.right_mem (h : Bin q p w l r v) : r ∈ p :: (w ++ [q]) := by
  obtain ⟨u, hu⟩ := h; rw [hu]; simp

theorem knot_mem (ho : Ord q p w) (hz : z ∈ p :: (w ++ [q])) : z.1 ∈ Icc p.1 q.1 := by
  rcases knot_cases hz with ⟨r, v, h⟩ | ⟨-, l, h⟩
  · exact ⟨(h.mem ho).1, (ho _ _ _ h).le.trans (h.mem ho).2⟩
  · exact ⟨(h.mem ho).1.trans (ho _ _ _ h).le, (h.mem ho).2⟩

theorem cum_knot (ho : Ord q p w) (hz : z ∈ p :: (w ++ [q])) : cum n q p w z.1 = z.2 / n := by
  rcases knot_cases hz with ⟨r, v, h⟩ | ⟨-, l, h⟩
  · rw [cum, h.eq ho le_rfl (.inl (ho _ _ _ h))]; simp
  · rw [cum, h.eq ho (ho _ _ _ h).le (.inr rfl), chord_end (ho _ _ _ h)]

theorem gap_knot (ho : Ord q p w) (hf : ContinuousOn f (Icc p.1 q.1))
    (hz : z ∈ p :: (w ++ [q])) : gap f n q p w z.1 = 0 := by
  rcases knot_cases hz with ⟨r, v, h⟩ | ⟨-, l, h⟩
  · rw [gap, h.eq ho le_rfl (.inl (ho _ _ _ h))]; simp
  · have h1 := ho _ _ _ h
    rw [gap, h.eq ho h1.le (.inr rfl), gap_end h1, mul_zero]
    exact (hf.mono (by rw [uIcc_of_le h1.le]; exact Icc_subset_Icc (h.mem ho).1 (h.mem ho).2)
      ).intervalIntegrable

/-- On a closed bin the curve is a chord. -/
theorem cum_bin (ho : Ord q p w) (h : Bin q p w l r v) (h1 : l.1 ≤ x) (h2 : x ≤ r.1) :
    cum n q p w x = l.2 / n + height n l r * (x - l.1) := by
  rcases h2.lt_or_eq with h3 | rfl
  · exact h.eq ho h1 (.inl h3)
  · rw [cum_knot ho h.right_mem, chord_end (ho _ _ _ h)]

theorem cum_cont (ho : Ord q p w) : ContinuousOn (cum n q p w) (Icc p.1 q.1) :=
  continuousOn_pw ho (fun _ _ _ _ => by fun_prop) fun l z r v h => by
    rw [chord_end (ho _ _ _ h)]; simp

theorem cum_deriv (ho : Ord q p w) (hx : x ∈ Ico p.1 q.1) :
    HasDerivWithinAt (cum n q p w) (hgt n q p w x) (Ioi x) x :=
  hasDeriv_pw (F' := fun l r _ => height n l r) ho hx fun l r v _ => by
    simpa using ((((hasDerivAt_id x).sub_const l.1).const_mul (height n l r)).const_add
      ((l.2 : ℝ) / n)).hasDerivWithinAt

theorem hgt_mul (ho : Ord q p w) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume p.1 q.1) :
    IntervalIntegrable (fun x => g x * hgt n q p w x) volume p.1 q.1 := by
  have : (fun x => g x * hgt n q p w x) = pw (fun l r x => height n l r * g x) q p w := by
    ext x; rw [mul_comm]; exact pw_mul _ _ _
  rw [this]
  exact integrable_pw ho fun l r v _ => hg.const_mul _

theorem hgt_int (ho : Ord q p w) : IntervalIntegrable (hgt n q p w) volume p.1 q.1 :=
  integrable_pw ho fun _ _ _ _ => intervalIntegrable_const

/-- The mean of the heights is the height of the whole. -/
theorem hgt_integral (ho : Ord q p w) :
    ∫ x in p.1..q.1, hgt n q p w x = height n p q * (q.1 - p.1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ho.lt.le (cum_cont (n := n) ho)
    (fun x hx => cum_deriv ho ⟨hx.1.le, hx.2⟩) (hgt_int ho), cum_knot ho (by simp),
    cum_knot ho (by simp), ← chord_end (n := n) ho.lt]
  ring

theorem le_mean (ho : Ord q p w) {K : ℝ} (h : ∀ x ∈ Icc p.1 q.1, K ≤ hgt n q p w x) :
    K ≤ height n p q := by
  have := intervalIntegral.integral_mono_on ho.lt.le intervalIntegrable_const (hgt_int ho) h
  rw [hgt_integral ho, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  exact le_of_mul_le_mul_right this (sub_pos.2 ho.lt)

theorem mean_le (ho : Ord q p w) {K : ℝ} (h : ∀ x ∈ Icc p.1 q.1, hgt n q p w x ≤ K) :
    height n p q ≤ K := by
  have := intervalIntegral.integral_mono_on ho.lt.le (hgt_int ho) intervalIntegrable_const h
  rw [hgt_integral ho, intervalIntegral.integral_const, smul_eq_mul, mul_comm (q.1 - p.1)] at this
  exact le_of_mul_le_mul_right this (sub_pos.2 ho.lt)

theorem hgt_mean (ho : Ord q p w) (hT : var n q p w ≤ T) (hx : x ∈ Icc p.1 q.1) :
    |hgt n q p w x - height n p q| ≤ 2 * T := by
  have k (y : ℝ) (hy : y ∈ Icc p.1 q.1) := abs_le.1 ((hgt_near n ho hy.1).trans hT)
  have a := mean_le (n := n) ho (K := hgt n q p w p.1 + T) fun y hy => by linarith [(k y hy).2]
  have b := le_mean (n := n) ho (K := hgt n q p w p.1 - T) fun y hy => by linarith [(k y hy).1]
  rw [abs_le]
  constructor <;> linarith [(k x hx).1, (k x hx).2]

/-- One list without forces gives a profile. -/
theorem profile (ho : Ord q p w) (hT : var n q p w ≤ T) (hf : ContinuousOn f (Icc p.1 q.1))
    (hd : ∀ x ∈ Ioo p.1 q.1, HasDerivAt f (f' x) x)
    (hs : ∀ l z r v, Bin q p w l z (r :: v) → force f n l z r = 0) :
    Profile f' p.1 q.1 (height n p q) T (hgt n q p w) (cum n q p w) (pw (edge f n) q p w)
      (gap f n q p w) where
  contA := cum_cont ho
  contE := continuousOn_pw ho
    (fun l r v h => by
      have := hf.mono (Icc_subset_Icc (h.mem ho).1 (h.mem ho).2)
      unfold edge
      fun_prop)
    fun l z r v h => (sub_eq_zero.1 (hs l z r v h)).symm
  contU := by
    have sub {l r v} (h : Bin q p w l r v) : uIcc l.1 r.1 ⊆ Icc p.1 q.1 := by
      rw [uIcc_of_le (ho _ _ _ h).le]; exact Icc_subset_Icc (h.mem ho).1 (h.mem ho).2
    refine continuousOn_pw ho (fun l r v h => ?_) fun l z r v h => ?_
    · have := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (f := fun t => mean f l r - f t) (a := l.1) (b₁ := l.1) (b₂ := r.1)
        ((continuousOn_const.sub (hf.mono (sub h))).intervalIntegrable) left_mem_uIcc
      rw [uIcc_of_le (ho _ _ _ h).le] at this
      exact continuousOn_const.mul this
    · rw [gap_end (ho _ _ _ h) (hf.mono (sub h)).intervalIntegrable]; simp
  derA := fun x hx => cum_deriv ho ⟨hx.1.le, hx.2⟩
  derE := fun x hx => by
    obtain ⟨l, r, v, h, h1, h2⟩ := exists_bin_lt ho hx.1.le hx.2
    have := hasDeriv_pw (F := edge f n) (F' := fun l r x => 2 * height n l r * f' x) ho
      ⟨hx.1.le, hx.2⟩ fun l r v _ => by
        unfold edge
        exact (((hd x hx).const_mul (2 * height n l r)).const_add _).hasDerivWithinAt
    rw [h.eq ho h1 (.inl h2)] at this
    rwa [hgt, h.eq ho h1 (.inl h2)]
  derU := fun x hx => by
    obtain ⟨l, r, v, h, h1, h2⟩ := exists_bin_lt ho hx.1.le hx.2
    have := hasDeriv_pw (F := fun l r x => height n l r * ∫ t in l.1..x, (mean f l r - f t))
      (F' := fun l r x => height n l r * (mean f l r - f x)) ho
      ⟨hx.1.le, hx.2⟩ fun l r v h => by
        have hl : l.1 ∈ Icc p.1 q.1 := knot_mem ho h.left_mem
        have c1 : ContinuousOn (fun t => mean f l r - f t) (Icc p.1 q.1) :=
          continuousOn_const.sub hf
        exact ((intervalIntegral.integral_hasDerivAt_right
          (c1.mono (uIcc_subset_Icc hl ⟨hx.1.le, hx.2.le⟩)).intervalIntegrable
          ((c1.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (c1.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_mul _).hasDerivWithinAt
    refine this.congr_deriv ?_
    rw [hgt, h.eq ho h1 (.inl h2), h.eq ho h1 (.inl h2), h.eq ho h1 (.inl h2), edge]
    ring
  mul := fun g hg => hgt_mul ho hg
  near := fun x hx => hgt_mean ho hT hx
  parts := fun D D' C t h1 h2 h3 h4 h5 => (hgt_parts n ho h1 h2 h3 h4 h5).trans
    (mul_le_mul_of_nonneg_left hT ((abs_nonneg _).trans (h4 t h5)))
  startU := gap_knot ho hf (by simp)
  endU := gap_knot ho hf (by simp)

end Rigid
