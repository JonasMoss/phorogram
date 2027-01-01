import TameRate.Cells

/-! # A steady side of a point

`Steady f s p R k`: on one side of p, up to the distance R, we have k f ≤ |x-p| |f'| ≤ f. So f changes like a power
of the distance, with an exponent between k and 1 that may vary. The pole x^(-β) is steady at 0 with k = β.

Then f(x) |x-p| increases with the distance and f(x)/|x-p| decreases. So f changes by a factor of at most 2 when the
distance doubles, and the pieces between the distances x and 2x are good intervals with one constant (`Steady.good`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {n : ℕ} {s : Bool} {p R k a b m y z c d : ℝ}

/-- The point at the distance y from p, to the right for s = true. -/
def pt (s : Bool) (p y : ℝ) : ℝ := if s then p+y else p-y

/-- The left end of the interval between the distances a and b. -/
def lft (s : Bool) (p a b : ℝ) : ℝ := if s then p+a else p-b

/-- The right end of the interval between the distances a and b. -/
def rgt (s : Bool) (p a b : ℝ) : ℝ := if s then p+b else p-a

theorem rgt_sub_lft : rgt s p a b - lft s p a b = b-a := by cases s <;> simp [rgt, lft]

theorem pt_mem : pt s p y ∈ Ioo (lft s p a b) (rgt s p a b) ↔ y ∈ Ioo a b := by
  cases s
  · simp only [pt, lft, rgt, mem_Ioo, Bool.false_eq_true, ite_false]; constructor <;> rintro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  · simp [pt, lft, rgt]

theorem exists_pt {x : ℝ} (hx : x ∈ Ioo (lft s p a b) (rgt s p a b)) : ∃ y ∈ Ioo a b, x = pt s p y := by
  have h : x = pt s p (if s then x-p else p-x) := by cases s <;> simp [pt]
  exact ⟨_, pt_mem.mp (h ▸ hx), h⟩

theorem side_sub (h1 : a ≤ c) (h2 : d ≤ b) :
    Ioo (lft s p c d) (rgt s p c d) ⊆ Ioo (lft s p a b) (rgt s p a b) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := exists_pt hx
  exact pt_mem.mpr ⟨h1.trans_lt hy.1, hy.2.trans_le h2⟩

/-- f, as a function of the distance, has |f'| as the size of its slope. -/
theorem pt_deriv (h : DifferentiableAt ℝ f (pt s p y)) :
    ∃ D, HasDerivAt (fun y => f (pt s p y)) D y ∧ |D| = |deriv f (pt s p y)| := by
  cases s
  · refine ⟨-deriv f (pt false p y), ?_, abs_neg _⟩
    have h1 : HasDerivAt (fun y : ℝ => pt false p y) (-1) y := by
      simpa [pt] using (hasDerivAt_id y).const_sub p
    exact (HasDerivAt.comp (h₂ := f) y h.hasDerivAt h1).congr_deriv (by ring)
  · refine ⟨deriv f (pt true p y), ?_, rfl⟩
    have h1 : HasDerivAt (fun y : ℝ => pt true p y) 1 y := by simpa [pt] using (hasDerivAt_id y).const_add p
    exact (HasDerivAt.comp (h₂ := f) y h.hasDerivAt h1).congr_deriv (by ring)

/-- One side of p, on which |x-p| |f'| is between k f and f. -/
structure Steady (f : ℝ → ℝ) (s : Bool) (p R k : ℝ) : Prop where
  pos : 0 < R
  left : 0 ≤ lft s p 0 R
  right : rgt s p 0 R ≤ 1
  kpos : 0 < k
  kone : k ≤ 1
  mono : Mono f (Ioo (lft s p 0 R) (rgt s p 0 R))
  diff : ∀ y ∈ Ioo 0 R, DifferentiableAt ℝ f (pt s p y)
  fpos : ∀ y ∈ Ioo 0 R, 0 < f (pt s p y)
  slope : ∀ y ∈ Ioo 0 R, k * f (pt s p y) ≤ y*|deriv f (pt s p y)| ∧ y*|deriv f (pt s p y)| ≤ f (pt s p y)

namespace Steady

theorem up (h : Steady f s p R k) : MonotoneOn (fun y => y * f (pt s p y)) (Ioo 0 R) := by
  have hd (y) (hy : y ∈ Ioo 0 R) := pt_deriv (h.diff y hy)
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨D, h1, -⟩ := hd y hy
    exact ((hasDerivAt_id y).mul h1).continuousAt.continuousWithinAt
  · obtain ⟨D, h1, -⟩ := hd y (interior_subset hy)
    exact ((hasDerivAt_id y).mul h1).differentiableAt.differentiableWithinAt
  · have hy := interior_subset hy
    obtain ⟨D, h1, h2⟩ := hd y hy
    have e : deriv (fun y => y * f (pt s p y)) y = 1 * f (pt s p y) + y*D := ((hasDerivAt_id y).mul h1).deriv
    have h3 := (h.slope y hy).2
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le D) hy.1.le
    rw [h2] at h4
    rw [e]; linarith

theorem down (h : Steady f s p R k) : AntitoneOn (fun y => f (pt s p y) / y) (Ioo 0 R) := by
  have hd (y) (hy : y ∈ Ioo 0 R) := pt_deriv (h.diff y hy)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨D, h1, -⟩ := hd y hy
    exact (h1.div (hasDerivAt_id y) hy.1.ne').continuousAt.continuousWithinAt
  · obtain ⟨D, h1, -⟩ := hd y (interior_subset hy)
    exact (h1.div (hasDerivAt_id y) (interior_subset hy).1.ne').differentiableAt.differentiableWithinAt
  · have hy := interior_subset hy
    obtain ⟨D, h1, h2⟩ := hd y hy
    have e : deriv (fun y => f (pt s p y) / y) y = (D*y - f (pt s p y)*1)/y^2 :=
      (h1.div (hasDerivAt_id y) hy.1.ne').deriv
    have h3 := (h.slope y hy).2
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self D) hy.1.le
    rw [h2] at h4
    rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- If the distance at most doubles, f changes by a factor of at most 2. -/
theorem double (h : Steady f s p R k) (hy : 0 < y) (hyz : y ≤ z) (hz : z < R) (h2 : z ≤ 2*y) :
    f (pt s p y) ≤ 2*f (pt s p z) ∧ f (pt s p z) ≤ 2*f (pt s p y) := by
  have my : y ∈ Ioo 0 R := ⟨hy, hyz.trans_lt hz⟩
  have mz : z ∈ Ioo 0 R := ⟨hy.trans_le hyz, hz⟩
  have h3 := h.up my mz hyz
  have h4 := h.down my mz hyz
  have p1 := h.fpos y my
  have p2 := h.fpos z mz
  simp only at h3 h4
  rw [div_le_div_iff₀ mz.1 hy] at h4
  constructor
  · by_contra! hc
    nlinarith
  · by_contra! hc
    nlinarith

/-- **The pieces are good intervals.** -/
theorem good (h : Steady f s p R k) (ha : 0 < a) (haR : 2*a < R) :
    Good f (4/k) (f (pt s p (2*a))/2) (lft s p a (2*a)) (rgt s p a (2*a)) := by
  have hk := h.kpos
  have h1k := h.kone
  have hP := h.fpos (2*a) ⟨by linarith, haR⟩
  have hk4 : 4 ≤ 4/k := by rw [le_div_iff₀ hk]; linarith
  have hsub : Ioo (lft s p a (2*a)) (rgt s p a (2*a)) ⊆ Ioo (lft s p 0 R) (rgt s p 0 R) := side_sub ha.le haR.le
  have hlt : lft s p a (2*a) < rgt s p a (2*a) := by rw [← sub_pos, rgt_sub_lft]; linarith
  have e : rgt s p a (2*a) - lft s p a (2*a) = a := by rw [rgt_sub_lft]; ring
  refine ⟨h.left.trans ?_, hlt, le_trans ?_ h.right, by positivity, by linarith,
    h.mono.imp (·.mono hsub) (·.mono hsub), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · cases s <;> simp [lft] <;> linarith
  · cases s <;> simp [rgt] <;> linarith
  all_goals
    obtain ⟨y, hy, rfl⟩ := exists_pt hx
    have my : y ∈ Ioo 0 R := ⟨ha.trans hy.1, hy.2.trans haR⟩
  · exact h.diff y my
  · obtain ⟨h1, h2⟩ := h.double my.1 hy.2.le haR (by linarith [hy.1])
    refine ⟨by linarith, h1.trans ?_⟩
    have := mul_le_mul_of_nonneg_right hk4 (by positivity : 0 ≤ f (pt s p (2*a))/2)
    linarith
  · obtain ⟨h1, h2⟩ := h.double my.1 hy.2.le haR (by linarith [hy.1])
    obtain ⟨d1, d2⟩ := h.slope y my
    have hd := abs_nonneg (deriv f (pt s p y))
    have h3 := mul_le_mul_of_nonneg_right hy.1.le hd
    have h4 := mul_le_mul_of_nonneg_right hy.2.le hd
    rw [e]
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      have := mul_le_mul_of_nonneg_left h2 hk.le
      linarith
    · have := mul_le_mul_of_nonneg_right hk4 (by positivity : 0 ≤ f (pt s p (2*a))/2)
      linarith

end Steady
end OracleCount.TameRate
