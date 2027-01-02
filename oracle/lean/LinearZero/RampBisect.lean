module

public import LinearZero.RampApproxLoss

/-!
# Certified bisection for an anchored ramp run

Entries are ordered from the right and padded by zero shares. The
widths are pᵢ / √(z+cᵢ), where z is the squared height at the left.
Only the sum is tested. Monotonicity bounds every suffix error.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Approx
variable {n : ℕ}

structure Run (n : ℕ) where
  p : Fin n → ℝ
  c : Fin n → ℝ
  mass : ∀ i, 0 ≤ p i
  offset : ∀ i, 0 ≤ c i
  total : ∑ i, p i ≤ 1

namespace Run
variable (R : Run n) {x y l u z : ℝ}

def base (n : ℕ) : ℝ := 1 / (n:ℝ)^2

def exactWidth (x : ℝ) (i : Fin n) := R.p i / √(x + R.c i)

def len (x : ℝ) := ∑ i, R.exactWidth x i

def rounded (b : ℕ) (x : ℝ) (i : Fin n) :=
  (⌊mesh n b * R.exactWidth x i⌋₊ : ℝ) / mesh n b

theorem round_error (hn : 0 < n) (b : ℕ) (x : ℝ) (i : Fin n) :
    R.rounded b x i ≤ R.exactWidth x i ∧
    R.exactWidth x i - R.rounded b x i ≤ 1 / mesh n b := by
  have h : 0 < mesh n b := by unfold mesh; positivity
  have hp : 0 ≤ R.exactWidth x i := div_nonneg (R.mass i) (Real.sqrt_nonneg _)
  unfold rounded
  constructor
  · rw [div_le_iff₀ h,mul_comm (R.exactWidth x i)]
    exact Nat.floor_le (mul_nonneg h.le hp)
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ h]
    linarith [Nat.lt_floor_add_one (mesh n b * R.exactWidth x i)]

theorem lower (hn : 0 < n) (hx : base n ≤ x) (i : Fin n) :
    1 / (n:ℝ) ≤ √(x + R.c i) := by
  have h : 0 ≤ base n := by unfold base; positivity
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith [R.offset i]),div_pow,one_pow]
  exact hx.trans (le_add_of_nonneg_right (R.offset _))

theorem decreasing (hn : 0 < n) (hx : base n ≤ x) (h : x ≤ y) (i : Fin n) :
    R.exactWidth y i ≤ R.exactWidth x i :=
  div_le_div_of_nonneg_left (R.mass _) (lt_of_lt_of_le (by positivity) (R.lower hn hx i))
    (Real.sqrt_le_sqrt (by linarith))

theorem variation (hn : 0 < n) (hx : base n ≤ x) (h : x ≤ y) (i : Fin n) :
    R.exactWidth x i - R.exactWidth y i ≤ R.p i * ((n:ℝ)^3 * (y-x)) := by
  let a := √(x+R.c i)
  let d := √(y+R.c i)
  have ha : 1/(n:ℝ) ≤ a := R.lower hn hx i
  have hd : a ≤ d := Real.sqrt_le_sqrt (by linarith)
  have h0 : 0 < 1/(n:ℝ) := by positivity
  have a0 := h0.trans_le ha
  have d0 := a0.trans_le hd
  have bx : 0 ≤ base n := by unfold base; positivity
  have eq : (d-a)*(d+a) = y-x := by
    rw [mul_comm,← sq_sub_sq]
    unfold a d
    rw [Real.sq_sqrt (by linarith [R.offset i]), Real.sq_sqrt (by linarith [R.offset i])]
    ring
  have low : (1/(n:ℝ))^3 ≤ (d+a)*(a*d) := by
    rw [pow_succ',sq]
    exact mul_le_mul (by linarith) (mul_le_mul ha (ha.trans hd) h0.le a0.le)
      (by positivity) (by positivity)
  have inv : 1 ≤ (n:ℝ)^3*((d+a)*(a*d)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (n:ℝ)^3))
    field_simp
    exact le_rfl
  change R.p i / a - R.p i / d ≤ _
  rw [div_sub_div _ _ a0.ne' d0.ne', div_le_iff₀ (mul_pos a0 d0), ← eq]
  have e := mul_le_mul_of_nonneg_left inv (mul_nonneg (R.mass i) (sub_nonneg.mpr hd))
  linarith only [e]

theorem length_change (hn : 0 < n) (hx : base n ≤ x) (h : x ≤ y) :
    R.len x - R.len y ≤ (n:ℝ)^3 * (y-x) := by
  rw [len,len,← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (fun i _ => R.variation hn hx h i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg (by positivity) (sub_nonneg.mpr h)) R.total

theorem subtotal (hn : 0 < n) (hx : base n ≤ x) (h : x ≤ y) (S : Finset (Fin n)) :
    (∑ i ∈ S, R.exactWidth x i) - (∑ i ∈ S, R.exactWidth y i) ∈
      Set.Icc (0:ℝ) (R.len x - R.len y) := by
  rw [len,len,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  have pos (i : Fin n) := sub_nonneg.mpr (R.decreasing hn hx h i)
  exact ⟨Finset.sum_nonneg (fun i _ => pos i),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pos i)⟩

theorem rounding (hn : 0 < n) (b : ℕ) (x : ℝ) (S : Finset (Fin n)) :
    (∑ i ∈ S, R.exactWidth x i) - (∑ i ∈ S, R.rounded b x i) ∈
      Set.Icc (0:ℝ) (n / mesh n b) := by
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => sub_nonneg.mpr (R.round_error hn b x i).1,
    (Finset.sum_le_sum (fun i _ => (R.round_error hn b x i).2)).trans ?_⟩
  have h : (S.card:ℝ) ≤ n := by exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin _)
  simp only [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right h (by unfold mesh; positivity)

/-- The only test involving the desired length uses rounded widths.
A final midpoint evaluation is made at zero remaining halvings. -/
def bisect (b : ℕ) (L : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, l, u => (l+u)/2
  | k+1, l, u =>
    let x := (l+u)/2
    let t := ∑ i, R.rounded b x i
    if (u-l)*(n:ℝ)^3 ≤ 1/mesh n b then x
    else if L < t then bisect b L k x u
    else if t+n/mesh n b < L then bisect b L k l x
    else x

private theorem short (hn : 0 < n) (b : ℕ) (hl : base n ≤ l) (lz : l ≤ z) (zu : z ≤ u)
    (hx : l ≤ x) (hu : x ≤ u) (h : (u-l)*(n:ℝ)^3 ≤ 1/mesh n b) :
    |R.len x - R.len z| ≤ n/mesh n b := by
  have h1 : 1/(mesh n b) ≤ n/mesh n b :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) (by unfold mesh; positivity)
  have d := mul_le_mul_of_nonneg_left (show x-z ≤ u-l by linarith)
    (by positivity : 0 ≤ (n:ℝ)^3)
  have d' := mul_le_mul_of_nonneg_left (show z-x ≤ u-l by linarith)
    (by positivity : 0 ≤ (n:ℝ)^3)
  rcases le_total x z with e|e
  · have m : R.len z ≤ R.len x := Finset.sum_le_sum fun i _ => R.decreasing hn (hl.trans hx) e i
    rw [abs_of_nonneg (sub_nonneg.mpr m)]
    linarith [R.length_change hn (hl.trans hx) e]
  · have m : R.len x ≤ R.len z := Finset.sum_le_sum fun i _ => R.decreasing hn (hl.trans lz) e i
    rw [abs_of_nonpos (sub_nonpos.mpr m)]
    linarith [R.length_change hn (hl.trans lz) e]

theorem bracket (hn : 0 < n) (b k : ℕ) (hl : base n ≤ l) (lz : l ≤ z) (zu : z ≤ u)
    (fuel : (u-l)*(n:ℝ)^3 ≤ (2:ℝ)^k * (1/mesh n b)) :
    let x := R.bisect b (R.len z) k l u
    base n ≤ x ∧ |R.len x - R.len z| ≤ n/mesh n b := by
  induction k generalizing l u with
  | zero =>
    simp only [pow_zero,one_mul] at fuel
    simp only [bisect]
    exact ⟨by linarith, R.short hn b hl lz zu (by linarith) (by linarith) fuel⟩
  | succ k ih =>
    let x := (l+u)/2
    have lx : l ≤ x := by unfold x; linarith
    have xu : x ≤ u := by unfold x; linarith
    have hx := hl.trans lx
    have hr : R.len x - (∑ i, R.rounded b x i) ∈ Set.Icc (0:ℝ) (n/mesh n b) :=
      R.rounding hn b x Finset.univ
    rw [pow_succ (2:ℝ) k] at fuel
    simp only [bisect]
    split
    · next h => exact ⟨hx,R.short hn b hl lz zu lx xu h⟩
    split
    · next h =>
      have e : x ≤ z := by
        by_contra! h'
        have m : R.len x ≤ R.len z :=
          Finset.sum_le_sum fun i _ => R.decreasing hn (hl.trans lz) h'.le i
        unfold x at *
        linarith [hr.1]
      exact ih hx e zu (by linarith)
    split
    · next h =>
      have e : z ≤ x := by
        by_contra! h'
        have m : R.len z ≤ R.len x :=
          Finset.sum_le_sum fun i _ => R.decreasing hn hx h'.le i
        unfold x at *
        linarith [hr.2]
      exact ih hl lz e (by linarith)
    · exact ⟨hx, abs_le.mpr (by unfold x at *; constructor <;> linarith [hr.1,hr.2])⟩

def steps (n b : ℕ) := b + 17 + 5 * Nat.clog 2 n

theorem budget (hn : 0 < n) (b : ℕ) :
    (25-base n)*(n:ℝ)^3 ≤ (2:ℝ)^steps n b * (1/mesh n b) := by
  have hm : 0 < mesh n b := by unfold mesh; positivity
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hm]
  have h : (n:ℝ) ≤ (2:ℝ)^Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 5
  have h25 : 25-base n ≤ 25 := sub_le_self _ (by unfold base; positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h25
    (by positivity : 0 ≤ (n:ℝ)^3)) hm.le).trans ?_
  unfold mesh steps
  rw [pow_add,pow_add,mul_comm 5,pow_mul]
  calc
    _ = 2^b * 102400 * (n:ℝ)^5 := by ring
    _ ≤ _ := mul_le_mul (by gcongr; norm_num) h5 (by positivity) (by positivity)

/-- Every partial sum after bisection, including each reconstructed
knot before clipping. There is no separation condition on the root. -/
theorem reconstruct (hn : 0 < n) (b : ℕ) (hz : z ∈ Set.Icc (base n) 25)
    (S : Finset (Fin n)) :
    let x := R.bisect b (R.len z) (steps n b) (base n) 25
    |(∑ i ∈ S, R.rounded b x i) - (∑ i ∈ S, R.exactWidth z i)| ≤ 2*n/mesh n b := by
  intro x
  have h : base n ≤ x ∧ |R.len x - R.len z| ≤ n/mesh n b :=
    R.bracket hn b _ le_rfl hz.1 hz.2 (budget hn b)
  obtain ⟨hl,hu⟩ := abs_le.mp h.2
  obtain ⟨a,c⟩ := R.rounding hn b x S
  rw [mul_div_assoc]
  rcases le_total x z with he|he
  · obtain ⟨i,j⟩ := R.subtotal hn h.1 he S
    exact abs_le.mpr (by constructor <;> linarith)
  · obtain ⟨i,j⟩ := R.subtotal hn hz.1 he S
    exact abs_le.mpr (by constructor <;> linarith)

end Run
end LinearZero.Approx
