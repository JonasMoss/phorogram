module
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # Weighted transition estimates on a regular grid

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i), transitions.
The first bin has length a, the upper cutoff is x, and L is the number
of cells per natural unit. D is the nonnegative part of the subsidy
(the negative part of the price). The lattice spacing in height is t,
which may be zero. The single-bin probability bound is an input here.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


private theorem inv_root_sum (m : ℕ) :
    ∑ j ∈ range m, 1/√((j+1:ℕ):ℝ) ≤ 2*√(m:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have he : 1/√((m+1:ℕ):ℝ) ≤ 2*√((m+1:ℕ):ℝ) - 2*√(m:ℝ) := by
      rw [div_le_iff₀ (by positivity : 0 < √((m+1:ℕ):ℝ))]
      push_cast
      nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
        sq_sqrt (by positivity : (0:ℝ) ≤ (m:ℝ)+1),sq_nonneg (√((m:ℝ)+1)-√(m:ℝ))]
    linarith

private theorem reciprocal_sum {X : ℝ} (hX : 1 ≤ X) :
    ∑ j ∈ range ⌊X⌋₊, 1/((j+1:ℕ):ℝ) ≤ 1+log X := by
  simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_floor_le_one_add_log X hX

/-- A transition to a bin of length b has a density term proportional to
its allowed range of endpoint heights and a lattice term. -/
def transitionBound (C D t a b : ℝ) :=
  C * (b*((a+b)+√(D*(a+b)/(a*b)))+t) / √b

variable {L C D t a x : ℝ}

private theorem weighted_step {k : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (ha : 0 < a) (hax : a ≤ x) (hk : 0 < k) (hbx : k/L ≤ x) :
    transitionBound C D t a (k/L) / √(k/L) ≤
      C * (2*x + (2*√D*√(L*x)/√a)*(1/√k) + t*L*(1/k)) := by
  have hx := ha.trans_le hax
  have hb := div_pos hk hL
  have he : √(D*(a+k/L)/(a*(k/L))) ≤ 2*√D*√(L*x)/√a*(1/√k) := by
    have h : D*(a+k/L)/(a*(k/L)) ≤ D*(4*x)/(a*(k/L)) := by
      gcongr
      linarith
    refine (sqrt_le_sqrt h).trans_eq ?_
    rw [show D*(4*x)/(a*(k/L)) = 4*D*(L*x)/(a*k) by field_simp,
      Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 ≤ 4*D),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),Real.sqrt_mul ha.le,show √(4:ℝ) = 2 by norm_num]
    ring
  rw [transitionBound,← div_mul_eq_div_div,mul_self_sqrt hb.le]
  calc
    _ = C * ((a+k/L) + √(D*(a+k/L)/(a*(k/L))) + t*L*(1/k)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add (by linarith) he) _) hC


/-- Sum the weighted one-step bounds up to the cutoff x. This estimate
keeps the harmonic correction even when there is just one possible bin. -/
theorem weighted_transition_sum (hL : 0 < L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : 0 ≤ t) (ha : 0 < a) (hax : a ≤ x) (hX : 1 ≤ L*x) {P : ℕ → ℝ}
    (hP : ∀ j ∈ range ⌊L*x⌋₊, P (j+1) ≤ transitionBound C D t a (((j+1:ℕ):ℝ)/L)) :
    ∑ j ∈ range ⌊L*x⌋₊, P (j+1) / √(((j+1:ℕ):ℝ)/L) ≤
      C * (2*L*x^2 + 4*L*x*√D/√a + t*L*(1+log (L*x))) := by
  have hx := ha.trans_le hax
  let m := ⌊L*x⌋₊
  let q := 2*√D*√(L*x)/√a
  have hq : 0 ≤ q := by unfold q; positivity
  have hm : (m:ℝ) ≤ L*x := Nat.floor_le (by positivity)
  have h (j : ℕ) (hj : j ∈ range m) :
      P (j+1) / √(((j+1:ℕ):ℝ)/L) ≤
        C * (2*x + q*(1/√((j+1:ℕ):ℝ)) + t*L*(1/((j+1:ℕ):ℝ))) := by
    refine (div_le_div_of_nonneg_right (hP j hj) (sqrt_nonneg _)).trans ?_
    exact weighted_step hL hC hD ha hax (by positivity)
      ((div_le_iff₀' hL).mpr ((Nat.cast_le.mpr (mem_range.mp hj)).trans hm))
  refine (sum_le_sum h).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left
    (reciprocal_sum hX) (mul_nonneg ht hL.le))
  · exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2*x)).trans_eq (by ring)
  · have hr := (inv_root_sum m).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm) (by norm_num : (0:ℝ) ≤ 2))
    refine (mul_le_mul_of_nonneg_left hr hq).trans_eq ?_
    unfold q
    rw [show 2*√D*√(L*x)/√a*(2*√(L*x)) = 4*√D*(√(L*x))^2/√a by ring,
      sq_sqrt (by positivity)]
    ring

/-- Dividing by the first-bin weight gives a row bound independent of
the first length. This form can be iterated along a chain. -/
theorem weighted_transition_row (hL : 0 < L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : 0 ≤ t) (ha : 0 < a) (hax : a ≤ x) (hX : 1 ≤ L*x) {P : ℕ → ℝ}
    (hP : ∀ j ∈ range ⌊L*x⌋₊, P (j+1) ≤ transitionBound C D t a (((j+1:ℕ):ℝ)/L)) :
    ∑ j ∈ range ⌊L*x⌋₊, P (j+1) / √(((j+1:ℕ):ℝ)/L) ≤
      C * (2*L*x^2*√x + 4*L*x*√D + t*L*√x*(1+log (L*x))) / √a := by
  refine (weighted_transition_sum hL hC hD ht ha hax hX hP).trans ?_
  have h1 := sqrt_le_sqrt hax
  have h2 := Real.log_nonneg hX
  rw [le_div_iff₀ (sqrt_pos.mpr ha),mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [add_mul,add_mul,div_mul_cancel₀ _ (sqrt_pos.mpr ha).ne',
    mul_right_comm (t*L) (1+log (L*x))]
  gcongr

end OracleCount.GridCone
