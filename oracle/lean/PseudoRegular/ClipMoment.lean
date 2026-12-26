module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

/-! A finite tail sum bounds an exponential moment up to the clipping level. -/
open MeasureTheory ProbabilityTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Ω → ℝ} {T : ℝ}

private theorem series_bound (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 * exp (-(i:ℝ)) * exp (((i:ℝ)+1)/2) ≤ 12 := by
  have h (i : ℕ) : 2 * exp (-(i:ℝ)) * exp (((i:ℝ)+1)/2) ≤
      12 * exp (-(i:ℝ)/2) - 12 * exp (-((i+1:ℕ):ℝ)/2) := by
    rw [mul_assoc,← exp_add]
    push_cast
    rw [show -(i:ℝ)+((i:ℝ)+1)/2 = -(i:ℝ)/2+1/2 by ring,exp_add,
      show -((i:ℝ)+1)/2 = -(i:ℝ)/2+ -(1/2) by ring,exp_add]
    have ha : exp (1/2) ≤ 2 := by
      have := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
      norm_num at this
      linarith
    have hb : exp (-(1/2)) ≤ 2/3 := by
      rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (1/2)]
    linarith [mul_le_mul_of_nonneg_left ha (exp_pos (-(i:ℝ)/2)).le,
      mul_le_mul_of_nonneg_left hb (exp_pos (-(i:ℝ)/2)).le]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_range_sub' (fun i => 12 * exp (-(i:ℝ)/2))]
  simp; positivity

theorem clipped_exp (hm : Measurable U) (hu : ∀ w, 0 ≤ U w) (ht : 0 ≤ T)
    (hp : ∀ x : ℝ, 0 < x → x ≤ T → P.real {w | x ≤ U w} ≤ 2 * exp (-x)) :
    Integrable (fun w => exp (min (U w) T / 2)) P ∧
    (∫ w, exp (min (U w) T / 2) ∂P) ≤ 12 := by
  let A (i : ℕ) := {w | (i:ℝ) ≤ U w}
  let F (i : ℕ) := (A i).indicator (fun _ => exp (((i:ℝ)+1)/2))
  let s := Finset.range (⌊T⌋₊+1)
  have ha (i) : MeasurableSet (A i) := measurableSet_le measurable_const hm
  have hf (i) (_ : i ∈ s) : Integrable (F i) P := (integrable_const _).indicator (ha i)
  have hi : Integrable (fun w => ∑ i ∈ s, F i w) P := integrable_finsetSum _ hf
  have hb (w) : exp (min (U w) T / 2) ≤ ∑ i ∈ s, F i w := by
    let y := min (U w) T
    have hy : 0 ≤ y := le_min (hu w) ht
    have hx : ⌊y⌋₊ ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (min_le_right _ _)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => F i w)
      (fun i _ => indicator_nonneg (fun _ _ => (exp_pos _).le) _) hx)
    unfold F
    rw [indicator_of_mem (show w ∈ A ⌊y⌋₊ from (Nat.floor_le hy).trans (min_le_left _ _))]
    exact exp_monotone (div_le_div_of_nonneg_right (Nat.lt_floor_add_one y).le (by norm_num))
  have hg := hi.mono' (f := fun w => exp (min (U w) T / 2)) (by fun_prop)
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hb w)
  refine ⟨hg,(integral_mono hg hi hb).trans ?_⟩
  rw [integral_finsetSum _ hf]
  refine le_trans (Finset.sum_le_sum ?_) (series_bound (⌊T⌋₊+1))
  intro i hi'
  unfold F
  rw [integral_indicator_const _ (ha i),smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  by_cases hz : i = 0
  · subst i
    have h := measureReal_mono (μ := P) (subset_univ (A 0))
    simp only [probReal_univ,Nat.cast_zero,neg_zero,exp_zero,mul_one] at h ⊢
    linarith
  exact hp i (by positivity) ((Nat.cast_le.mpr
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))).trans (Nat.floor_le ht))


private theorem exp_remainder (z : ℝ) : exp z ≤ 1 + z + z^2 * exp |z| := by
  have he : 1 ≤ exp |z| := one_le_exp (abs_nonneg _)
  by_cases hz : |z| ≤ 1
  · linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hz)).2,
      le_mul_of_one_le_right (sq_nonneg z) he]
  have hsq : 1 ≤ z^2 := by nlinarith [sq_abs z]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]
    linarith [le_mul_of_one_le_left (exp_pos z).le hsq]
  · have h1 : z ≤ -1 := by rw [abs_of_nonpos h] at hz; linarith
    nlinarith [exp_le_one_iff.mpr h,le_mul_of_one_le_right (sq_nonneg z) he]

private theorem clip_quad {t u : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ T)
    (hs : |t| ≤ 1/4) (hl : 1 ≤ |t| * T) :
    exp (t * min u T) ≤ 1 + t*u + t^2 * (u^2 + 32 * exp (min u T / 2)) := by
  let y := min u T
  have hy : 0 ≤ y := le_min hu ht
  have h1 : t*y ≤ t*u + t^2*u^2 := by
    unfold y
    rcases le_total u T with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]
    rcases le_total 0 t with h' | h'
    · exact (mul_le_mul_of_nonneg_left h h').trans (le_add_of_nonneg_right (by positivity))
    rw [abs_of_nonpos h'] at hl
    have hw : 1 ≤ -(t*u) := by nlinarith [mul_le_mul_of_nonpos_left h h']
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' ht,sq_nonneg (t*u+1)]
  have h2 : y^2 * exp |t*y| ≤ 32 * exp (y/2) := by
    have ha := pow_div_factorial_le_exp (y/4) (by positivity) 2
    norm_num [Nat.factorial] at ha
    have hb : exp |t*y| ≤ exp (y/4) := by
      rw [abs_mul,abs_of_nonneg hy,exp_le_exp]
      nlinarith
    calc
      _ ≤ 32 * exp (y/4) * exp (y/4) :=
        mul_le_mul (by linarith) hb (exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc,← exp_add]; ring_nf
  have h3 := exp_remainder (t*y)
  rw [mul_pow] at h3
  unfold y at *
  linarith only [h1,h3,mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

structure LightSquare (P : Measure Ω) (U : Ω → ℝ) (T : ℝ) : Prop where
  meas : Measurable U
  nn : ∀ w, 0 ≤ U w
  int : Integrable U P
  int2 : Integrable (fun w => U w ^ 2) P
  second : (∫ w, U w ^ 2 ∂P) ≤ 1
  tail : ∀ x : ℝ, 0 < x → x ≤ T → P.real {w | x ≤ U w} ≤ 2 * exp (-x)

theorem LightSquare.mgf (h : LightSquare P U T) {t : ℝ} (ht : 0 ≤ T)
    (hs : |t| ≤ 1/4) (hl : 1 ≤ |t| * T) :
    (∫ w, exp (t * min (U w) T) ∂P) ≤ exp (t * (∫ w, U w ∂P) + 385*t^2) := by
  obtain ⟨hi,hb⟩ := clipped_exp h.meas h.nn ht h.tail
  have h₁ := (integrable_const (1:ℝ)).add (h.int.const_mul t)
  have h₂ := h.int2.add (hi.const_mul 32)
  have h₃ := h₁.add (h₂.const_mul (t^2))
  have hm := h.meas
  have hp := fun w => clip_quad (h.nn w) ht hs hl
  have h₄ := h₃.mono' (f := fun w => exp (t * min (U w) T)) (by fun_prop)
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hp w)
  refine (integral_mono h₄ h₃ hp).trans (le_trans ?_ (add_one_le_exp _))
  rw [integral_add' h₁ (h₂.const_mul _),integral_add' (integrable_const _) (h.int.const_mul _),
    integral_const_mul,integral_const_mul,integral_add' h.int2 (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  nlinarith [mul_le_mul_of_nonneg_left (show (∫ w, U w ^ 2 ∂P) +
    32 * (∫ w, exp (min (U w) T / 2) ∂P) ≤ 385 by linarith [h.second]) (sq_nonneg t)]

end OracleCount.PseudoRegular
