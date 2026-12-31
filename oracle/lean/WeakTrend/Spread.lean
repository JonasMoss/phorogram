module

public import Count.Grid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # The spread of a function on an interval

`spread h l r` is the integral of (h - mean)² over (l,r). It is the squared error of the best
constant.

* `pieces_le`: cutting an interval does not increase the total spread.
* `pieces_ge`: if h is Lipschitz with constant K, a cut saves at most K² times what it saves for the
  function x, that is K²/12 times the loss in the sum of the cubed lengths. -/

open MeasureTheory Set Finset
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {h : ℝ → ℝ} {l r c K : ℝ}

/-- The mean of h on (l,r). -/
def avg (h : ℝ → ℝ) (l r : ℝ) : ℝ := (∫ x in l..r, h x)/(r-l)

/-- The integral of (h - mean)² over (l,r). -/
def spread (h : ℝ → ℝ) (l r : ℝ) : ℝ := ∫ x in l..r, (h x - avg h l r)^2

theorem spread_nonneg (hlr : l ≤ r) : 0 ≤ spread h l r :=
  intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _

/-- The error of any constant. -/
theorem spread_shift (hh : Continuous h) (hlr : l < r) (c : ℝ) :
    ∫ x in l..r, (h x - c)^2 = spread h l r + (r-l)*(avg h l r - c)^2 := by
  have h0 := (sub_pos.mpr hlr).ne'
  have h1 : ∫ x in l..r, h x = avg h l r * (r-l) := by rw [avg]; field_simp
  have e (x : ℝ) : (h x - c)^2 = (h x - avg h l r)^2 + (2*(avg h l r - c)*h x +
      (c^2 - avg h l r^2)) := by ring
  simp only [e]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop) (by simp),
    intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_const, smul_eq_mul, spread]
  ring

theorem spread_le (hh : Continuous h) (hlr : l < r) (c : ℝ) :
    spread h l r ≤ ∫ x in l..r, (h x - c)^2 := by
  rw [spread_shift hh hlr]
  have := mul_nonneg (sub_nonneg.mpr hlr.le) (sq_nonneg (avg h l r - c))
  linarith

theorem spread_formula (hh : Continuous h) (hlr : l < r) :
    spread h l r = (∫ x in l..r, h x^2) - (∫ x in l..r, h x)^2/(r-l) := by
  have h1 := spread_shift hh hlr 0
  simp only [sub_zero] at h1
  have h0 := (sub_pos.mpr hlr).ne'
  rw [h1, avg]; field_simp; ring

/-- The spread is at most the length times the square of a bound. -/
theorem spread_bound (hh : Continuous h) (hlr : l < r) {M : ℝ} (hM : ∀ x ∈ Set.Icc l r, |h x| ≤ M) :
    spread h l r ≤ (r-l)*M^2 := by
  refine (spread_le hh hlr 0).trans ?_
  have h1 : ∫ x in l..r, (h x - 0)^2 ≤ ∫ _ in l..r, M^2 :=
    intervalIntegral.integral_mono_on hlr.le (by apply Continuous.intervalIntegrable; fun_prop)
      (by simp) fun x hx => by rw [sub_zero]; exact sq_le_sq' (abs_le.mp (hM x hx)).1 (abs_le.mp (hM x hx)).2
  simpa using h1

/-- The mean moves at most K times as far as the centre. -/
theorem avg_lip (hh : Continuous h) (hL : ∀ x y, |h x - h y| ≤ K*|x-y|) {l' r' : ℝ}
    (hlr : l < r) (hlr' : l' < r') (hle : r ≤ l') :
    |avg h l r - avg h l' r'| ≤ K*((l'+r')/2 - (l+r)/2) := by
  have e (a b : ℝ) (hab : a < b) : avg h a b = ∫ x in (0:ℝ)..1, h (a + (b-a)*x) := by
    have h0 := (sub_pos.mpr hab).ne'
    have := intervalIntegral.integral_comp_add_mul (f := h) (a := 0) (b := 1) h0 a
    rw [this, avg, smul_eq_mul]; simp only [mul_zero, mul_one, add_zero, add_sub_cancel]
    ring
  rw [e l r hlr, e l' r' hlr', ← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  have h1 : ∫ x in (0:ℝ)..1, K*((l' + (r'-l')*x) - (l + (r-l)*x)) = K*((l'+r')/2 - (l+r)/2) := by
    have h2 : ∀ x : ℝ, HasDerivAt (fun x => K*((l'*x + (r'-l')*(x^2/2)) - (l*x + (r-l)*(x^2/2))))
        (K*((l' + (r'-l')*x) - (l + (r-l)*x))) x := fun x => by
      have a := hasDerivAt_id' x
      have b := (hasDerivAt_pow 2 x).div_const 2
      refine (((((a.const_mul l').add (b.const_mul (r'-l'))).sub
        ((a.const_mul l).add (b.const_mul (r-l)))).const_mul K)).congr_deriv ?_
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h2 x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [← h1, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun x hx => ?_)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine (hL _ _).trans (le_of_eq ?_)
  rw [abs_of_nonneg]
  nlinarith [hx.1, hx.2, mul_nonneg (sub_nonneg.mpr hlr'.le) hx.1.le,
    mul_nonneg (sub_nonneg.mpr hlr.le) (sub_nonneg.mpr hx.2)]

/-! ### The pieces of an interval -/

/-- The part of the interval a in the interval p. -/
def piece (a p : ℝ × ℝ) : ℝ × ℝ := (max a.1 p.1, min a.2 p.2)

theorem piece_comm (a p : ℝ × ℝ) : piece a p = piece p a := by simp [piece, max_comm, min_comm]

/-- The sum of φ over the parts of a in the bins of B. -/
def pieces (φ : ℝ × ℝ → ℝ) (B : Bins) (a : ℝ × ℝ) : ℝ :=
  ∑ p ∈ B, if (piece a p).1 < (piece a p).2 then φ (piece a p) else 0

theorem pieces_int {allowed : ℝ → Prop} {B : Bins} (hB : PartitionOn allowed B) {g : ℝ → ℝ}
    (hg : Continuous g) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    ∫ x in l..r, g x = pieces (fun e => ∫ x in e.1..e.2, g x) B (l,r) := by
  have hIco (a b : ℝ) (hab : a ≤ b) : ∫ x in a..b, g x = ∫ x in Set.Ico a b, g x := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
  have hU : Set.Ico l r = ⋃ p ∈ B, Set.Ico (piece (l,r) p).1 (piece (l,r) p).2 := by
    ext x
    simp only [piece, Set.mem_iUnion, Set.mem_Ico, max_le_iff, lt_min_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨p, hp, h1⟩ := hB.covers x ⟨hl.trans hx.1, hx.2.trans_le hr⟩
      exact ⟨p, hp, ⟨hx.1, h1.1⟩, hx.2, h1.2⟩
    · rintro ⟨p, _, ⟨h1, _⟩, h2, _⟩; exact ⟨h1, h2⟩
  rw [hIco l r hlr.le, hU, integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) ?_
    fun p _ => (hg.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self), pieces]
  · refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [hIco _ _ h.le]
    · rw [Set.Ico_eq_empty h, setIntegral_empty]
  · intro p hp q hq hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x hx hx'
    simp only [piece, Set.mem_Ico, max_le_iff, lt_min_iff] at hx hx'
    rcases hB.sep p hp q hq with h | h | h
    · exact hne h
    · linarith [hx.2.2, hx'.1.2]
    · linarith [hx'.2.2, hx.1.2]

theorem pieces_add (φ ψ : ℝ × ℝ → ℝ) (B : Bins) (a : ℝ × ℝ) :
    pieces (fun e => φ e + ψ e) B a = pieces φ B a + pieces ψ B a := by
  unfold pieces; rw [← sum_add_distrib]
  exact sum_congr rfl fun p _ => by split_ifs <;> simp

theorem pieces_mul (c : ℝ) (φ : ℝ × ℝ → ℝ) (B : Bins) (a : ℝ × ℝ) :
    pieces (fun e => c * φ e) B a = c * pieces φ B a := by
  unfold pieces; rw [mul_sum]
  exact sum_congr rfl fun p _ => by split_ifs <;> simp

theorem pieces_mono {φ ψ : ℝ × ℝ → ℝ} {B : Bins} {a : ℝ × ℝ}
    (h : ∀ p ∈ B, (piece a p).1 < (piece a p).2 → φ (piece a p) ≤ ψ (piece a p)) :
    pieces φ B a ≤ pieces ψ B a :=
  sum_le_sum fun p hp => by split_ifs with h1; exacts [h p hp h1, le_rfl]

/-- **Cuts do not increase the spread.** -/
theorem pieces_le {allowed : ℝ → Prop} {B : Bins} (hB : PartitionOn allowed B)
    (hh : Continuous h) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    pieces (fun e => spread h e.1 e.2) B (l,r) ≤ spread h l r := by
  rw [spread, pieces_int hB (g := fun x => (h x - avg h l r)^2) (by fun_prop) hl hlr hr]
  exact pieces_mono fun p _ h1 => spread_le hh h1 _

/-- The spread as the sum over the pieces, with the spread between their means and a number v. -/
theorem pieces_shift {allowed : ℝ → Prop} {B : Bins} (hB : PartitionOn allowed B)
    (hh : Continuous h) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (v : ℝ) :
    spread h l r + (r-l)*(avg h l r - v)^2 = pieces (fun e => spread h e.1 e.2) B (l,r) +
      pieces (fun e => (e.2-e.1)*(avg h e.1 e.2 - v)^2) B (l,r) := by
  rw [← spread_shift hh hlr, pieces_int hB (g := fun x => (h x - v)^2) (by fun_prop) hl hlr hr,
    ← pieces_add]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with h1
  · simp only; rw [spread_shift hh h1]
  · rfl

theorem avg_id (hlr : l < r) : avg (fun x => x) l r = (l+r)/2 := by
  have := (sub_pos.mpr hlr).ne'
  rw [avg, integral_id]; field_simp; ring

theorem spread_id (hlr : l < r) : spread (fun x => x) l r = (r-l)^3/12 := by
  have := (sub_pos.mpr hlr).ne'
  rw [spread_formula continuous_id' hlr, integral_id, integral_pow]
  field_simp; norm_num; ring

/-- **What a cut saves for a Lipschitz function.** -/
theorem pieces_ge {allowed : ℝ → Prop} {B : Bins} (hB : PartitionOn allowed B)
    (hh : Continuous h) (hK : 0 ≤ K) (hL : ∀ x y, |h x - h y| ≤ K*|x-y|)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    spread h l r - K^2/12*((r-l)^3 - pieces (fun e => (e.2-e.1)^3) B (l,r)) ≤
      pieces (fun e => spread h e.1 e.2) B (l,r) := by
  set m := (l+r)/2
  -- a number v that is close to the means of all pieces
  obtain ⟨v, hv⟩ : ∃ v, ∀ p ∈ B, (piece (l,r) p).1 < (piece (l,r) p).2 →
      |avg h (piece (l,r) p).1 (piece (l,r) p).2 - v| ≤
        K*|((piece (l,r) p).1 + (piece (l,r) p).2)/2 - m| := by
    set S := B.filter fun p => (piece (l,r) p).1 < (piece (l,r) p).2
    let μ (p : ℝ × ℝ) := avg h (piece (l,r) p).1 (piece (l,r) p).2
    let γ (p : ℝ × ℝ) := ((piece (l,r) p).1 + (piece (l,r) p).2)/2
    have pair : ∀ p ∈ S, ∀ q ∈ S, |μ p - μ q| ≤ K*|γ p - γ q| := by
      intro p hp q hq
      obtain ⟨hp, hp1⟩ := mem_filter.mp hp
      obtain ⟨hq, hq1⟩ := mem_filter.mp hq
      rcases hB.sep p hp q hq with e | e | e
      · rw [e]; simp
      · have h1 : (piece (l,r) p).2 ≤ (piece (l,r) q).1 :=
          (min_le_right _ _).trans (e.trans (le_max_right _ _))
        rw [abs_sub_comm (γ p)]
        exact (avg_lip hh hL hp1 hq1 h1).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK)
      · have h1 : (piece (l,r) q).2 ≤ (piece (l,r) p).1 :=
          (min_le_right _ _).trans (e.trans (le_max_right _ _))
        rw [abs_sub_comm (μ p)]
        exact (avg_lip hh hL hq1 hp1 h1).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK)
    by_cases hS : S.Nonempty
    · obtain ⟨q, hq, hmax⟩ := S.exists_max_image (fun p => μ p - K*|γ p - m|) hS
      refine ⟨μ q - K*|γ q - m|, fun p hp hp1 => ?_⟩
      have hpS : p ∈ S := mem_filter.mpr ⟨hp, hp1⟩
      have a1 := hmax p hpS
      have a2 := (abs_le.mp (pair p hpS q hq)).1
      have a3 : |γ p - γ q| ≤ |γ p - m| + |γ q - m| := by
        rw [abs_sub_comm (γ q)]; exact abs_sub_le _ _ _
      have a4 := mul_le_mul_of_nonneg_left a3 hK
      change |μ p - _| ≤ K*|γ p - m|
      rw [abs_le]; constructor <;> linarith
    · refine ⟨0, fun p hp hp1 => absurd ⟨p, mem_filter.mpr ⟨hp, hp1⟩⟩ hS⟩
  have h1 := pieces_shift hB hh hl hlr hr v
  have h2 := pieces_shift hB (h := fun x => x) continuous_id' hl hlr hr m
  have h3 : pieces (fun e => (e.2-e.1)*(avg h e.1 e.2 - v)^2) B (l,r) ≤
      K^2 * pieces (fun e => (e.2-e.1)*(avg (fun x => x) e.1 e.2 - m)^2) B (l,r) := by
    rw [← pieces_mul]
    refine pieces_mono fun p hp hp1 => ?_
    rw [avg_id hp1]
    have a1 := pow_le_pow_left₀ (abs_nonneg _) (hv p hp hp1) 2
    rw [mul_pow, sq_abs, sq_abs] at a1
    have a2 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr hp1.le)
    linarith
  have h4 : pieces (fun e => spread (fun x => x) e.1 e.2) B (l,r) =
      1/12 * pieces (fun e => (e.2-e.1)^3) B (l,r) := by
    rw [← pieces_mul]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · simp only; rw [spread_id h]; ring
    · rfl
  rw [h4, avg_id hlr, spread_id hlr, sub_self] at h2
  have h5 := mul_nonneg (sub_nonneg.mpr hlr.le) (sq_nonneg (avg h l r - v))
  have h6 : pieces (fun e => (e.2-e.1)*(avg (fun x => x) e.1 e.2 - m)^2) B (l,r) =
    1/12*((r-l)^3 - pieces (fun e => (e.2-e.1)^3) B (l,r)) := by linarith
  rw [h6] at h3
  linarith

end OracleCount.WeakTrend
