import TautRange.Check
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # The exact test is right -/

open Set
noncomputable section
namespace OracleCount.TautRange

/-! ### Polynomials as lists -/

/-- The value of a polynomial. -/
def ev : List Int → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * ev l x

/-- The value of a form in two variables. -/
def hev : List Int → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: l, x, y => a * y^l.length + x * hev l x y

variable {x y : ℝ}

theorem mulStep_length (p : Int) (l : List Int) (a : Int) : (mulStep p l a).length = l.length + 1 := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih => simp [mulStep, ih]

theorem hev_mulStep (p : Int) (l : List Int) (a : Int) (x y : ℝ) :
    hev (mulStep p l a) x y = p * y^l.length + (x+y) * hev l x y + a * x^l.length := by
  induction l generalizing p with
  | nil => simp [mulStep, hev]; ring
  | cons b l ih => simp only [mulStep, hev, ih, mulStep_length, List.length_cons]; push_cast; ring

theorem hev_one (l : List Int) (x : ℝ) : hev l x 1 = ev l x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hev, ev, ih]

theorem hev_bern (acc l : List Int) (h : x + y = 1) :
    hev (bern acc l) x y = hev acc x y + x^acc.length * ev l x := by
  induction l generalizing acc with
  | nil => simp [bern, ev]
  | cons a l ih =>
    rw [bern, ih, hev_mulStep, h, mulStep_length, ev]; push_cast; ring

theorem isNonneg_iff {a : Int} (h : isNonneg a = true) : 0 ≤ a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => simp [isNonneg] at h

theorem hev_nonneg {l : List Int} (h : allNonneg l = true) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ hev l x y := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [allNonneg, Bool.and_eq_true] at h
    have h1 : (0:ℝ) ≤ a := by exact_mod_cast isNonneg_iff h.1
    have := ih h.2
    unfold hev; positivity

theorem ev_half (l : List Int) (x : ℝ) : 2 * ev (half l) x = 2^l.length * ev l (x/2) := by
  induction l with
  | nil => simp [half, ev]
  | cons a l ih =>
    simp only [half, ev, List.length_cons]
    push_cast
    linear_combination x * ih

theorem ev_shift (l : List Int) (x : ℝ) : ev (shift l) x = ev l (1+x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [shift, ← hev_one, hev_mulStep, hev_one, ih, ev]; push_cast; ring

theorem pos_sound {n : ℕ} {l : List Int} (h : pos n l = true) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ ev l x := by
  induction n generalizing l x with
  | zero => simp [pos] at h
  | succ n ih =>
    simp only [pos, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have := hev_bern [] l (x := x) (y := 1-x) (by ring)
      have h3 := hev_nonneg h hx.1 (sub_nonneg.2 hx.2)
      rw [this] at h3
      simpa [hev] using h3
    · have hp : (0:ℝ) < 2^l.length := by positivity
      suffices 0 ≤ 2^l.length * ev l x from nonneg_of_mul_nonneg_right this hp
      rcases le_total x (1/2) with h | h
      · have h3 := ih h1 (x := 2*x) ⟨by linarith [hx.1], by linarith⟩
        have h4 := ev_half l (2*x)
        rw [show 2*x/2 = x by ring] at h4
        linarith
      · have h3 := ih h2 (x := 2*x-1) ⟨by linarith, by linarith [hx.2]⟩
        rw [ev_shift] at h3
        have h4 := ev_half l (1+(2*x-1))
        rw [show (1+(2*x-1))/2 = x by ring] at h4
        linarith

theorem ev_addMul (s : Int) (l m : List Int) (x : ℝ) :
    ev (addMul s l m) x = s * ev l x + ev m x := by
  induction l generalizing m with
  | nil => simp [addMul, ev]
  | cons a l ih =>
    cases m with
    | nil => simp only [addMul, ev, ih]; push_cast; ring
    | cons b m => simp only [addMul, ev, ih]; push_cast; ring

theorem ev_total (l : List Int) : ev l 1 = total l := by
  induction l with
  | nil => simp [ev, total]
  | cons a l ih => simp [ev, total, ih]

theorem ab_cast (a : Int) : ((ab a : Int) : ℝ) = |(a:ℝ)| := by
  rw [ab, Int.natCast_natAbs, Int.cast_abs]

/-! ### One exponential on one cell -/

/-- The derivative of x^k l(x), divided by x^(k-1). -/
def evD : Int → List Int → ℝ → ℝ
  | _, [], _ => 0
  | k, a :: l, x => k * a + x * evD (k+1) l x

theorem ev_deriv (l : List Int) (x : ℝ) : ∃ d, HasDerivAt (ev l) d x ∧
    ∀ k : Int, evD k l x = k * ev l x + x * d := by
  induction l with
  | nil => exact ⟨0, hasDerivAt_const x (0:ℝ), fun k => by simp [ev, evD]⟩
  | cons a l ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨ev l x + x * d, ?_, fun k => ?_⟩
    · have h := ((hasDerivAt_id' x).mul h1).const_add (a:ℝ)
      exact h.congr_deriv (by ring)
    · simp only [evD, ev]; rw [h2 (k+1)]; push_cast; ring

theorem ev_cons_deriv (a : Int) (l : List Int) (x : ℝ) : HasDerivAt (ev (a :: l)) (evD 1 l x) x := by
  obtain ⟨d, h1, h2⟩ := ev_deriv l x
  have h := ((hasDerivAt_id' x).mul h1).const_add (a:ℝ)
  exact h.congr_deriv (by rw [h2 1]; push_cast; ring)

theorem resid_sound (B G M : Int) (k a b : Int) (l : List Int) (hx : x ∈ Icc (0:ℝ) 1) :
    |M * evD k l x - B * (a + x * ev l x) - G * (b + x*a + x^2 * ev l x)| ≤ resid B G M k a b l := by
  induction l generalizing k a b with
  | nil =>
    simp only [evD, ev, resid]
    push_cast [ab_cast]
    have h1 : |x * (G*a : ℝ)| ≤ |(G*a:ℝ)| := by
      rw [abs_mul, abs_of_nonneg hx.1]; exact mul_le_of_le_one_left (abs_nonneg _) hx.2
    have h2 := abs_add_le (B*a+G*b : ℝ) (x*(G*a))
    rw [show (M:ℝ)*0 - B*(a+x*0) - G*(b+x*a+x^2*0) = -((B*a+G*b)+x*(G*a)) by ring, abs_neg]
    linarith
  | cons c l ih =>
    simp only [evD, ev, resid]
    push_cast [ab_cast]
    have h1 := ih (k+1) c a
    set r := M * evD (k+1) l x - B * (c + x * ev l x) - G * (a + x*c + x^2 * ev l x) with hr
    have h2 : |x * r| ≤ |r| := by
      rw [abs_mul, abs_of_nonneg hx.1]; exact mul_le_of_le_one_left (abs_nonneg _) hx.2
    have h3 := abs_add_le (M*k*c - B*a - G*b : ℝ) (x*r)
    rw [show (M:ℝ)*(k*c + x*evD (k+1) l x) - B*(a+x*(c+x*ev l x)) - G*(b+x*a+x^2*(c+x*ev l x)) =
      (M*k*c - B*a - G*b) + x*r by rw [hr]; ring]
    linarith

theorem resid_nonneg (B G M : Int) (k a b : Int) (l : List Int) : 0 ≤ resid B G M k a b l := by
  have := (abs_nonneg _).trans (resid_sound B G M k a b l (x := 0) (by simp))
  exact_mod_cast this

/-- The exponent on a cell. -/
def expo (B G M : ℝ) (x : ℝ) : ℝ := (B*x + G*x^2/2)/M

theorem expo_deriv (B G M x : ℝ) : HasDerivAt (expo B G M) ((B + G*x)/M) x := by
  have h := (((hasDerivAt_id' x).const_mul B).add
    (((hasDerivAt_pow 2 x).const_mul G).div_const 2)).div_const M
  refine h.congr_deriv ?_
  simp; ring

/-- The polynomial is close to the exponential. -/
theorem poly_close {B G M D : Int} (hM : 0 < M) (hG : 0 ≤ G) (l : List Int) {U : ℕ}
    (hU : ab B + G ≤ M * U) (hx : x ∈ Icc (0:ℝ) 1) :
    |ev (D :: l) x - D * Real.exp (expo B G M x)| ≤ resid B G M 1 D 0 l * 3^U / M := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hG' : (0:ℝ) ≤ G := by exact_mod_cast hG
  have hU' : |(B:ℝ)| + G ≤ M * U := by rw [← ab_cast]; exact_mod_cast hU
  have hR : (0:ℝ) ≤ resid B G M 1 D 0 l := by exact_mod_cast resid_nonneg B G M 1 D 0 l
  set R : ℝ := ((resid B G M 1 D 0 l : Int) : ℝ) with hRd
  let u := expo B G M
  let g : ℝ → ℝ := fun y => Real.exp (u x - u y) * ev (D :: l) y
  have hd (y : ℝ) : HasDerivAt g (Real.exp (u x - u y) *
      (evD 1 l y - (B+G*y)/M * ev (D :: l) y)) y := by
    have h1 := ((expo_deriv B G M y).const_sub (u x)).exp.mul (ev_cons_deriv D l y)
    refine h1.congr_deriv ?_
    simp only [u]; ring
  have hb (y : ℝ) (hy : y ∈ Icc (0:ℝ) x) : ‖Real.exp (u x - u y) *
      (evD 1 l y - (B+G*y)/M * ev (D :: l) y)‖ ≤ 3^U * (R/M) := by
    have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · have h1 : u x - u y ≤ U := by
        have : u x - u y = (x-y)*(B + G*(x+y)/2)/M := by simp only [u, expo]; ring
        rw [this, div_le_iff₀ hM']
        have a1 : B + G*(x+y)/2 ≤ |(B:ℝ)| + G := by
          have := le_abs_self (B:ℝ)
          nlinarith [hx.2, hy1.2]
        have a2 : 0 ≤ |(B:ℝ)| + G := by positivity
        have a3 : 0 ≤ x-y := sub_nonneg.2 hy.2
        have a4 : x-y ≤ 1 := by linarith [hx.2, hy.1]
        nlinarith [mul_le_mul_of_nonneg_left a1 a3, mul_le_mul_of_nonneg_right a4 a2]
      calc Real.exp (u x - u y) ≤ Real.exp U := Real.exp_le_exp.2 h1
        _ = Real.exp 1 ^ U := by rw [← Real.exp_natCast_mul, mul_one]
        _ ≤ 3^U := pow_le_pow_left₀ (Real.exp_pos _).le
          (by linarith [Real.exp_one_lt_d9]) _
    · have h1 := resid_sound B G M 1 D 0 l hy1
      rw [le_div_iff₀ hM']
      refine le_trans (le_of_eq ?_) h1
      nth_rewrite 2 [← abs_of_pos hM']
      rw [← abs_mul]
      congr 1
      simp only [ev]
      push_cast
      field_simp
      ring
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Icc 0 x)
    (fun y hy => (hd y).hasDerivWithinAt) hb (convex_Icc 0 x) (left_mem_Icc.2 hx.1)
    (right_mem_Icc.2 hx.1)
  have e0 : u 0 = 0 := by simp [u, expo]
  have e1 : g x = ev (D :: l) x := by simp [g]
  have e2 : g 0 = D * Real.exp (u x) := by simp [g, e0, ev, mul_comm]
  rw [e1, e2, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg hx.1] at h1
  refine h1.trans ?_
  have : 0 ≤ 3^U * (R/M) := by positivity
  calc 3^U*(R/M)*x ≤ 3^U*(R/M)*1 := mul_le_mul_of_nonneg_left hx.2 this
    _ = R*3^U/M := by ring

/-! ### Sums of exponentials -/

/-- The exponential with number j at time t. -/
def fe (j : Int) (t : ℝ) : ℝ := Real.exp (j*t^2/2 - j^2*t/8)

/-- Σ c_k f_{j+k}(t) q^k. -/
def tsum : List Int → Int → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | c :: cs, j, t, q => c * fe j t + q * tsum cs (j+1) t q

/-- The numbers are close to D times the exponentials at time t. -/
def Good (D : Int) (t : ℝ) : Int → List (Int × Int) → Prop
  | _, [] => True
  | j, p :: l => |(p.1:ℝ) - D * fe j t| ≤ |(p.2:ℝ)| ∧ Good D t (j+1) l

theorem floor_facts (a : Int) {b : Int} (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ a / b ∧ (a:ℝ) / b < ((a / b : Int) : ℝ) + 1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']; exact_mod_cast Int.ediv_mul_le a hb.ne'
  · rw [div_lt_iff₀ hb']; exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

theorem expo_convex {B G M : ℝ} (hM : 0 < M) (hG : 0 ≤ G) (hx : x ∈ Icc (0:ℝ) 1) :
    Real.exp (expo B G M x) ≤ 1 + Real.exp (expo B G M 1) := by
  rcases le_total (B + G/2) 0 with h | h
  · have : expo B G M x ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hM.le
      nlinarith [hx.1, hx.2, mul_nonneg hG (mul_nonneg hx.1 (sub_nonneg.2 hx.2))]
    have := Real.exp_le_one_iff.2 this
    linarith [Real.exp_pos (expo B G M 1)]
  · have : expo B G M x ≤ expo B G M 1 := by
      refine div_le_div_of_nonneg_right ?_ hM.le
      nlinarith [hx.1, hx.2, mul_nonneg hG (mul_nonneg hx.1 (sub_nonneg.2 hx.2))]
    linarith [Real.exp_le_exp.2 this]

section
variable {w D : Int} (hw : 0 < w) (hD : 0 < D)
include hw hD

theorem mkRec_sound (K : ℕ) (i : Int) {j : Int} (hj : 0 ≤ j) {E e : Int}
    (h : |(E:ℝ) - D * fe j (i/w)| ≤ |(e:ℝ)|) :
    (∀ x ∈ Icc (0:ℝ) 1, |(E:ℝ) * ev (mkRec w D K i j E e).Q x - D^2 * fe j ((i+x)/w)| ≤
      (mkRec w D K i j E e).er) ∧
    |(E:ℝ) * total (mkRec w D K i j E e).Q - D^2 * fe j ((i+1)/w)| ≤ (mkRec w D K i j E e).en := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  set M := 8*w*w with hMd
  set B := 8*j*i - w*j*j with hBd
  set G := 8*j with hGd
  set l := gen B G M K 1 D 0 with hl
  set U := ((ab B + G)/M + 1).toNat with hUd
  set rho := resid B G M 1 D 0 l * (3^U : ℕ) / M + 1 with hrho
  set q := D + total l + rho with hq
  have hM : 0 < M := by positivity
  have hG : 0 ≤ G := by positivity
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hG' : (0:ℝ) ≤ G := by exact_mod_cast hG
  have hrec : mkRec w D K i j E e =
    ⟨E, D :: l, ab e * (D + ab q) + ab E * rho, ab e * ab q + ab E * rho⟩ := rfl
  rw [hrec]
  have hU : ab B + G ≤ M * U := by
    have h1 : 0 ≤ (ab B + G)/M := Int.ediv_nonneg (by unfold ab; positivity) hM.le
    have h2 : ((U:ℕ):Int) = (ab B + G)/M + 1 := by rw [hUd]; exact Int.toNat_of_nonneg (by omega)
    rw [h2]
    have := Int.lt_ediv_add_one_mul_self (ab B + G) hM
    nlinarith
  have hc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      |ev (D :: l) x - D * Real.exp (expo B G M x)| ≤ rho := by
    refine (poly_close hM hG l hU hx).trans ?_
    have := (floor_facts (resid B G M 1 D 0 l * (3^U : ℕ)) hM).2
    rw [hrho]; push_cast at this ⊢; exact this.le
  have hf (x : ℝ) : fe j ((i+x)/w) = fe j (i/w) * Real.exp (expo B G M x) := by
    rw [fe, fe, ← Real.exp_add]
    congr 1
    simp only [expo, hMd, hBd, hGd]; push_cast; field_simp; ring
  have h1 : D * Real.exp (expo B G M 1) ≤ |(q:ℝ)| := by
    have h2 := (abs_le.1 (hc 1 (by simp))).1
    have h3 : ev (D :: l) 1 = D + total l := by simp [ev, ev_total]
    rw [h3] at h2
    refine le_trans ?_ (le_abs_self _)
    rw [hq]; push_cast; linarith
  have key (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) {c : ℝ} (hcx : D * Real.exp (expo B G M x) ≤ c) :
      |(E:ℝ) * ev (D :: l) x - D^2 * fe j ((i+x)/w)| ≤ |(e:ℝ)| * c + |(E:ℝ)| * rho := by
    rw [hf, show (E:ℝ) * ev (D :: l) x - D^2 * (fe j (i/w) * Real.exp (expo B G M x)) =
      (E - D * fe j (i/w)) * (D * Real.exp (expo B G M x)) +
        E * (ev (D :: l) x - D * Real.exp (expo B G M x)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (mul_nonneg hD'.le (Real.exp_pos _).le)]
      exact mul_le_mul h hcx (mul_nonneg hD'.le (Real.exp_pos _).le) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)
  constructor
  · intro x hx
    have := key x hx (c := D + |(q:ℝ)|) (by
      nlinarith [mul_le_mul_of_nonneg_left (expo_convex (B := B) hM' hG' hx) hD'.le])
    push_cast [ab_cast]; exact this
  · have := key 1 (by simp) h1
    rw [ev_total] at this
    push_cast [ab_cast]; exact this

theorem recs_sound (K : ℕ) (i : Int) (st : List (Int × Int)) (cs : List Int) {j : Int} (hj : 0 ≤ j)
    (h : Good D (i/w) j st) (hlen : cs.length ≤ st.length) (hx : x ∈ Icc (0:ℝ) 1) :
    |ev (comb cs (recs w D K i j st)) x - D^2 * tsum cs j ((i+x)/w) 1| ≤
      err cs (recs w D K i j st) := by
  induction st generalizing cs j with
  | nil =>
    obtain rfl : cs = [] := List.length_eq_zero_iff.1 (by simpa using hlen)
    simp [comb, ev, tsum, err]
  | cons p st ih =>
    cases cs with
    | nil => simp [comb, ev, tsum, err]
    | cons c cs =>
      have h1 := (mkRec_sound hw hD K i hj h.1).1 x hx
      have h2 := ih cs (by omega : 0 ≤ j+1) h.2 (by simpa using hlen)
      simp only [recs, comb, err, tsum, ev_addMul]
      have hE : (mkRec w D K i j p.1 p.2).E = p.1 := rfl
      rw [hE]
      push_cast [ab_cast]
      rw [show (c:ℝ) * p.1 * ev (mkRec w D K i j p.1 p.2).Q x +
        ev (comb cs (recs w D K i (j+1) st)) x -
        D^2 * (c * fe j ((i+x)/w) + 1 * tsum cs (j+1) ((i+x)/w) 1) =
        c * (p.1 * ev (mkRec w D K i j p.1 p.2).Q x - D^2 * fe j ((i+x)/w)) +
        (ev (comb cs (recs w D K i (j+1) st)) x - D^2 * tsum cs (j+1) ((i+x)/w) 1) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ h2)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem next_sound (K : ℕ) (i : Int) (st : List (Int × Int)) {j : Int} (hj : 0 ≤ j)
    (h : Good D (i/w) j st) : Good D ((i+1)/w) j (next D (recs w D K i j st)) := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  induction st generalizing j with
  | nil => trivial
  | cons p st ih =>
    refine ⟨?_, ih (by omega) h.2⟩
    have h1 := (mkRec_sound hw hD K i hj h.1).2
    have hE : (mkRec w D K i j p.1 p.2).E = p.1 := rfl
    simp only [hE]
    set Q := total (mkRec w D K i j p.1 p.2).Q
    set en := (mkRec w D K i j p.1 p.2).en
    obtain ⟨a1, a2⟩ := floor_facts (p.1 * Q) hD
    obtain ⟨b1, b2⟩ := floor_facts en hD
    refine le_trans ?_ (le_abs_self _)
    have h3 : |((p.1 * Q : Int) : ℝ) / D - D * fe j ((i+1)/w)| ≤ en / D := by
      rw [le_div_iff₀ hD', ← abs_of_pos hD', ← abs_mul, abs_of_pos hD']
      refine le_trans (le_of_eq ?_) h1
      congr 1; push_cast; field_simp
    rw [abs_le] at h3 ⊢
    push_cast at *
    constructor <;> linarith [h3.1, h3.2]

theorem cell_sound (K : ℕ) (i s : Int) (st : List (Int × Int)) (c : List Int)
    (h : Good D (i/w) 1 st) (hlen : c.length ≤ st.length)
    (hok : cellOk D s c (recs w D K i 1 st) = true) (hx : x ∈ Icc (0:ℝ) 1) :
    s ≤ tsum c 1 ((i+x)/w) 1 := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have h1 := pos_sound hok hx
  have h2 := (abs_le.1 (recs_sound hw hD K i st c (by norm_num) h hlen hx)).2
  rw [ev_addMul] at h1
  simp only [ev] at h1
  push_cast at h1
  have : (0:ℝ) ≤ D^2 * (tsum c 1 ((i+x)/w) 1 - s) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right this (by positivity)]

omit hw hD in
theorem lead_sound (t : ℝ) (st : List (Int × Int)) (c : List Int) {j : Int} (h : Good D t j st)
    (hlen : c.length ≤ st.length) (hx : x ∈ Icc (0:ℝ) 1) :
    |ev (lead c st) x - D * tsum c j t x| ≤ leadErr c st := by
  induction st generalizing c j with
  | nil =>
    obtain rfl : c = [] := List.length_eq_zero_iff.1 (by simpa using hlen)
    simp [lead, ev, tsum, leadErr]
  | cons p st ih =>
    cases c with
    | nil => simp [lead, ev, tsum, leadErr]
    | cons c cs =>
      have h2 := ih cs h.2 (by simpa using hlen)
      simp only [lead, leadErr, tsum, ev]
      push_cast [ab_cast]
      rw [show (c:ℝ) * p.1 + x * ev (lead cs st) x - D * (c * fe j t + x * tsum cs (j+1) t x) =
        c * (p.1 - D * fe j t) + x * (ev (lead cs st) x - D * tsum cs (j+1) t x) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg hx.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans h2

omit hw hD in
theorem ev_monomial (m : ℕ) (x : ℝ) : ev (List.replicate m 0 ++ [1]) x = x^m := by
  induction m with
  | zero => simp [ev]
  | succ m ih => rw [List.replicate_succ, List.cons_append, ev, ih, pow_succ]; push_cast; ring

omit hw in
theorem end_sound (t : ℝ) (r : Int) (m : ℕ) (st : List (Int × Int)) (c : List Int)
    (h : Good D t 1 st) (hlen : c.length ≤ st.length) (hok : endOk D r m c st = true)
    (hx : x ∈ Icc (0:ℝ) 1) : r * x^m ≤ tsum c 1 t x := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have h1 := pos_sound hok hx
  have h2 := (abs_le.1 (lead_sound t st c h hlen hx)).2
  rw [ev_addMul, ev_addMul, ev_monomial] at h1
  simp only [ev] at h1
  push_cast at h1
  have : (0:ℝ) ≤ D * (tsum c 1 t x - r * x^m) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right this hD']

omit hw hD in
theorem next_length (w D : Int) (K : ℕ) (i j : Int) (st : List (Int × Int)) :
    (next D (recs w D K i j st)).length = st.length := by
  induction st generalizing j with
  | nil => rfl
  | cons p st ih => simp [recs, next, ih]

theorem run_sound {K : ℕ} {s : Int} {fs : List (List Int)} {n : ℕ} {i : Int}
    {st st' : List (Int × Int)} (hok : run w D K s fs n i st = some st') (h : Good D (i/w) 1 st) :
    Good D ((i+n)/w) 1 st' ∧ st'.length = st.length ∧
    ∀ c ∈ fs, c.length ≤ st.length → ∀ t ∈ Ico ((i:ℝ)/w) ((i+n)/w), s ≤ tsum c 1 t 1 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  induction n generalizing i st with
  | zero =>
    simp only [run, Option.some.injEq] at hok
    subst hok
    refine ⟨by simpa using h, rfl, fun c _ _ t ht => ?_⟩
    simp at ht
  | succ n ih =>
    rw [run] at hok
    cases hall : fs.all fun c => cellOk D s c (recs w D K i 1 st) with
    | false => rw [hall] at hok; simp at hok
    | true =>
      rw [hall, Bool.cond_true] at hok
      rw [List.all_eq_true] at hall
      obtain ⟨h2, h3, h4⟩ := ih hok (by push_cast; exact next_sound hw hD K i st (by norm_num) h)
      rw [next_length] at h3 h4
      push_cast at h2 h4 ⊢
      refine ⟨by rw [show (i:ℝ) + (n+1) = i + 1 + n by ring]; exact h2, h3, fun c hc hlen t ht => ?_⟩
      rcases le_total t (((i:ℝ)+1)/w) with h5 | h5
      · have h6 := cell_sound hw hD K i s st c h hlen (hall c hc) (x := t*w - i)
          ⟨by linarith [(div_le_iff₀ hw').1 ht.1], by linarith [(le_div_iff₀ hw').1 h5]⟩
        rwa [show (i + (t*w - i))/(w:ℝ) = t by field_simp; ring] at h6
      · exact h4 c hc hlen t ⟨h5, by rw [add_assoc, add_comm (1:ℝ)]; exact ht.2⟩
end

/-- At time 0 all the exponentials are 1. -/
theorem good_start (D : Int) (n : ℕ) (j : Int) : Good D 0 j (List.replicate n (D, 0)) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih => exact ⟨by simp [fe], ih _⟩

end OracleCount.TautRange
