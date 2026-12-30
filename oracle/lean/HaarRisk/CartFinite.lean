module
public import HaarRisk.CartDepth
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Deterministic bounds for a finite octave. See oracle/notes/cart-finite.md.
The curvature inequality and endpoint expectations remain hypotheses. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Long

/-- Under a uniform score error the true winner is in the enlarged
candidate set, even when we search over a continuum of fractions. -/
theorem candidate {α : Type*} {score approx : α → ℝ} {η : ℝ}
    (he : ∀ i, |score i - approx i| ≤ η) {i : α}
    (hi : ∀ j, score j ≤ score i) (j : α) :
    approx j - 2*η ≤ approx i := by
  linarith [(abs_le.mp (he i)).2, (abs_le.mp (he j)).1, hi j]

theorem noise_floor {z w η : ℝ} (he : |z-w| ≤ η) :
    (max 0 (|w|-η))^2 ≤ z^2 := by
  have h : max 0 (|w|-η) ≤ |z| := by
    apply max_le (abs_nonneg _)
    linarith [abs_sub_abs_le_abs_sub w z, abs_sub_comm z w]
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans_eq (sq_abs z)

/-- The infimum over admissible approximate cuts pays at most the
displayed charge at the true cut. It suffices to supply that inequality
at each node, with no independence between the errors. -/
theorem band_lower {α : Type*} (G : Depth.Growth α)
    (w η : α → ℝ) (U : ℕ → α → ℝ)
    (he : ∀ i, |G.noise i - w i| ≤ η i)
    (hzero : ∀ i, U 0 i ≤ 0)
    (hstep : ∀ n i, U (n+1) i ≤ min (G.bias i)
      ((max 0 (|w i|-η i))^2 + U n (G.left i) + U n (G.right i)))
    (n : ℕ) {i : α} {cost : ℝ} (hc : Depth.Pays G i cost) : U n i ≤ cost := by
  refine le_trans ?_ (Depth.any_pruning G hc n)
  clear hc
  induction n generalizing i with
  | zero => exact hzero i
  | succ n ih =>
    rw [Depth.lower]
    exact (hstep n i).trans (min_le_min le_rfl
      (add_le_add (add_le_add (noise_floor (he i)) ih) ih))

/-- Numerical allowance for the interpolation of F - 3.20 x,
including the curvature of x as a function of the signal. -/
theorem curvature_budget {b : ℝ} (hb : 32 ≤ b) :
    2 + 4*Real.sqrt (8*b) + 4*b + 3.20/(18*b^2) < 6.4*b := by
  have hp : 0 < b := by linarith
  have hs : Real.sqrt (8*b) ≤ b/2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith⟩
  have ht : (3.20 : ℝ)/(18*b^2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 18*b^2)]
    nlinarith
  linarith

/-- A signal cell of width d, with relative location t. The variables
a and c are the two endpoint values of F - 3.20 x. -/
theorem cell_gap {b x F a c t d : ℝ} (hb : 32 ≤ b) (hx : b ≤ x)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1/4)
    (hinterp : (1-t)*a + t*c -
      (2 + 4*Real.sqrt (8*b) + 4*b + 3.20/(18*b^2)) * (t*(1-t))*d^2/2 ≤
      F - 3.20*x) :
    3.15 < F/x := by
  have hp : 0 < b := by linarith
  have he : 0 ≤ 1-t := by linarith
  have h1 : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have h2 : d^2 ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ hd hd' _
  have h3 : (2 + 4*Real.sqrt (8*b) + 4*b + 3.20/(18*b^2)) * (t*(1-t))*d^2/2 <
      0.05*b := by
    calc
      _ ≤ (2 + 4*Real.sqrt (8*b) + 4*b + 3.20/(18*b^2)) * (1/4)*(1/4)^2/2 := by
        gcongr
      _ < _ := by linarith [curvature_budget hb]
  apply (lt_div_iff₀ (hp.trans_le hx)).mpr
  linarith [mul_nonneg he ha, mul_nonneg ht hc]

/-- Common accepted paths couple the two restrictions. The masses u, v
need no positive lower bound. See cart-finite.md, "Rounding the upper tests". -/
theorem common_restriction {u v w a b z M e : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hm : 0 ≤ M) (hz : 0 ≤ z) (ha : z ≤ a) (hc : z ≤ M*w)
    (hb : b ≤ z + M*(v-w))
    (hwu : (1-e)*u ≤ w) (hwv : (1-e)*v ≤ w) :
    b/v ≤ a/u + M*e := by
  apply (div_le_iff₀ hv).mpr
  rw [add_mul, div_mul_eq_mul_div]
  rw [← sub_le_iff_le_add, le_div_iff₀ hu]
  rcases le_total u v with h|h
  · have h1 : b - M*e*v ≤ a := by
      linarith [mul_le_mul_of_nonneg_left hwv hm]
    exact (mul_le_mul_of_nonneg_right h1 hu.le).trans
      (mul_le_mul_of_nonneg_left h (hz.trans ha))
  · have h1 : b*u - a*v ≤ M*(u-w)*v := by
      linarith [mul_le_mul_of_nonneg_right hb hu.le,
        mul_le_mul_of_nonneg_right ha hv.le,
        mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hwu hm) hv.le]

/-- The pointwise displacement implication in cart-barrier.md (24).
The tail estimate for the residual j remains on paper. -/
theorem displacement_charge {d q l z n v j : ℝ} (hl : 0 < l)
    (hn : n^2 ≤ 6*(v^2+z^2)) (hq : z^2 = q)
    (h : d^2 ≤ 144*n^2/l+j) :
    d^2 ≤ 864*q/l + (864*v^2/l + j) := by
  rw [← hq]
  have h1 := div_le_div_of_nonneg_right hn hl.le
  simp only [div_eq_mul_inv] at h h1 ⊢
  linarith

/-- The numerical implication in cart-finite.md, "A signal grid for
all incoming laws". The interpolation and uniform ordinates are inputs. -/
theorem tested_cell {b x F a c t d : ℝ} (hb : 32 ≤ b) (hx : b ≤ x)
    (ha : -(0.032*b+1/8) ≤ a) (hc : -(0.032*b+1/8) ≤ c)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1/8)
    (hinterp : (1-t)*a + t*c -
      (2 + 4*Real.sqrt (16*b) + 16*b + 3.10/(18*b^2)) * (t*(1-t))*d^2/2 ≤
      F - 3.10*x) :
    3.025 < F/x := by
  have hp : 0 < b := by linarith
  have hs : Real.sqrt (16*b) ≤ 3*b/4 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith⟩
  have hh : (3.10 : ℝ)/(18*b^2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 18*b^2)]
    nlinarith
  have ht1 : 0 ≤ 1-t := by linarith
  have h1 : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have h2 : d^2 ≤ (1/8 : ℝ)^2 := pow_le_pow_left₀ hd hd' _
  have h3 : (2 + 4*Real.sqrt (16*b) + 16*b + 3.10/(18*b^2)) * (t*(1-t))*d^2/2 ≤
      20*b*(1/4)*(1/8)^2/2 := by
    have h4 : 2 + 4*Real.sqrt (16*b) + 16*b + 3.10/(18*b^2) ≤ 20*b := by linarith
    gcongr
  apply (lt_div_iff₀ (hp.trans_le hx)).mpr
  linarith [mul_le_mul_of_nonneg_left ha ht1, mul_le_mul_of_nonneg_left hc ht]

/-- Uniform relative-plus-additive comparison through a minimization.
In cart-barrier.md (41), x and y optimize the actual and mean costs
on the same finite prunings. The additive term is shared across prunings. -/
theorem mean_minima {ι : Type*} (a b : ι → ℝ) (x y : ι) (p e w : ℝ)
    (he : e ≤ 1) (ha : ∀ i, a x ≤ a i) (hb : ∀ i, b y ≤ b i)
    (h : ∀ i, |a i - p - b i| ≤ e*b i + w) :
    |a x - p - b y| ≤ e*b y + w := by
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (h x)).1, mul_le_mul_of_nonneg_left (hb x) (sub_nonneg.mpr he)]
  · linarith [(abs_le.mp (h y)).2, ha y]

/-- Young's inequality in the increment comparison preceding (41)
of cart-barrier.md. The product form avoids division by e. -/
theorem mean_increment {e : ℝ} (he : 0 ≤ e) (x y : ℝ) :
    e*|(x+y)^2-x^2| ≤ e^2*x^2 + (e+1)*y^2 := by
  rw [← abs_of_nonneg he, ← abs_mul]
  rw [abs_of_nonneg he]
  apply abs_le.mpr
  constructor
  · linarith [sq_nonneg (e*x+y), mul_nonneg he (sq_nonneg y)]
  · linarith [sq_nonneg (e*x-y)]

/-- Sum (41) on a finite frontier. The input k represents conditional
means, p the profile times length, d the expected mean-path pruning
cost, h its deterministic comparator and r the interval length. -/
theorem mean_frontier {ι : Type*} [Fintype ι] (k p d h r : ι → ℝ) (e : ℝ)
    (hf : ∀ i, |k i - p i - d i| ≤ e*(r i + h i)) :
    |(∑ i, k i) - (∑ i, p i) - (∑ i, d i)| ≤ e*((∑ i, r i)+(∑ i, h i)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hf i)

/-- An omitted ancestor has its pin at distance v. This converts
the centered signal estimate in cart-barrier.md (53) into the
required separation of the ceiling from the terminal chord. -/
theorem remote_separation {v x s g : ℝ} (hs : 0 ≤ s) (hv : s ≤ v)
    (hx : |x| ≤ 0.30*v)
    (hg : 0.23*(x+v)^2 - 0.25*x^2 -
      (7/3*0.013+0.026)*s*v ≤ g) :
    0.0235*v^2 ≤ g := by
  have hp : 0 ≤ v := hs.trans hv
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hp
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h2
  linarith [mul_le_mul_of_nonneg_right hv hp, sq_nonneg v]

/-- Local Brownian increment required by a large displacement. -/
theorem remote_increment {d s b z : ℝ} (hs : 0 ≤ s) (hd : 0.30*s ≤ d)
    (hb : b ≤ 0.013*s) (hw : 0.23*d^2 ≤ z+1.54*d*b) :
    0.16*d^2 ≤ z := by
  have hp : 0 ≤ d := by linarith
  linarith [mul_le_mul_of_nonneg_left hb hp,
    mul_le_mul_of_nonneg_left hd hp, sq_nonneg d]

/-- At an upper signed cut the payment and both continuation
prices together lie below the stopping bias. -/
theorem remote_bias {x y z u v g : ℝ}
    (hx : x ≤ g/96) (hy : y ≤ u) (hz : z ≤ v)
    (hg : 0 ≤ g) (hc : u+v ≤ g/12 - 3*g/64) :
    x+y+z ≤ g/12 := by
  linarith

/-- Charge a change in the local pin law and pass both remaining
errors using only the genuine law. Inputs are the three comparisons
in the telescoping argument of cart-barrier.md (54). -/
theorem remote_replace {x y z w a b l r : ℝ}
    (ha : |x-y| ≤ a) (hb : |z-w| ≤ b) (hc : |y-z| ≤ l+r) :
    |x-w| ≤ a+b+l+r := by
  obtain ⟨a1,a2⟩ := abs_le.mp ha
  obtain ⟨b1,b2⟩ := abs_le.mp hb
  obtain ⟨c1,c2⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Old and new physical derivatives on the overlap, divided by the
length of the separating interval. Here t is displacement from its
midpoint as a fraction of length and s bounds its absolute chord slope
in the same units. The geometric inputs are in cart-barrier.md. -/
theorem incident_overlap {t s old fresh : ℝ} (ht : -0.25 ≤ t) (hu : t ≤ 0.25)
    (hs : s ≤ 0.028) (ho : 0.37*(0.25+t)-0.025 ≤ old)
    (hn : t ≤ 0 → fresh ≤ s+0.27*t)
    (hp : 0 ≤ t → fresh ≤ s+t*(1-(0.388+2*s)*(1+2*t^2))) :
    fresh ≤ old := by
  rcases le_total t 0 with h|h
  · linarith [hn h]
  have h₂ : t^2 ≤ 0.0625 := by nlinarith
  have hc : 0 ≤ 1-2*t*(1+2*t^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg t)]
  have hk : 0 ≤ 0.186 - 0.888*(t^2 + 0.25*t + 0.0625) := by linarith
  linarith [hp h, mul_nonneg (sub_nonneg.mpr hs) hc, mul_nonneg (sub_nonneg.mpr hu) hk]

/-- Beyond the overlap, compare to the old midpoint when it lies
inside the separating interval, and to the old pin otherwise. -/
theorem incident_far {v gap : ℝ}
    (h : 0.5 ≤ v ∧ 0.207*v^2-0.025*v-0.028 ≤ gap ∨
         0.75 ≤ v ∧ 0.185*v^2-0.025*v-0.028 ≤ gap) :
    0.01125 ≤ gap := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · nlinarith [sq_nonneg (v-0.5)]
  · nlinarith [sq_nonneg (v-0.75)]

/-- A charge on every strict descendant by its cubed length costs at
most the parent's cubed length, by geometric summation with ratio 7/16. -/
theorem incident_children {p : ℝ} (hl : 0.25 ≤ p) (hr : p ≤ 0.75) :
    p^3 + (1-p)^3 ≤ 7/16 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

end OracleCount.Cart.Long
