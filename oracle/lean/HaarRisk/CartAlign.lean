module
public import HaarRisk.CartWindow
public import HaarRisk.CartLong
public import HaarRisk.CartTilt
import Mathlib.Tactic

/-! Last alignment in cart-align.md. The coupling, Gaussian identities
in expectation and passage to the continuum remain on paper. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Align
open Long

/-- Oscillation applied to the whole length and to a piece of length
at least l/4. The latter needs the larger factor 3.7. -/
theorem residual_bounds :
    (17:ℝ)^2 ≤ 112*2.7 ∧ (3.5*(1+0.375/17) : ℝ) < 3.6 ∧
    (3.5*(1+0.375/8.5) : ℝ) < 3.7 ∧
    (0.866:ℝ)^2 ≤ 0.75 ∧ (0.75:ℝ) ≤ 0.867^2 ∧
    (3.7*0.867+3.6*0.75 : ℝ) < 7*0.866 ∧
    (0.573:ℝ) ≤ 0.757^2 ∧ (1.125:ℝ) ≤ 1.061^2 ∧
    ((3.7*0.757+3.6*0.573)*1.061 : ℝ) < 5.2 ∧
    (3.6*1.061 : ℝ) < 3.82 := by norm_num

/-- Exclude a maximizing displacement outside r = 8u. -/
theorem localization :
    (2.7:ℝ)^3 < 20 ∧ (1.64:ℝ)^2 ≤ 2.7 ∧
    (10.58:ℝ)^2 ≤ 112 ∧ (8:ℝ) ≤ 2.829^2 ∧
    (0.5-0.524/(1+0.866) : ℝ) > 0.215 ∧
    (3.6*8/10.58+3.5*(2.829+0.375/1.64) : ℝ) < 13.43 ∧
    (13.43:ℝ) < 0.215*8^2 := by norm_num

/-- Endpoint tests for the convex cost density on a leaf, with
√(t*u) rounded down at each end. -/
theorem pruning :
    (2.42:ℝ)^2 ≤ 2.175*2.7 ∧ (4.84:ℝ)^2 ≤ 8.7*2.7 ∧
    (2.175^2/12+3.5^2/2.175*(1+0.375/2.42)^2 : ℝ) < 8 ∧
    (8.7^2/12+3.5^2/8.7*(1+0.375/4.84)^2 : ℝ) < 8 := by norm_num

/-- The two coefficients of the integrated log derivative. -/
theorem draw_bounds :
    (1/0.2475-1/1.125 : ℝ) ≤ 1.78^2 ∧
    (1.78^2/4 : ℝ) ≤ 0.8 ∧ (0.4*1.78/0.6225 : ℝ) ≤ 1.15 := by norm_num

/-- A shifted window simply redistributes the two length changes as long
as its shift is at most half the incoming length change. -/
theorem exterior (l l' a a' b b' w e : ℝ) (he : 2*|e| ≤ |l-l'|) :
    |(l/2-w-a) - (l'/2+e-w-a')| + |(l/2-w-b) - (l'/2-e-w-b')| ≤
      |l-l'| + |a-a'| + |b-b'| := by
  rw [show l/2-w-a - (l'/2+e-w-a') = (l-l')/2-e-(a-a') by ring,
      show l/2-w-b - (l'/2-e-w-b') = (l-l')/2+e-(b-b') by ring]
  apply (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
  rcases le_total l' l with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he ⊢
    rw [abs_of_nonneg (show 0 ≤ (l-l')/2-e by linarith [le_abs_self e]),
        abs_of_nonneg (show 0 ≤ (l-l')/2+e by linarith [neg_le_abs e])]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he ⊢
    rw [abs_of_nonpos (show (l-l')/2-e ≤ 0 by linarith [neg_le_abs e]),
        abs_of_nonpos (show (l-l')/2+e ≤ 0 by linarith [le_abs_self e])]
    linarith

/-- The two diagonal entries and the off-diagonal entry of the bridge
covariance, multiplied by g. The sites are a distance b apart. -/
theorem bridge (a b d c₁ c₂ : ℝ) :
    c₁^2*a*(b+d) + c₂^2*(a+b)*d - 2*c₁*c₂*a*d =
      a*b*c₁^2 + b*d*c₂^2 + a*d*(c₁-c₂)^2 := by ring

/-- Divide the bridge identity by g*b. Here x = a/g, y = d/g and
extra = a*d*(c₁-c₂)²/(g*b). -/
theorem variance {x y c₁ c₂ extra : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0.79 ≤ x+y) (ht : x+y ≤ 1)
    (h₁ : 1 ≤ c₁^2) (h₂ : 1 ≤ c₂^2)
    (hu : c₁^2 ≤ 1/0.989^2) (hv : c₂^2 ≤ 1/0.989^2)
    (he : 0 ≤ extra) (hf : extra ≤ 0.302^2*1.01/28) :
    0.79 ≤ x*c₁^2 + y*c₂^2 + extra ∧ x*c₁^2 + y*c₂^2 + extra ≤ 1.03 := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ hx, mul_le_mul_of_nonneg_left h₂ hy]
  · linarith [mul_le_mul_of_nonneg_left hu hx, mul_le_mul_of_nonneg_left hv hy]

/-- Bounds entering the conditional Gaussian estimate, for l ≥ 112u,
g ≥ 0.6225s, r ≤ s/16 and |x|/l ≤ 1.02/14. -/
theorem geometry :
    (0.989:ℝ)^2 ≤ 1-4*(1.02/14)^2 ∧
    (4*(1.02/14)/0.989 : ℝ) ≤ 0.296 ∧
    (4*(1.02/14)/0.989^3 : ℝ) ≤ 0.302 ∧
    (4*(1+8*(1.02/14)^2)/0.989^5 : ℝ) ≤ 4.5 ∧
    (1-2*1.01/(16*0.6225) : ℝ) ≥ 0.79 ∧
    (1185 : ℝ)^2 ≤ 112^3 ∧
    (0.5-(2*9*0.302+7.2*4.5)/1185 : ℝ) ≥ 0.46 ∧
    (0.5+4*7/1185 : ℝ) ≤ 0.524 := by norm_num

/-- The smooth difference is the known chord term, the signed shift
and a remainder. Only the remainder needs a symmetric allowance. -/
theorem interval {D K e z M : ℝ} (hk : 0 ≤ 1-K) (hk' : 1-K ≤ 0.524)
    (hz : |z| ≤ M) :
    let a := min 0 D + min 0 (-0.524*e) - M
    let b := max 0 D + max 0 (-0.524*e) + M
    a ≤ 0 ∧ 0 ≤ b ∧ a ≤ D-(1-K)*e+z ∧ D-(1-K)*e+z ≤ b ∧
      b-a = |D|+0.524*|e|+2*M := by
  have hm := (abs_nonneg z).trans hz
  have h := abs_le.mp hz
  dsimp only
  have hab : ∀ x : ℝ, max 0 x - min 0 x = |x| := by
    intro x
    rcases le_total 0 x with h'|h'
    · rw [max_eq_right h', min_eq_left h', abs_of_nonneg h', sub_zero]
    · rw [max_eq_left h', min_eq_right h', abs_of_nonpos h', zero_sub]
  have he : min 0 (-0.524*e) ≤ -(1-K)*e ∧ -(1-K)*e ≤ max 0 (-0.524*e) := by
    rcases le_total 0 e with h'|h'
    · constructor
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by linarith) h')
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h').trans (le_max_left _ _)
    · constructor
      · exact (min_le_left _ _).trans (mul_nonneg_of_nonpos_of_nonpos (by linarith) h')
      · exact (mul_le_mul_of_nonpos_right (by linarith) h').trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith [min_le_left (0:ℝ) D, min_le_left (0:ℝ) (-0.524*e)]
  · linarith [le_max_left (0:ℝ) D, le_max_left (0:ℝ) (-0.524*e)]
  · linarith [min_le_right (0:ℝ) D]
  · linarith [le_max_right (0:ℝ) D]
  · have h' := hab (-0.524*e)
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 0.524)] at h'
    linarith [hab D]

/-- Compare the original tilted scores at x,y. Write δ = y-x,
S = S₁(y)-S₁(x) and D for the change of the smooth difference
from x to y. The transformed second score cannot also win at y. -/
theorem same_cut {δ S D v a b ε : ℝ}
    (hv : 0.989 ≤ v) (ha : a ≤ 0) (hb : 0 ≤ b) (he : 0 < ε)
    (lo : S + (a/0.989-ε)*δ ≤ 0) (hi : S + (b/0.989+ε)*δ ≤ 0)
    (win : 0 ≤ v*S + D)
    (left : δ < 0 → D ≤ a*δ) (right : 0 < δ → D ≤ b*δ) : δ = 0 := by
  rw [sub_mul, div_mul_eq_mul_div] at lo
  rw [add_mul, div_mul_eq_mul_div] at hi
  field_simp at lo hi
  rcases lt_trichotomy δ 0 with h|h|h
  · have hs : S < 0 := by linarith [mul_nonneg_of_nonpos_of_nonpos ha h.le, mul_neg_of_pos_of_neg he h]
    linarith [left h, mul_neg_of_pos_of_neg he h, mul_le_mul_of_nonpos_right hv hs.le]
  · exact h
  · have hs : S < 0 := by linarith [mul_nonneg hb h.le, mul_pos he h]
    linarith [right h, mul_pos he h, mul_le_mul_of_nonpos_right hv hs.le]

/-- Normalized pointwise comparison of the two scaled heights.
Window.maxima passes this to the actual heights. -/
theorem height_error {v v' B B' j j' y P E d : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1/1448) (hp : 0 ≤ P) (he : 0 ≤ E) (hd : 0 ≤ d)
    (hv : |v-v'| ≤ 0.296*P) (hb : |B-B'| ≤ E+3.82*y*P) (hb' : |B'| ≤ 5.2*y)
    (hj : |j| ≤ 1.33) (hj' : |j-j'| ≤ 3.03*d+0.4*P) :
    |(v/2+4*B*j) - (v'/2+4*B'*j')| ≤ 0.17*P+5.4*E+64*y*d := by
  have hu := (Window.products B j B' j').trans (add_le_add
    (mul_le_mul hb hj (abs_nonneg _) (by positivity))
    (mul_le_mul hb' hj' (abs_nonneg _) (by positivity)))
  rw [show v/2+4*B*j-(v'/2+4*B'*j') = (v-v')/2 + 4*(B*j-B'*j') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_mul]
  norm_num
  linarith [mul_le_mul_of_nonneg_right hy' hp, mul_nonneg hy hd]

theorem ratio_error {k k' c c' P E m : ℝ} (hp : 0 ≤ P) (he : 0 ≤ E) (hm : 0 ≤ m)
    (hk : |k-k'| ≤ 0.17*P+5.4*E+64*m) (hk' : |k'| ≤ 0.524)
    (hc : |c| ≤ 1.012) (hc' : |c-c'| ≤ 0.302*P) :
    |k*c-k'*c'| ≤ 0.34*P+5.5*E+65*m := by
  apply (Window.products k c k' c').trans
  linarith [mul_le_mul hk hc (abs_nonneg _) (by positivity),
    mul_le_mul hk' hc' (abs_nonneg _) (by norm_num)]

/-- Width of the prescribed tilt bracket before division by the
geometric lower bound. Lengths in units of s, increments in units of s². -/
theorem width {r P e d E y D : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/16)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hE : 0 ≤ E) (hy : 0 ≤ y)
    (hp : P ≤ 1.15*e+1.33*r*d) (hD : |D| ≤ 1.15*E+5*y*d) :
    |D|+0.524*e+2*(1.01*r*(0.34*P+5.5*E+65*y*d)) ≤
      0.574*e+1.85*E+13.3*y*d+0.92*r^2*d := by
  linarith [mul_le_mul_of_nonneg_left hp hr, mul_le_mul_of_nonneg_right hr' he,
    mul_le_mul_of_nonneg_right hr' hE, mul_le_mul_of_nonneg_right hr' (mul_nonneg hy hd),
    mul_nonneg (sq_nonneg r) hd, mul_nonneg hy hd]

/-- The extra cut is tested against both nearby parabolas. -/
theorem root_point {V d ε M N : ℝ}
    (win : M-0.008 ≤ V-0.25*d^2+ε)
    (herr : ε ≤ 0.005*d^2+0.008) (hM : 0 ≤ M) (hN : V-0.20*d^2 ≤ N)
    (href : V-0.255*d^2 ≤ M) :
    0.045*d^2 ≤ N-M+0.016 ∧ |V| ≤ M+0.255*d^2+0.032 := by
  constructor
  · linarith
  · rw [abs_le]
    constructor <;> linarith [sq_nonneg d]

/-- With M and N the expected maxima on the fixed window, derive
the indicated second and first moment budgets of §5. -/
theorem root_moments {M N d₂ E : ℝ}
    (hm : M ≤ 0.725^2/(4*0.255)+3/(4*0.725)) (hn : N ≤ 1.085*M)
    (hd : 0.045*d₂ ≤ N-M+0.016) (he : E ≤ M+0.255*d₂+0.032) :
    d₂ ≤ 3.3 ∧ d₂ ≤ 1.9^2 ∧ E ≤ 2.5 := by
  have hh : M ≤ 1.55 := by linarith
  have h : d₂ ≤ 3.3 := by linarith
  exact ⟨h, by linarith, by linarith⟩

/-- Budget in units of 1/R. Tail probabilities and expectation
estimates up to first failure are inputs. b = √h. -/
theorem accumulate {u h b T draw shift other stale : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hb : 4.4*b ≤ h)
    (ht : 0 ≤ T) (ht' : T ≤ 128*u)
    (hdraw : draw ≤ 3.8*(1.95*h+23*0.3025*b))
    (hshift : shift ≤ 4.45*0.574*1.9*T)
    (hother : other ≤ 4.45*(1.85*2.5*h+13.3*1.9*0.3025*u+0.92*1.9*u))
    (hstale : stale ≤ T) :
    shift ≤ 4.86*T ∧ draw+shift+other+stale ≤ 35*h+800*u := by
  constructor <;> linarith

/-- The input u is a rational upper bound on the cube root of log₂ R. -/
def score (h : ℕ) (u : ℝ) := 10*((35*h+800*u)/2^h)+40/(2^h)^6
def risk (h : ℕ) (u : ℝ) := 37*u^2*((35*h+800*u)/2^h)+10^4/(2^h)^3

theorem budgets :
    (21/20 : ℝ)^5 < (2*0.55)^3 ∧
    (20:ℝ) < 2.72^3 ∧ score 20 2.72/(1-0.55) < 0.062 ∧
    (28:ℝ) < 3.04^3 ∧ score 28 3.04/(1-0.55) < 0.0003 ∧
    (26:ℝ) < 2.97^3 ∧ risk 26 2.97/(1-0.55) < 0.036 ∧
    (31:ℝ) < 3.15^3 ∧ risk 31 3.15/(1-0.55) < 0.002 := by
  norm_num [score, risk]

/-- Conditional certificate at R = 2^20. In particular this does
not supply the starting lower bound or the Gaussian drop estimate. -/
theorem branch_gap {B C : ℕ → Phase → ℝ}
    (hstart : ∀ s, 3.08 ≤ B 0 s)
    (hdrop : ∀ n s, B n s - B (n+1) s ≤ score 20 2.72*0.55^n)
    (hcost : ∀ n s, B n s ≤ C n s) :
    ∃ ε > 0, ∀ n s, 3.018 + ε ≤ C n s := by
  have h := finite_certificate (c := 3.018) (by norm_num [score]) (by norm_num)
    (by norm_num) hdrop (fun _ : Unit => Set.univ) (fun _ => 3.08)
    (fun s => ⟨(), Set.mem_univ s⟩) (fun _ s _ => hstart s)
    (by intro i; linarith [budgets.2.2.1])
  obtain ⟨ε, he, hb⟩ := h
  exact ⟨ε, he, fun n s => (hb n s).trans (hcost n s)⟩

end OracleCount.Cart.Align
