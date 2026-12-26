module

public import Penalised.Tilt
import Mathlib.Tactic

/-! Deterministic pinning of a middle cut. Tangents to the perspective
of the square give a finite-difference proof with explicit constants. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def tent (c t : ℝ) := max (3/2 - |t-c|) 0

def pairFit (y : ℝ → ℝ) (a x b : ℝ) :=
  (y x - y a)^2 / (x-a) + (y x - y b)^2 / (b-x)

private theorem perspective (v u l k m : ℝ) (hl : 0 < l) (hk : 0 < k)
    (hm : m = u/l) :
    u^2/l + 2*m*(v-u) - m^2*(k-l) ≤ v^2/k := by
  subst m
  have h := sq_nonneg (v*l-u*k)
  field_simp
  linarith

private theorem slope_bounds {u l : ℝ} (hu : 11/8 ≤ u) (hu' : u ≤ 13/8)
    (hl : 23/16 ≤ l) (hl' : l ≤ 25/16) :
    4/5 ≤ u/l ∧ u/l ≤ 6/5 := by
  have hp : 0 < l := by linarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

private theorem cone_gain {m n d z : ℝ} (hm : 4/5 ≤ m ∧ m ≤ 6/5)
    (hn : 4/5 ≤ n ∧ n ≤ 6/5) (hz : |d|/3 ≤ z) :
    |d|/3 ≤ 2*m*z - m^2*d + 2*n*z + n^2*d := by
  have hs : 8/5 ≤ m+n := by linarith
  have hd : |(n-m)*d| ≤ (2/5)*|d| := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have ha : 4/15 * |d| ≤ 2*z + (n-m)*d := by linarith [(abs_le.mp hd).1]
  have h := mul_le_mul hs ha (mul_nonneg (by norm_num) (abs_nonneg d)) (by linarith)
  linarith [abs_nonneg d]

/-- The three knots are in the kink neighbourhoods. The cone at τ improves the
two-bin score by at least one third of the displacement in normalised units. -/
theorem pin_gain {a x b τ c r : ℝ} {y : ℝ → ℝ} (hr : r ≤ 1/32)
    (ha : |a-(c-3/2)| ≤ r) (hx : |x-c| ≤ r) (hb : |b-(c+3/2)| ≤ r)
    (ht : |τ-c| ≤ r)
    (hclose : ∀ t : ℝ, |t-c| ≤ 2 → |y t - tent c t| ≤ 1/32)
    (hpeak : ∀ t : ℝ, |t-c| ≤ r → |τ-t|/3 ≤ y τ - y t) :
    pairFit y a x b + |τ-x|/3 ≤ pairFit y a τ b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hx' := abs_le.mp hx
  have ht' := abs_le.mp ht
  have he (t : ℝ) (h : |t-c| ≤ 2) (h' : 3/2-1/32 ≤ |t-c|) :
      -(1/32) ≤ y t ∧ y t ≤ 1/16 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hclose t h)
    have h₀ : 0 ≤ tent c t := le_max_right _ _
    have h₁ : tent c t ≤ 1/32 := max_le (by linarith) (by norm_num)
    constructor <;> linarith
  have ya := he a (by rw [abs_le]; constructor <;> linarith)
    (by linarith [neg_le_abs (a-c)])
  have yb := he b (by rw [abs_le]; constructor <;> linarith)
    (by linarith [le_abs_self (b-c)])
  have yx := abs_le.mp (hclose x (by linarith))
  rw [tent, max_eq_left (by linarith : 0 ≤ 3/2 - |x-c|)] at yx
  let m := (y x - y a) / (x-a)
  let n := (y x - y b) / (b-x)
  have hm : 4/5 ≤ m ∧ m ≤ 6/5 :=
    slope_bounds (by linarith) (by linarith [abs_nonneg (x-c)]) (by linarith) (by linarith)
  have hn : 4/5 ≤ n ∧ n ≤ 6/5 :=
    slope_bounds (by linarith) (by linarith [abs_nonneg (x-c)]) (by linarith) (by linarith)
  have p := perspective (y τ - y a) (y x - y a) (x-a) (τ-a) m (by linarith) (by linarith) rfl
  have q := perspective (y τ - y b) (y x - y b) (b-x) (b-τ) n (by linarith) (by linarith) rfl
  unfold pairFit
  linarith only [p, q, cone_gain hm hn (hpeak x hx)]

/-- Subtracting an arbitrary affine trend and dividing by a positive amplitude
does not change the comparison between two candidate middle cuts. -/
private theorem affine_bin (M A u v L : ℝ) (hL : 0 < L) :
    (M*v - M*u + A*L)^2/L =
      M^2*((v-u)^2/L) + 2*M*A*(v-u) + A^2*L := by
  field_simp
  ring

private theorem affine_pair {W : Path} {θ p M A B a x b : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t, observation W θ t = M * y t + A*t + B)
    (hl : a < x) (hr : x < b) :
    total (score W θ p) [(a,x),(x,b)] =
      M^2 * pairFit y a x b + 2*M*A*(y b-y a) + A^2*(b-a) - 2*p := by
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    score, hy, pairFit]
  rw [show M*y x + A*x + B - (M*y a + A*a + B) = M*y x - M*y a + A*(x-a) by ring,
      show M*y b + A*b + B - (M*y x + A*x + B) = M*y b - M*y x + A*(b-x) by ring,
      affine_bin M A _ _ _ (sub_pos.mpr hl), affine_bin M A _ _ _ (sub_pos.mpr hr),
      show (y b - y x)^2 = (y x - y b)^2 by ring]
  ring

/-- Conditional on the neighbouring cuts having been localised, every global
surrogate minimiser uses precisely the cone peak as its middle cut.
The same surrounding lists are used for the comparison, even when their
endpoints or the window centre depend on the path. -/
theorem surrogate_middle_forced {W : Path} {θ p q M A B a x b τ c r L R : ℝ}
    {y : ℝ → ℝ} {left right : List Bin} (hq : q < 1) (hM : 0 < M)
    (hy : ∀ t, observation W (θ/(1-q)) t = M * y t + A*t + B)
    (hr : r ≤ 1/32)
    (ha : |a-(c-3/2)| ≤ r) (hx : |x-c| ≤ r) (hb : |b-(c+3/2)| ≤ r)
    (ht : |τ-c| ≤ r)
    (hclose : ∀ t : ℝ, |t-c| ≤ 2 → |y t - tent c t| ≤ 1/32)
    (hpeak : ∀ t : ℝ, |t-c| ≤ r → |τ-t|/3 ≤ y τ - y t)
    (hl : Tiles L a left) (hright : Tiles b R right)
    (hopt : ∀ l, Tiles L R l →
      total (surrogate W θ p q) (left ++ [(a,x),(x,b)] ++ right) ≤
      total (surrogate W θ p q) l) : x = τ := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hx' := abs_le.mp hx
  have ht' := abs_le.mp ht
  have tx : Tiles a b [(a,x),(x,b)] :=
    .cons (by linarith) (.cons (by linarith) (.nil _))
  have tt : Tiles a b [(a,τ),(τ,b)] :=
    .cons (by linarith) (.cons (by linarith) (.nil _))
  have t := (hl.join tt).join hright
  have hh := (((hl.join tx).join hright).surrogate_le_iff t W θ p hq).mp (hopt _ t)
  have ea : ∀ l k, total (score W (θ/(1-q)) (p/(1-q))) (l ++ k) =
      total (score W (θ/(1-q)) (p/(1-q))) l +
      total (score W (θ/(1-q)) (p/(1-q))) k := by
    intros; simp [total]
  simp only [ea, add_le_add_iff_left, add_le_add_iff_right] at hh
  rw [affine_pair hy (by linarith) (by linarith),
      affine_pair hy (by linarith) (by linarith)] at hh
  have hd : pairFit y a τ b ≤ pairFit y a x b :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hM)).mp (by linarith only [hh])
  have hg := pin_gain hr ha hx hb ht hclose hpeak
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp (show |τ-x| ≤ 0 by linarith only [hg,hd]))).symm

end OracleCount.Penalised.Local
