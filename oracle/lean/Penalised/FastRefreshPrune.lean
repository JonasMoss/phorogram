module
public import Penalised.FastRefreshCut
import Mathlib.Tactic

/-! A cut trapped in a small cell forces a two-sided lower barrier at every tested grid point. This is the deterministic implication behind the pruning test. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshPrune
open Real MeasureTheory Set Filter Topology PressureGrid PressureGaussian RefreshCut
open scoped Classical

variable {m : ℕ} {A : Grid m} {z : Vec m} {a b c h l r t x y : ℝ}

def noise (A : Grid m) (z : Vec m) (x : ℝ) :=
  √A.step * ∑ i, if ((i.val:ℝ)+1)*A.step ≤ x then z i else 0

theorem path_eq (A : Grid m) (z : Vec m) (t x : ℝ) :
    path A (t • z) x = √6*x^2/2 + t*noise A z x := by
  unfold path noise
  rw [mul_left_comm t,Finset.mul_sum _ _ t]
  simp [mul_ite]

theorem chord_bound (ht : 1/2 ≤ r-l)
    (hn : |t*(noise A z r - noise A z l)| ≤ 1/8) :
    |chord (path A (t • z)) l r - √6*(r+l)/2| ≤ 1/4 := by
  have h : 0 < r-l := by linarith
  rw [chord,path_eq,path_eq,div_sub' h.ne',abs_div,abs_of_pos h,div_le_iff₀ h]
  exact abs_le.mpr (by constructor <;> linarith only [ht,abs_le.mp hn])

theorem increasing (hl : 1/2 ≤ c-l) (hr : 1/2 ≤ r-c)
    (h₁ : |t*(noise A z c - noise A z l)| ≤ 1/8)
    (h₂ : |t*(noise A z r - noise A z c)| ≤ 1/8) :
    chord (path A (t • z)) l c < chord (path A (t • z)) c r := by
  have hu : 2 ≤ √6 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h := mul_le_mul hu (show 1 ≤ r-l by linarith) (by norm_num) (by positivity)
  linarith only [h,(abs_le.mp (chord_bound hl h₁)).2,(abs_le.mp (chord_bound hr h₂)).1]

def excess (A : Grid m) (z : Vec m) (t l c r : ℝ) :=
  (chord (path A (t • z)) l c + chord (path A (t • z)) c r)/2 - √6*c

theorem moved (hm : Move A (t • z) l c r y)
    (hi : chord (path A (t • z)) l c < chord (path A (t • z)) c r) :
    excess A z t l c r * (y-c) ≤ √6/2*(y-c)^2 + t*(noise A z y-noise A z c) := by
  have h := hm.line hi
  rw [path_eq A z t y,path_eq A z t c] at h
  unfold excess
  linarith only [h]

def drift (a b t : ℝ) := (√6/2*a^2 + t*b)/(t*a)

theorem tilt (ha : 0 < a) (ht : 0 < t)
    (hi : chord (path A (t • z)) l c < chord (path A (t • z)) c r)
    (hm : Move A (t • z) l c r (c-a)) (hp : Move A (t • z) l c r (c+a))
    (h₁ : noise A z (c-a)-noise A z c ≤ b) (h₂ : noise A z (c+a)-noise A z c ≤ b) :
    |excess A z t l c r| ≤ t * drift a b t := by
  rw [drift,← mul_div_assoc,le_div_iff₀ (by positivity),mul_left_comm]
  rw [mul_le_mul_iff_right₀ ht]
  have h := moved hm hi
  have h' := moved hp hi
  rw [show |excess A z t l c r| * a = |excess A z t l c r * a| by rw [abs_mul,abs_of_pos ha],abs_le]
  constructor <;> linarith only [h,h',mul_le_mul_of_nonneg_left h₁ ht.le,
    mul_le_mul_of_nonneg_left h₂ ht.le]

/-- If the winning cut c lies in the node at x of width h, every
tested point y must clear this barrier based only on W(y) and W(x).
The small increment to x and the two upper bounds at distance a are
the only stochastic inputs. -/
theorem barrier {u : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hb : 0 ≤ b) (hh : h ≤ a)
    (hx : |x-c| ≤ h) (hy : |y-x| ≤ a)
    (hi : chord (path A (t • z)) l c < chord (path A (t • z)) c r)
    (hm : Move A (t • z) l c r (c-a)) (hp : Move A (t • z) l c r (c+a))
    (hY : Move A (t • z) l c r y)
    (h₁ : noise A z (c-a)-noise A z c ≤ b) (h₂ : noise A z (c+a)-noise A z c ≤ b)
    (h₃ : noise A z x-noise A z c ≤ u) :
    -(u + 3*drift a b t * (h + |y-x|)) ≤ noise A z y - noise A z x := by
  have hd : 0 ≤ drift a b t := by unfold drift; positivity
  have h₄ : √6/2*a ≤ t * drift a b t := by
    unfold drift
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg t) hb]
  have hz : |y-c| ≤ h + |y-x| := by
    rw [show y-c = x-c+(y-x) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left hx _)
  have hbar : √6/2*(y-c)^2 ≤ 2*t*drift a b t*|y-c| := by
    have hu : √6/2*|y-c| ≤ 2*t*drift a b t := by
      linarith only [h₄,mul_le_mul_of_nonneg_left (show |y-c| ≤ 2*a by
        linarith only [hz,hh,hy]) (by positivity : 0 ≤ √6/2)]
    have he := mul_le_mul_of_nonneg_right hu (abs_nonneg (y-c))
    rw [mul_assoc (√6/2),← sq,sq_abs] at he
    exact he
  have hw := mul_le_mul_of_nonneg_right (tilt ha ht hi hm hp h₁ h₂) (abs_nonneg (y-c))
  rw [← abs_mul] at hw
  apply le_of_mul_le_mul_left _ ht
  linarith only [moved hY hi,(abs_le.mp hw).1,hbar,mul_le_mul_of_nonneg_left h₃ ht.le,
    mul_le_mul_of_nonneg_left hz (mul_nonneg ht.le hd)]

/-- The form used at a dyadic level in the two-sided pruning test. -/
theorem test {M : ℝ} (ha : 0 < a) (ht : 0 < t) (hM : 0 ≤ M) (hh : h ≤ a)
    (hx : |x-c| ≤ h) (hy : |y-x| ≤ a)
    (hs : √6/2*a^2 ≤ t * (M * √a))
    (hl : 1/2 ≤ c-l) (hr : 1/2 ≤ r-c)
    (hl' : |t*(noise A z c - noise A z l)| ≤ 1/8)
    (hr' : |t*(noise A z r - noise A z c)| ≤ 1/8)
    (hm : Move A (t • z) l c r (c-a)) (hp : Move A (t • z) l c r (c+a))
    (hY : Move A (t • z) l c r y)
    (h₁ : noise A z (c-a)-noise A z c ≤ M * √a)
    (h₂ : noise A z (c+a)-noise A z c ≤ M * √a)
    (h₃ : noise A z x-noise A z c ≤ M * √h) :
    -(7*M*(√h + |y-x| / √a)) ≤ noise A z y-noise A z x := by
  have hh' := (abs_nonneg _).trans hx
  refine le_trans ?_ (barrier ha ht (by positivity) hh hx hy
    (increasing hl hr hl' hr') hm hp hY h₁ h₂ h₃)
  have hd : drift a (M * √a) t ≤ 2*M / √a := by
    unfold drift
    apply (div_le_iff₀ (by positivity : 0 < t*a)).mpr
    refine (show √6/2*a^2 + t*(M*√a) ≤ 2*t*(M*√a) by linarith only [hs]).trans_eq ?_
    field_simp
    nlinarith [sq_sqrt ha.le]
  have hb : h/√a ≤ √h := by
    rw [div_le_iff₀ (by positivity)]
    simpa only [← sq,sq_sqrt hh'] using mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt hh) (sqrt_nonneg h)
  have hc := mul_le_mul_of_nonneg_right hd (add_nonneg hh' (abs_nonneg (y-x)))
  rw [div_mul_eq_mul_div,mul_div_assoc,add_div] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hb hM,mul_nonneg hM (sqrt_nonneg h),
    mul_nonneg hM (show 0 ≤ |y-x|/√a by positivity)]

end OracleCount.Penalised.Extreme.Fast.RefreshPrune
