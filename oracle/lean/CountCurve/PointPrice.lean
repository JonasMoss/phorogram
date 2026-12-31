import CountCurve.Signed
import BrownianRange.Drift

/-! # The noise and the cross term of a bin, seen from each of its points

Fix a point t of a bin [a,b]. The increment over [a,b] is at most the largest rise of the path on
both sides of t above a line of slope d, plus d (b-a). So the excess of the noise of the bin over a
price, divided by the length of the bin, is at most a function of t and the path alone. No grid of
cuts is needed. See oracle/notes/count-optimism.md, "An explicit range". -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local BrownianRange

/-- The rise of σW through t above lines of slope d. -/
def climb (σ d T t : ℝ) (W : Path) : ℝ := dmax (look (-σ) t W) d t + dmax (ahead σ t W) d (T-t)

/-- The rise of σW on both sides of t above lines of slope d. -/
def side (σ d T t : ℝ) (W : Path) : ℝ := dmax (look σ t W) d t + dmax (ahead σ t W) d (T-t)

theorem look_cont (σ t : ℝ) (W : Path) : Continuous (look σ t W) := by unfold look; fun_prop

theorem ahead_cont (σ t : ℝ) (W : Path) : Continuous (ahead σ t W) := by unfold ahead; fun_prop

variable {a b t T d σ θ r : ℝ}

theorem look_le (W : Path) (σ d : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) :
    σ*(W a - W t) ≤ dmax (look σ t W) d t + d*(t-a) := by
  have := le_dmax (look_cont σ t W) d (s := t-a) (L := t) (by linarith) (by linarith)
  simpa [look] using this

theorem ahead_le (W : Path) (σ d : ℝ) (htb : t ≤ b) (hb : b ≤ T) :
    σ*(W b - W t) ≤ dmax (ahead σ t W) d (T-t) + d*(b-t) := by
  have := le_dmax (ahead_cont σ t W) d (s := b-t) (L := T-t) (by linarith) (by linarith)
  simpa [ahead] using this

theorem climb_le (W : Path) (σ d : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ T) :
    σ*(W b - W a) ≤ climb σ d T t W + d*(b-a) := by
  have h1 := look_le W (-σ) d ha hat
  have h2 := ahead_le W σ d htb hb
  unfold climb; linarith

theorem side_le (W : Path) (σ d : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ T) :
    σ*(W a - W t) + σ*(W b - W t) ≤ side σ d T t W + d*(b-a) := by
  have h1 := look_le W σ d ha hat
  have h2 := ahead_le W σ d htb hb
  unfold side; linarith

theorem climb_nonneg (W : Path) (σ d : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) : 0 ≤ climb σ d T t W :=
  add_nonneg (dmax_nonneg (look_cont _ _ _) (by simp [look]) d ht)
    (dmax_nonneg (ahead_cont _ _ _) (by simp [ahead]) d (by linarith))

theorem side_nonneg (W : Path) (σ d : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) : 0 ≤ side σ d T t W :=
  add_nonneg (dmax_nonneg (look_cont _ _ _) (by simp [look]) d ht)
    (dmax_nonneg (ahead_cont _ _ _) (by simp [ahead]) d (by linarith))

theorem climb_cont (σ d T : ℝ) : Continuous fun p : ℝ × Path => climb σ d T p.1 p.2 := by
  refine Continuous.add ?_ ?_
  · refine dmax_continuous (F := fun (p : ℝ × Path) => look (-σ) p.1 p.2) ?_ (by fun_prop) _
    unfold look Function.uncurry; fun_prop
  · refine dmax_continuous (F := fun (p : ℝ × Path) => ahead σ p.1 p.2) ?_ (by fun_prop) _
    unfold ahead Function.uncurry; fun_prop

theorem side_cont (σ d T : ℝ) : Continuous fun p : ℝ × Path => side σ d T p.1 p.2 := by
  refine Continuous.add ?_ ?_
  · refine dmax_continuous (F := fun (p : ℝ × Path) => look σ p.1 p.2) ?_ (by fun_prop) _
    unfold look Function.uncurry; fun_prop
  · refine dmax_continuous (F := fun (p : ℝ × Path) => ahead σ p.1 p.2) ?_ (by fun_prop) _
    unfold ahead Function.uncurry; fun_prop

/-! ### The noise -/

/-- A parabola below an exponential. -/
theorem square_exp (z : ℝ) : z^2 - 4.7^2 ≤ 3.2*Real.exp (3.2*(z - 5.02)) ∨ z < 0 := by
  rcases lt_or_ge z 0 with hz | hz
  · exact .inr hz
  refine .inl ?_
  rcases le_or_gt z 4.7 with h | h
  · have := Real.exp_pos (3.2*(z - 5.02))
    nlinarith
  have h1 := Real.add_one_le_exp (3.2*(z - 5.02)/2)
  have h2 : (3.2*(z - 5.02)/2 + 1)^2 ≤ Real.exp (3.2*(z - 5.02)) := by
    have e : Real.exp (3.2*(z - 5.02)) = Real.exp (3.2*(z - 5.02)/2)^2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e]
    exact pow_le_pow_left₀ (by linarith) h1 2
  nlinarith [sq_nonneg (z - 5.02 + 0.0139)]

/-- The weight of a rise x in units of the root of the length. -/
def heavy (x : ℝ) : ℝ := 3.2*Real.exp (3.2*(x - 3.093))

theorem heavy_pos (x : ℝ) : 0 < heavy x := by unfold heavy; positivity

/-- The two ends of a dyadic range of lengths decide. -/
theorem heavy_ge {x y : ℝ} (hx : 0 ≤ x) (h1 : 1/2 ≤ y) (h2 : y ≤ 1) :
    (x*y + 1.927)^2 - 4.7^2*y ≤ heavy x := by
  have h0 := heavy_pos x
  have e1 : (x + 1.927)^2 - 4.7^2 ≤ heavy x := by
    rcases square_exp (x + 1.927) with h | h
    · unfold heavy
      have : 3.2*(x + 1.927 - 5.02) = 3.2*(x - 3.093) := by ring
      rwa [this] at h
    · linarith
  have e2 : (x*(1/2) + 1.927)^2 - 4.7^2*(1/2) ≤ heavy x := by
    rcases le_or_gt x 2.78 with h | h
    · nlinarith
    · nlinarith
  have h3 : 0 ≤ x^2*((1-y)*(y-1/2)) :=
    mul_nonneg (sq_nonneg x) (mul_nonneg (by linarith) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left e1 (show 0 ≤ 2*y-1 by linarith),
    mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2-2*y by linarith)]

/-- **The noise of a bin of length between h and 2h**, less a price u, divided by the length. -/
theorem noise_point (W : Path) {h u : ℝ} (hh : 0 < h) (hu : 1.9*4.7^2 ≤ u) (ha : 0 ≤ a)
    (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ T) (h1 : h ≤ b-a) (h2 : b-a ≤ 2*h) :
    (1.9*noise W (a,b) - u)/(b-a) ≤ 1.9/h*(heavy (climb 1 (1.927/√h) T t W/√h) +
      heavy (climb (-1) (1.927/√h) T t W/√h)) := by
  have hq : 0 < √h := Real.sqrt_pos.2 hh
  have hq2 : √h^2 = h := Real.sq_sqrt hh.le
  have hL : 0 < b-a := by linarith
  have key : ∀ σ : ℝ, 0 ≤ σ*(W b - W a) → (σ*(W b - W a))^2 = (W b - W a)^2 →
      (1.9*noise W (a,b) - u)/(b-a) ≤ 1.9/h*heavy (climb σ (1.927/√h) T t W/√h) := by
    intro σ hσ hσ2
    have r0 := climb_nonneg W σ (1.927/√h) (T := T) (t := t) (by linarith) (by linarith)
    have r1 := climb_le W σ (1.927/√h) ha hat htb hb
    set R := climb σ (1.927/√h) T t W
    have e := heavy_ge (x := R/√h) (y := h/(b-a)) (by positivity)
      (by rw [le_div_iff₀ hL]; linarith) (by rw [div_le_one hL]; exact h1)
    have h3 := pow_le_pow_left₀ hσ r1 2
    rw [hσ2] at h3
    have e2 : (R + 1.927/√h*(b-a))^2/(b-a)^2 * h = (R/√h*(h/(b-a)) + 1.927)^2 := by
      have : R + 1.927/√h*(b-a) = (R/√h*(h/(b-a)) + 1.927)*((b-a)/√h) := by
        have := hq.ne'
        have := hL.ne'
        field_simp
        linear_combination R*hq2
      rw [this, mul_pow, div_pow, hq2]
      have := hL.ne'
      field_simp
    have h4 : (W b - W a)^2/(b-a)^2*h ≤ (R/√h*(h/(b-a)) + 1.927)^2 := by
      rw [← e2]; gcongr
    have h5 : (1.9*noise W (a,b) - u)/(b-a) ≤
        1.9/h*((W b - W a)^2/(b-a)^2*h - 4.7^2*(h/(b-a))) := by
      have : 1.9/h*((W b - W a)^2/(b-a)^2*h - 4.7^2*(h/(b-a))) =
          (1.9*noise W (a,b) - 1.9*4.7^2)/(b-a) := by
        have := hL.ne'
        simp only [noise]; field_simp
      rw [this]; gcongr
    exact h5.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have p1 := heavy_pos (climb 1 (1.927/√h) T t W/√h)
  have p2 := heavy_pos (climb (-1) (1.927/√h) T t W/√h)
  have hc : (0:ℝ) < 1.9/h := by positivity
  rcases le_total 0 (W b - W a) with h | h
  · refine (key 1 (by linarith) (by ring)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  · refine (key (-1) (by linarith) (by ring)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le

end OracleCount.CountCurve
