import WindowCuts.PathStep
import WindowCuts.CartPath

/-! # The mean of the errors -/

open MeasureTheory Set
open ProbabilityTheory hiding moment
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)
open Penalised.Extreme.Fast.WienerClock (amp amp_int amp_avg moment nonneg)

variable {ε l s r b x y : ℝ}

/-- The mean square of an increment. -/
theorem inc_two (hx : 0 ≤ x) (h : x < y) : Integrable (fun W : Path => (W y - W x)^2) wiener ∧
    ∫ W : Path, (W y - W x)^2 ∂wiener = y-x := by
  have h0 := inc_sq hx h
  have e : (fun W : Path => (W y - W x)^2) = fun W => (y-x)*((W y - W x)^2/(y-x)) := by
    ext W; have := (sub_pos.mpr h).ne'; field_simp
  rw [e]
  exact ⟨h0.1.const_mul _, by rw [integral_const_mul, h0.2, mul_one]⟩

theorem amp_two (hx : 0 ≤ x) (hb : 0 < b) : Integrable (fun W => amp x b W^2) wiener ∧
    ∫ W, amp x b W^2 ∂wiener = b*moment 2 := ⟨amp_int hx hb 2, by rw [amp_avg hx hb, Real.sq_sqrt hb.le]⟩

/-- A constant for the mean square of `move`. -/
def mov : ℝ := 16*(576*moment 2+4)

theorem moment_nonneg : 0 ≤ moment 2 := integral_nonneg fun W => sq_nonneg _

theorem mov_pos : 0 < mov := by unfold mov; linarith [moment_nonneg]

theorem move_meas (hs : 0 ≤ s) (hb : 0 < b) (hr : 64*b ≤ r) : AEStronglyMeasurable (move ε s r b) wiener := by
  have m {x : ℝ} (hx : 0 ≤ x) : AEStronglyMeasurable (amp x (2*b)) wiener := by
    have := (amp_int hx (by linarith : 0 < 2*b) 1).aestronglyMeasurable
    simpa only [pow_one] using this
  have e (x y : ℝ) : Measurable fun W : Path => |W x - W y| := by fun_prop
  unfold move
  exact ((((((m (le_max_right _ _)).add (m (by linarith))).add (m (by linarith))).const_mul 2)).add
    (((e _ _).aestronglyMeasurable.add (e _ _).aestronglyMeasurable).const_mul ε)).const_mul _

/-- **The movement of the path in the short windows is small.** -/
theorem move_sq (hε : 0 ≤ ε) (hl : ε ≤ 1) (hs : 0 ≤ s) (hr : r ≤ l) (hb : b = 4*ε*l) (hb0 : 0 < b) (hbr : 64*b ≤ r) :
    Integrable (fun W => move ε s r b W^2) wiener ∧ ∫ W, move ε s r b W^2 ∂wiener ≤ mov*(ε*l/r) := by
  have r0 : 0 < r := by linarith
  have d0 : 0 < 2*b := by linarith
  have a1 := amp_two (le_max_right (s-b) 0) d0
  have a2 := amp_two (x := s+r/2-b) (by linarith) d0
  have a3 := amp_two (x := s+r-b) (by linarith) d0
  have i1 := inc_two (x := s+b) (y := s+r/2-b) (by linarith) (by linarith)
  have i2 := inc_two (x := s+r/2+b) (y := s+r-b) (by linarith) (by linarith)
  set F : Path → ℝ := fun W => 16/r*(24*(amp (max (s-b) 0) (2*b) W^2 + amp (s+r/2-b) (2*b) W^2 + amp (s+r-b) (2*b) W^2) +
    4*ε^2*((W (s+r/2-b) - W (s+b))^2 + (W (s+r-b) - W (s+r/2+b))^2))
  have hF : Integrable F wiener := ((((a1.1.add a2.1).add a3.1).const_mul 24).add ((i1.1.add i2.1).const_mul (4*ε^2))).const_mul _
  have le (W : Path) : move ε s r b W^2 ≤ F W := by
    simp only [move, F]
    set x := amp (max (s-b) 0) (2*b) W
    set y := amp (s+r/2-b) (2*b) W
    set z := amp (s+r-b) (2*b) W
    set u := W (s+r/2-b) - W (s+b)
    set v := W (s+r-b) - W (s+r/2+b)
    have e : (4/√r)^2 = 16/r := by rw [div_pow, Real.sq_sqrt r0.le]; norm_num
    rw [mul_pow, e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (2*(x+y+z)+ε*(|u|+|v|))^2 ≤ 2*(2*(x+y+z))^2+2*(ε*(|u|+|v|))^2 := by
      nlinarith [sq_nonneg (2*(x+y+z)-ε*(|u|+|v|))]
    have h2 : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]
    have h3 : (|u|+|v|)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (|u|-|v|), sq_abs u, sq_abs v]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
    nlinarith
  have im : Integrable (fun W => move ε s r b W^2) wiener :=
    hF.mono' ((move_meas hs hb0 hbr).pow 2) (ae_of_all _ fun W => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact le W)
  refine ⟨im, (integral_mono im hF le).trans ?_⟩
  have e : ∫ W, F W ∂wiener = 16/r*(24*(2*b*moment 2+2*b*moment 2+2*b*moment 2) +
      4*ε^2*((s+r/2-b-(s+b))+(s+r-b-(s+r/2+b)))) := by
    simp only [F]
    have j0 := integral_add (((a1.1.add a2.1).add a3.1).const_mul 24) ((i1.1.add i2.1).const_mul (4*ε^2))
    simp only [Pi.add_apply] at j0
    rw [integral_const_mul, j0, integral_const_mul, integral_const_mul]
    have j1 := integral_add (a1.1.add a2.1) a3.1
    have j2 := integral_add a1.1 a2.1
    simp only [Pi.add_apply] at j1
    rw [j1, j2, a1.2, a2.2, a3.2, integral_add i1.1 i2.1, i1.2, i2.2]
  rw [e]
  have m0 := moment_nonneg
  have h1 : 24*(2*b*moment 2+2*b*moment 2+2*b*moment 2) + 4*ε^2*((s+r/2-b-(s+b))+(s+r-b-(s+r/2+b))) ≤
      (576*moment 2+4)*(ε*l) := by
    have : ε^2*r ≤ ε*l := by
      have : ε*r ≤ 1*l := mul_le_mul hl hr r0.le zero_le_one
      nlinarith
    have : 0 ≤ ε^2*b := by positivity
    rw [show 24*(2*b*moment 2+2*b*moment 2+2*b*moment 2) = 576*moment 2*(ε*l) by rw [hb]; ring]
    nlinarith
  calc _ ≤ 16/r*((576*moment 2+4)*(ε*l)) := by gcongr
    _ = _ := by unfold mov; ring

/-- A constant for the errors, for bins of length at most l. -/
def con (l : ℝ) : ℝ := big l*(2+2*mov*(1+l)) + 32*(1+l)^3

theorem big_pos (hl : 0 < l) : 0 < big l := by unfold big; positivity

theorem con_pos (hl : 0 < l) : 0 < con l := by
  have := big_pos hl
  have := mov_pos
  unfold con; positivity

/-- The errors of a node in the mean. -/
theorem errors (hε : 0 < ε) (hl : ε ≤ 1) (hs : 0 ≤ s) (hr : r ≤ l) (hl0 : 0 < l) (hbr : 256*ε*l ≤ r) :
    Integrable (fun W => small ε r (move ε s r (4*ε*l) W)) wiener ∧ Integrable (fun W => rough ε r (move ε s r (4*ε*l) W)) wiener ∧
    big l*∫ W, small ε r (move ε s r (4*ε*l) W) ∂wiener ≤ con l*ε ∧
    big l*∫ W, rough ε r (move ε s r (4*ε*l) W) ∂wiener ≤ con l*(r^2*√ε) := by
  have b0 : 0 < 4*ε*l := by positivity
  have r0 : 0 < r := by nlinarith
  have M := move_sq hε.le hl hs hr rfl b0 (by linarith)
  have q0 : 0 < √ε := Real.sqrt_pos.mpr hε
  have mp := mov_pos
  have bp := big_pos hl0
  have i1 : Integrable (fun W => r*move ε s r (4*ε*l) W^2 + ε + ε*move ε s r (4*ε*l) W^2) wiener :=
    ((M.1.const_mul r).add (integrable_const ε)).add (M.1.const_mul ε)
  have i2 : Integrable (fun W => r^2*(√ε + r*move ε s r (4*ε*l) W^2/√ε)) wiener :=
    ((integrable_const _).add ((M.1.const_mul r).div_const _)).const_mul _
  have N0 : 0 ≤ ∫ W, move ε s r (4*ε*l) W^2 ∂wiener := integral_nonneg fun W => sq_nonneg _
  set I := ∫ W, move ε s r (4*ε*l) W^2 ∂wiener
  have rI : r*I ≤ mov*(ε*l) := by
    calc r*I ≤ r*(mov*(ε*l/r)) := by gcongr; exact M.2
      _ = _ := by field_simp
  have eI : I ≤ mov := by
    refine M.2.trans (mul_le_of_le_one_right mp.le ?_)
    rw [div_le_one r0]; linarith
  refine ⟨i1, i2, ?_, ?_⟩
  · have e : ∫ W, small ε r (move ε s r (4*ε*l) W) ∂wiener = r*I + ε + ε*I := by
      unfold small
      have j1 := integral_add ((M.1.const_mul r).add (integrable_const ε)) (M.1.const_mul ε)
      have j2 := integral_add (M.1.const_mul r) (integrable_const ε)
      simp only [Pi.add_apply] at j1
      rw [j1, j2, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [e]
    have h1 : r*I+ε+ε*I ≤ (2+2*mov*(1+l))*ε := by
      have : ε*I ≤ ε*mov := by gcongr
      have : 0 ≤ mov*(ε*l) := by positivity
      have : 0 ≤ mov*ε := by positivity
      nlinarith
    calc _ ≤ big l*((2+2*mov*(1+l))*ε) := by gcongr
      _ ≤ _ := by unfold con; have : 0 ≤ 32*(1+l)^3*ε := by positivity
                  linarith
  · have e : ∫ W, rough ε r (move ε s r (4*ε*l) W) ∂wiener = r^2*(√ε+r*I/√ε) := by
      unfold rough
      rw [integral_const_mul, integral_add (integrable_const _) ((M.1.const_mul r).div_const _), integral_div, integral_const_mul,
        integral_const, probReal_univ, one_smul]
    rw [e]
    have h1 : √ε+r*I/√ε ≤ (2+2*mov*(1+l))*√ε := by
      have : r*I/√ε ≤ mov*l*√ε := by
        rw [div_le_iff₀ q0]
        calc r*I ≤ mov*(ε*l) := rI
          _ = mov*l*(√ε*√ε) := by rw [Real.mul_self_sqrt hε.le]; ring
          _ = _ := by ring
      have : 0 ≤ mov*l*√ε := by positivity
      have : 0 ≤ mov*√ε := by positivity
      nlinarith
    calc _ ≤ big l*(r^2*((2+2*mov*(1+l))*√ε)) := by gcongr
      _ ≤ _ := by unfold con; have : 0 ≤ 32*(1+l)^3*(r^2*√ε) := by positivity
                  linarith

end OracleCount.RandomCuts.WindowCuts
