import WindowCuts.Frame

/-! # The two noises at the middle and at the end of the window differ by order √ε -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)
open BrownianRange (eval_L2 Lin)

variable {ε l x y : ℝ}

/-- The mean of |Z|. -/
def absNor : ℝ := ∫ z, |z| ∂nor

theorem nor_abs_int : Integrable (fun z : ℝ => |z|) nor :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs

theorem absNor_pos : 0 < absNor := by
  have h1 := integral_nonneg (μ := nor) (f := fun z : ℝ => |z|) fun z => abs_nonneg z
  refine lt_of_le_of_ne h1 fun h => ?_
  have h2 := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg z) nor_abs_int).mp h.symm
  have h3 : ∫ z : ℝ, z*z ∂nor = 0 := integral_eq_zero_of_ae (h2.mono fun z hz => by
    have : z = 0 := abs_eq_zero.mp hz
    simp [this])
  have h4 := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at h4
  simp only [id, integral_id_gaussianReal, sub_zero, pow_two, h3] at h4
  norm_num at h4

theorem inc_nor (hx : 0 ≤ x) (hl : 0 < l) : wiener.map (fun W : Path => (W (x+l) - W x)/√l) = nor := by
  have hL : Lin fun W : Path => (W (x+l) - W x)/√l := by
    have e : (fun W : Path => (W (x+l) - W x)/√l) = fun W : Path => (1/√l)*W (x+l) + (-1/√l)*W x := by ext W; ring
    rw [e]
    exact ((Lin.eval (by linarith)).mul _).add ((Lin.eval hx).mul _)
  have h := inc_sq hx (show x < x+l by linarith)
  rw [hL.law]
  have e : (fun W : Path => (W (x+l) - W x)/√l * ((W (x+l) - W x)/√l)) = fun W : Path => (W (x+l) - W x)^2/(x+l-x) := by
    ext W; rw [add_sub_cancel_left, ← pow_two, div_pow, Real.sq_sqrt hl.le]
  rw [e, h.2, Real.toNNReal_one]

theorem inc_int (hx : 0 ≤ x) (hy : 0 ≤ y) : Integrable (fun W : Path => W y - W x) wiener :=
  ((eval_L2 hy).integrable one_le_two).sub ((eval_L2 hx).integrable one_le_two)

theorem inc_mean (hx : 0 ≤ x) (hy : 0 ≤ y) : ∫ W : Path, W y - W x ∂wiener = 0 := by
  rw [integral_sub ((eval_L2 hy).integrable one_le_two) ((eval_L2 hx).integrable one_le_two), eval_zero hy, eval_zero hx, sub_zero]

theorem inc_abs (hx : 0 ≤ x) (hl : 0 < l) : ∫ W : Path, |W (x+l) - W x| ∂wiener = √l*absNor := by
  have q := Real.sqrt_pos.mpr hl
  have m : Measurable fun W : Path => (W (x+l) - W x)/√l := by fun_prop
  have h := integral_map (μ := wiener) m.aemeasurable (f := fun z : ℝ => |z|) (by fun_prop)
  rw [inc_nor hx hl] at h
  rw [absNor, h, ← integral_const_mul]
  congr 1; ext W
  rw [abs_div, abs_of_pos q]; field_simp

/-- The difference of the noises at 1/2+ε and at 1/2, for the bin [0,l]. -/
def spread (ε l : ℝ) (W : Path) : ℝ := off 0 l (4*ε*l) 0 l W (1/2+ε) - off 0 l (4*ε*l) 0 l W (1/2)

theorem spread_eq (W : Path) : spread ε l W = 2/√l*((W (l/2+ε*l) - W (l/2)) - ε*(W l - W 0)) := by
  have e1 : place 0 l (1/2+ε) = l/2+ε*l := by unfold place; ring
  have e2 : place 0 l (1/2) = l/2 := by unfold place; ring
  unfold spread off
  rw [e1, e2, sub_zero]; ring

/-- **The spread.** -/
theorem spread_mean (h0 : 0 < ε) (h1 : ε ≤ 1/8) (hl : 0 < l) : Integrable (spread ε l) wiener ∧ ∫ W, spread ε l W ∂wiener = 0 ∧
    absNor*√ε ≤ ∫ W, |spread ε l W| ∂wiener := by
  have d0 : 0 < ε*l := by positivity
  have i1 := inc_int (x := l/2) (y := l/2+ε*l) (by positivity) (by positivity)
  have i2 := inc_int (x := 0) (y := l) le_rfl hl.le
  have e : spread ε l = fun W => 2/√l*((W (l/2+ε*l) - W (l/2)) - ε*(W l - W 0)) := funext spread_eq
  have i3 : Integrable (spread ε l) wiener := by rw [e]; exact (i1.sub (i2.const_mul ε)).const_mul _
  refine ⟨i3, ?_, ?_⟩
  · rw [e, integral_const_mul, integral_sub i1 (i2.const_mul ε), integral_const_mul, inc_mean (by positivity) (by positivity),
      inc_mean le_rfl hl.le]; simp
  · have q := Real.sqrt_pos.mpr hl
    have q1 := Real.sqrt_pos.mpr h0
    have a1 := inc_abs (x := l/2) (l := ε*l) (by positivity) d0
    have a2 := inc_abs (x := 0) (l := l) le_rfl hl
    rw [zero_add] at a2
    have k := integral_mono (((i1.abs.sub (i2.abs.const_mul ε)).const_mul (2/√l))) i3.abs fun W => by
      simp only [Pi.sub_apply]
      rw [spread_eq, abs_mul, abs_of_pos (by positivity : 0 < 2/√l)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := abs_sub_abs_le_abs_sub (W (l/2+ε*l) - W (l/2)) (ε*(W l - W 0))
      rwa [abs_mul ε, abs_of_pos h0] at this
    have j := integral_sub i1.abs (i2.abs.const_mul ε)
    simp only [Pi.sub_apply] at k j
    rw [integral_const_mul, j, integral_const_mul, a1, a2, Real.sqrt_mul h0.le] at k
    refine le_trans ?_ k
    have m0 := absNor_pos
    have : ε ≤ √ε/2 := by
      have : √ε ≤ 1/2 := by rw [show (1/2:ℝ) = √((1/2)^2) by rw [Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.mul_self_sqrt h0.le]
    have e : 2/√l*(√ε*√l*absNor-ε*(√l*absNor)) = 2*absNor*(√ε-ε) := by field_simp
    rw [e]; nlinarith

/-- The difference is at most twice the movement. -/
theorem spread_le (h0 : 0 < ε) (h1 : 256*ε ≤ 1) (hl : 0 < l) (W : Path) : |spread ε l W| ≤ 2*move ε 0 l (4*ε*l) W := by
  have N := (Close.start (ε := ε) hl.le).near h0 (by linarith) (by nlinarith) hl
  have a1 := N.off_le (W := W) (p := 1/2+ε) ⟨by linarith, le_rfl⟩
  have a2 := N.off_le (W := W) (p := 1/2) ⟨by linarith, by linarith⟩
  have := abs_sub (off 0 l (4*ε*l) 0 l W (1/2+ε)) (off 0 l (4*ε*l) 0 l W (1/2))
  unfold spread; linarith

/-- The whole interval as a random bin. -/
theorem Frame.whole (hl : 0 < l) : Frame ε l 0 l (fun _ => 0) (fun _ => l) :=
  ⟨measurable_const, measurable_const, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => Close.start hl.le⟩

end OracleCount.RandomCuts.WindowCuts
