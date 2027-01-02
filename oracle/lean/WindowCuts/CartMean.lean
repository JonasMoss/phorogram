import WindowCuts.CartNode

/-! # The mean over the noise of one cut of the data tree

`Node.mean_low`: the capped noise of the chosen cut has nearly at least the mean of min(ρ², ζ²), with an error
of second order in the movement A of the path in the window, plus the gain. `Node.gain_low`: the gain is of the
order of the movement. `Node.mean_up`: the mean is larger by first order at most. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts

variable {m h ρ A η low w x y : ℝ} {κ α : ℝ → ℝ} {S : Set ℝ} {j : ℝ} {s : ℝ → ℝ}

theorem abs_mean : Integrable (fun z : ℝ => |z|) nor ∧ ∫ z, |z| ∂nor ≤ 1 := by
  have h2 : Integrable (fun z : ℝ => z^2) nor := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h1 : Integrable (fun z : ℝ => |z|) nor :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two).abs
  refine ⟨h1, ?_⟩
  have e : ∫ z, z^2 ∂nor = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this
    simpa using this
  have : ∫ z, |z| ∂nor ≤ ∫ z, (z^2+1)/2 ∂nor := integral_mono h1 ((h2.add (integrable_const _)).div_const 2)
    fun z => by have := sq_nonneg (|z|-1); have := sq_abs z; change |z| ≤ (z^2+1)/2; nlinarith
  refine this.trans ?_
  rw [integral_div, integral_add h2 (integrable_const _), e]; simp

theorem box (hm : |m-1| ≤ 1/2) (hw : 0 ≤ w) (x : ℝ) : nor.real {z | |m*z-x| ≤ w} ≤ 2*w := by
  have mm := abs_le.mp hm
  have m0 : 0 < m := by linarith
  have e : {z | |m*z-x| ≤ w} = Icc ((x-w)/m) ((x+w)/m) := by
    ext z
    rw [mem_ofPred_eq, abs_le, mem_Icc, div_le_iff₀ m0, le_div_iff₀ m0]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hle : (x-w)/m ≤ (x+w)/m := by gcongr; linarith
  rw [e]
  refine (nor_Icc_le hle).trans ?_
  have : (x+w)/m - (x-w)/m = 2*w/m := by ring
  rw [this]
  have : 2*w/m ≤ 4*w := by rw [div_le_iff₀ m0]; nlinarith
  linarith

theorem box_int {C : ℝ} (hm : |m-1| ≤ 1/2) (hw : 0 ≤ w) (hC : 0 ≤ C) (x : ℝ) :
    Integrable (fun z : ℝ => if |m*z-x| ≤ w then C else 0) nor ∧ ∫ z, (if |m*z-x| ≤ w then C else 0) ∂nor ≤ C*(2*w) := by
  have ms : MeasurableSet {z : ℝ | |m*z-x| ≤ w} := measurableSet_le (by fun_prop) measurable_const
  have e : (fun z : ℝ => if |m*z-x| ≤ w then C else 0) = {z | |m*z-x| ≤ w}.indicator fun _ => C := by
    ext z; simp [indicator]
  rw [e]
  refine ⟨(integrable_const C).indicator ms, ?_⟩
  rw [integral_indicator ms, setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (box hm hw x) hC

theorem cap_meas {f : ℝ → ℝ} (hf : Measurable f) : Integrable (fun z => min (ρ^2) (f z^2)) nor :=
  (integrable_const (ρ^2)).mono' (measurable_const.min (hf.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_left _ _)

/-- The gain where mζ is above h. -/
def gain (m h A low ρ t : ℝ) (z : ℝ) : ℝ :=
  if h+A ≤ m*z then min (ρ^2) ((m*z+t)^2) - min (ρ^2) ((m*z+low)^2) else 0

theorem gain_int (t : ℝ) : Integrable (gain m h A low ρ t) nor := by
  have h1 := (cap_meas (ρ := ρ) (f := fun z => m*z+t) (by fun_prop)).sub
    (cap_meas (ρ := ρ) (f := fun z => m*z+low) (by fun_prop))
  have ms : MeasurableSet {z : ℝ | h+A ≤ m*z} := measurableSet_le measurable_const (by fun_prop)
  refine (h1.indicator ms).congr (ae_of_all _ fun z => ?_)
  simp [gain, indicator]

variable (N : Node m h A η low κ α S)
include N

theorem Node.gain_nonneg (hj : j ∈ S) (z : ℝ) : 0 ≤ gain m h A low ρ (α j) z := by
  unfold gain
  split_ifs with hz
  · have := N.low_le hj
    have := (abs_le.mp N.low_abs).1
    exact sub_nonneg.mpr (cap_mono (by linarith [N.h0]) (by linarith))
  · exact le_rfl

/-- **The mean for the data tree is nearly at least the mean without a choice, plus the gain.** -/
theorem Node.mean_low (hρ : 0 ≤ ρ) (hj : j ∈ S) (hs : ∀ z, s z ∈ S)
    (sel : ∀ z, ∀ p ∈ S, (κ p*(m*z+α p) - h/κ p)^2 ≤ (κ (s z)*(m*z+α (s z)) - h/κ (s z))^2)
    (hm : Measurable fun z => κ (s z)*(m*z+α (s z))) :
    ∫ z, min (ρ^2) (z^2) ∂nor + ∫ z, gain m h A low ρ (α j) z ∂nor ≤
      ∫ z, min (ρ^2) ((κ (s z)*(m*z+α (s z)))^2) ∂nor +
        (13*ρ^2*ρ*(1+ρ^2)*(A^2+|m-1|) + 2*ρ*(η*(2+A+h)) + 4*ρ*A*(2*(A+2*η*h))) := by
  have A0 := N.A0
  have h0 := N.h0
  have e0 := N.η0
  have mm := abs_le.mp N.m1
  have i0 := cap_meas (ρ := ρ) (f := fun z => m*z+low) (by fun_prop)
  have i1 := cap_meas (ρ := ρ) hm
  have i2 := gain_int (m := m) (h := h) (A := A) (low := low) (ρ := ρ) (α j)
  have w0 : 0 ≤ A+2*η*h := by positivity
  have i3 := box_int N.m1 w0 (by positivity : 0 ≤ 4*ρ*A) h
  have i4 : Integrable (fun z : ℝ => 2*ρ*(η*(|m*z|+A+h))) nor := by
    have : Integrable (fun z : ℝ => |m*z|) nor := by simp only [abs_mul]; exact abs_mean.1.const_mul _
    exact (((this.add (integrable_const A)).add (integrable_const h)).const_mul η).const_mul (2*ρ)
  have pt := integral_mono (i0.add i2) ((i1.add i4).add i3.1) fun z => N.data_low hρ hj (hs z) (sel z)
  have e1 : ∫ z, ((fun z => min (ρ^2) ((m*z+low)^2)) + gain m h A low ρ (α j)) z ∂nor = _ := integral_add i0 i2
  have e2 := integral_add (i1.add i4) i3.1
  have e3 := integral_add i1 i4
  rw [e1] at pt
  simp only [Pi.add_apply] at pt e2 e3
  rw [e2, e3] at pt
  have e4 : ∫ z, 2*ρ*(η*(|m*z|+A+h)) ∂nor ≤ 2*ρ*(η*(2+A+h)) := by
    have a := abs_mean
    have : ∀ z : ℝ, 2*ρ*(η*(|m*z|+A+h)) = 2*ρ*η*|m| * |z| + 2*ρ*(η*(A+h)) := fun z => by rw [abs_mul]; ring
    simp only [this]
    rw [integral_add (a.1.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul,
      abs_of_nonneg (by linarith : 0 ≤ m)]
    have : 2*ρ*η*m*∫ z, |z| ∂nor ≤ 2*ρ*η*2*1 := by
      have := integral_nonneg (μ := nor) (f := fun z : ℝ => |z|) fun z => abs_nonneg z
      have := a.2
      gcongr; linarith
    linarith
  -- the shift by the least α costs only second order
  have ev := even_shift (G := fun y => ρ^2 - min (ρ^2) (y^2)) (ρ := ρ) (M := ρ^2) (α := low) (by fun_prop)
    (fun y => by simp only [neg_sq]) hρ
    (fun y => by
      have := min_le_left (ρ^2) (y^2)
      have : 0 ≤ min (ρ^2) (y^2) := le_min (sq_nonneg _) (sq_nonneg _)
      rw [abs_le]; constructor <;> linarith [sq_nonneg ρ])
    (fun y hy => by
      have : ρ^2 ≤ y^2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ hρ hy.le 2
      simp only [min_eq_left this, sub_self]) N.m1
  have j0 := cap_meas (ρ := ρ) (f := fun z => z) measurable_id
  rw [integral_sub (integrable_const _) i0, integral_sub (integrable_const _) j0] at ev
  have ev' := (abs_le.mp ev).2
  have lo2 : low^2 ≤ A^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) N.low_abs 2
  have : 13*ρ^2*ρ*(1+ρ^2)*(low^2+|m-1|) ≤ 13*ρ^2*ρ*(1+ρ^2)*(A^2+|m-1|) := by gcongr
  have := i3.2
  change _ + ∫ z, gain m h A low ρ (α j) z ∂nor ≤ _ at pt
  linarith

/-- The gain is of the order of the spread of α. -/
theorem Node.gain_low (hj : j ∈ S) (hw : 0 < w) (hA : A ≤ w) (hρ : h+4*w ≤ ρ) :
    2*h*(α j-low)*(w*dens (2*(h+3*w))) ≤ ∫ z, gain m h A low ρ (α j) z ∂nor := by
  have h0 := N.h0
  have A0 := N.A0
  have mm := abs_le.mp N.m1
  have m0 : 0 < m := by linarith
  have ll := N.low_le hj
  have la := abs_le.mp N.low_abs
  have aj := abs_le.mp (N.al j hj)
  set I := Icc ((h+w)/m) ((h+3*w)/m)
  have pt (z : ℝ) : I.indicator (fun _ => 2*h*(α j-low)) z ≤ gain m h A low ρ (α j) z := by
    by_cases hz : z ∈ I
    · have h1 := (div_le_iff₀ m0).mp hz.1
      have h2 := (le_div_iff₀ m0).mp hz.2
      rw [mul_comm] at h1 h2
      rw [indicator_of_mem hz, gain, ite_eq_left (by linarith)]
      have s1 : (m*z+α j)^2 ≤ ρ^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have s2 : (m*z+low)^2 ≤ ρ^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [min_eq_right s1, min_eq_right s2]
      nlinarith
    · rw [indicator_of_notMem hz]; exact N.gain_nonneg hj z
  have ms : MeasurableSet I := measurableSet_Icc
  have := integral_mono ((integrable_const _).indicator ms) (gain_int (m := m) (h := h) (A := A) (low := low) (ρ := ρ) (α j)) pt
  rw [integral_indicator ms, setIntegral_const, smul_eq_mul, mul_comm] at this
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by nlinarith)) this
  have hle : (h+w)/m ≤ (h+3*w)/m := by gcongr; linarith
  rw [nor_Icc hle]
  have b : ∀ z ∈ Icc ((h+w)/m) ((h+3*w)/m), dens (2*(h+3*w)) ≤ dens z := fun z hz => dens_anti (by
    have h2 := (le_div_iff₀ m0).mp hz.2
    have z0 : 0 ≤ z := (div_nonneg (by linarith) m0.le).trans hz.1
    rw [abs_of_nonneg z0, abs_of_nonneg (by linarith)]
    nlinarith)
  have c := intervalIntegral.integral_mono_on (μ := volume) hle ((continuous_const (y := dens (2*(h+3*w)))).intervalIntegrable (μ := volume) _ _)
    (dens_cont.intervalIntegrable _ _) b
  rw [intervalIntegral.integral_const, smul_eq_mul] at c
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 _)) c
  rw [← sub_div, le_div_iff₀ m0]; nlinarith

/-- At most first order is added. -/
theorem Node.mean_up (hρ : 0 ≤ ρ) (hs : ∀ z, s z ∈ S) (hm : Measurable fun z => κ (s z)*(m*z+α (s z))) :
    ∫ z, min (ρ^2) ((κ (s z)*(m*z+α (s z)))^2) ∂nor ≤ ∫ z, min (ρ^2) (z^2) ∂nor +
      2*ρ*(|m-1| * ρ + A + η*(2*ρ+A))*(2*ρ) := by
  have j0 := cap_meas (ρ := ρ) (f := fun z => z) measurable_id
  have c0 : 0 ≤ 2*ρ*(|m-1| * ρ + A + η*(2*ρ+A)) := by
    have := N.A0; have := N.η0; have := abs_nonneg (m-1); positivity
  have b := box_int (m := 1) (w := ρ) (by simp) hρ c0 0
  simp only [one_mul, sub_zero] at b
  have := integral_mono (cap_meas (ρ := ρ) hm) (j0.add b.1) fun z => N.data_up hρ (hs z)
  have e := integral_add j0 b.1
  simp only [Pi.add_apply] at this
  rw [e] at this
  linarith [b.2]

end OracleCount.RandomCuts.WindowCuts
