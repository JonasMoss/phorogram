import WindowCuts.GreedyNode

/-! # The mean over the noise of one greedy cut -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts

variable {m h A η low w B D t y ζ : ℝ} {κ α : ℝ → ℝ} {S : Set ℝ} {i j k : ℝ} {s : ℝ → ℝ}

/-- What the better of two allowed cuts saves. -/
def save (m h η x y b : ℝ) (z : ℝ) : ℝ :=
  if (m*z+x)^2 < h^2 then max 0 ((m*z+x)^2 - (b*(m*z+y))^2 - 2*h^2*η) else 0

theorem save_mem (h0 : 0 ≤ h) (hη : 0 ≤ η) (x y b z : ℝ) : 0 ≤ save m h η x y b z ∧ save m h η x y b z ≤ h^2 := by
  unfold save
  split_ifs with hz
  · refine ⟨le_max_left _ _, max_le (sq_nonneg _) ?_⟩
    have : 0 ≤ 2*h^2*η := by positivity
    linarith [sq_nonneg (b*(m*z+y))]
  · exact ⟨le_rfl, sq_nonneg _⟩

theorem save_int (h0 : 0 ≤ h) (hη : 0 ≤ η) (x y b : ℝ) : Integrable (save m h η x y b) nor := by
  have hm : Measurable (save m h η x y b) :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  exact (integrable_const (h^2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (save_mem h0 hη x y b z).1]; exact (save_mem h0 hη x y b z).2)

theorem step_int {f : ℝ → ℝ} (hf : Measurable f) {g : ℝ → ℝ} (hg : Measurable g) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hD : t+h^2 ≤ B+D) (h0 : ∀ z, 0 ≤ g z ∧ g z ≤ h) : Integrable (fun z => stepCost (g z) B t (f z)) nor := by
  refine (integrable_const (B+max D 0)).mono' (step_meas hf hg B t).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h1 : g z^2 ≤ h^2 := pow_le_pow_left₀ (h0 z).1 (h0 z).2 2
  have := step_mem (h := g z) (D := max D 0) ht hB (by linarith [le_max_left D 0]) (le_max_right _ _) (f z)
  rw [Real.norm_of_nonneg this.1]; exact this.2

variable (N : Node m h A η low κ α S)
include N

theorem Node.bias_mem (hi : i ∈ S) : 0 ≤ h/κ i ∧ h/κ i ≤ h := by
  have b := N.bias hi
  have := N.h0
  have := N.η1
  exact ⟨by nlinarith, b.2⟩

/-- **The mean for greedy splitting is nearly at most the mean of the middle, minus what is saved.** -/
theorem Node.known_mean_up (hk : k ∈ S) (k1 : κ k = 1) (hs : ∀ z, s z ∈ S) (hj : j ∈ S) (ht0 : 0 ≤ t) (hB : 0 ≤ B)
    (ht : t+h^2 ≤ B+D)
    (sel : ∀ z, ∀ p ∈ S, (κ (s z)*(m*z+α (s z)))^2 - (h/κ (s z))^2 ≤ (κ p*(m*z+α p))^2 - (h/κ p)^2)
    (hm : Measurable fun z => κ (s z)*(m*z+α (s z))) (hm2 : Measurable fun z => h/κ (s z)) :
    ∫ z, stepCost (h/κ (s z)) B t (κ (s z)*(m*z+α (s z))) ∂nor + ∫ z, save m h η (α k) (α j) (κ j) z ∂nor ≤
      ∫ z, stepCost h B t z ∂nor + max D 0 + 13*(B+max D 0)*h*(1+h^2)*(A^2+|m-1|) := by
  have h0 := N.h0
  have D0 := le_max_right D 0
  have D1 := le_max_left D 0
  have i1 := step_int hm hm2 ht0 hB ht fun z => N.bias_mem (hs z)
  have i2 := save_int (m := m) h0 N.η0 (α k) (α j) (κ j)
  have cc : ∀ z : ℝ, 0 ≤ h ∧ h ≤ h := fun _ => ⟨h0, le_rfl⟩
  have i3 := step_int (f := fun z => m*z+α k) (g := fun _ => h) (by fun_prop) measurable_const ht0 hB ht cc
  have i4 := step_int (f := fun z => z) (g := fun _ => h) measurable_id measurable_const ht0 hB ht cc
  have pt := integral_mono (i1.add i2) (i3.add (integrable_const (max D 0)))
    fun z => N.known_up hk k1 (hs z) hj ht (sel z)
  have e1 := integral_add i1 i2
  have e2 := integral_add i3 (integrable_const (max D 0))
  simp only [Pi.add_apply] at pt e1 e2
  rw [e1, e2, integral_const, probReal_univ, one_smul] at pt
  have ev := even_shift (G := fun y => B - stepCost h B t y) (ρ := h) (M := B+max D 0) (α := α k)
    (measurable_const.sub (step_meas measurable_id measurable_const B t))
    (fun y => by simp only [stepCost, neg_sq]) h0
    (fun y => by
      have := step_mem ht0 hB (by linarith : t+h^2 ≤ B+max D 0) D0 y
      rw [abs_le]; constructor <;> linarith)
    (fun y hy => by
      have : ¬ y^2 < h^2 := by rw [sq_lt_sq, abs_of_nonneg h0]; exact not_lt.mpr hy.le
      simp only [stepCost, ite_eq_right this, sub_self]) N.m1
  rw [integral_sub (integrable_const _) i3, integral_sub (integrable_const _) i4] at ev
  have ev' := (abs_le.mp ev).1
  have a2 : (α k)^2 ≤ A^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (N.al k hk) 2
  have : 13*(B+max D 0)*h*(1+h^2)*((α k)^2+|m-1|) ≤ 13*(B+max D 0)*h*(1+h^2)*(A^2+|m-1|) := by gcongr
  linarith

/-- What is saved is of the order of the difference of the two cuts. -/
theorem Node.save_low (hk : k ∈ S) (hj : j ∈ S) (hh : 0 < h) (hA : A ≤ h/8) :
    h/8*dens h*(h/4*|α k-α j| - 5*h^2*η) ≤ ∫ z, save m h η (α k) (α j) (κ j) z ∂nor := by
  have mm := abs_le.mp N.m1
  have m0 : 0 < m := by linarith
  have e0 := N.η0
  have e1 := N.η1
  have ak := abs_le.mp (N.al k hk)
  have aj := abs_le.mp (N.al j hj)
  have b1 := N.k1 j hj
  have b2 := N.k2 j hj
  -- on one of two intervals the difference has the right sign
  have key : ∃ x, |x| ≤ 3*h/8 ∧ ∀ y, |y-x| ≤ h/8 →
      (y+α k)^2 < h^2 ∧ h/4*|α k-α j| - 5*h^2*η ≤ (y+α k)^2 - (κ j*(y+α j))^2 - 2*h^2*η := by
    have fin (y : ℝ) (hy : |y| ≤ h/2) (g : h/4*|α k-α j| ≤ (α k-α j)*(2*y+α k+α j)) :
        (y+α k)^2 < h^2 ∧ h/4*|α k-α j| - 5*h^2*η ≤ (y+α k)^2 - (κ j*(y+α j))^2 - 2*h^2*η := by
      have hy' := abs_le.mp hy
      have q1 : (y+α j)^2 ≤ h^2 := by rw [sq_le_sq, abs_of_pos hh, abs_le]; constructor <;> linarith
      refine ⟨by rw [sq_lt_sq, abs_of_pos hh, abs_lt]; constructor <;> linarith, ?_⟩
      have q2 : (κ j)^2 - 1 ≤ 3*η := by nlinarith
      have q3 : ((κ j)^2-1)*(y+α j)^2 ≤ 3*η*h^2 := mul_le_mul q2 q1 (sq_nonneg _) (by positivity)
      nlinarith
    rcases le_total 0 (α k-α j) with g | g
    · refine ⟨3*h/8, by rw [abs_of_pos (by positivity)], fun y hy => ?_⟩
      have hy := abs_le.mp hy
      refine fin y (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
      rw [abs_of_nonneg g, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) g
    · refine ⟨-(3*h/8), by rw [abs_neg, abs_of_pos (by positivity)], fun y hy => ?_⟩
      have hy := abs_le.mp hy
      refine fin y (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
      rw [abs_of_nonpos g]; nlinarith
  obtain ⟨x, hx, key⟩ := key
  set v := h/4*|α k-α j| - 5*h^2*η
  have int0 : 0 ≤ ∫ z, save m h η (α k) (α j) (κ j) z ∂nor := integral_nonneg fun z => (save_mem hh.le e0 _ _ _ z).1
  rcases le_total v 0 with hv | hv
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 _)) hv).trans int0
  set I := Icc ((x-h/8)/m) ((x+h/8)/m)
  have mem {z : ℝ} (hz : z ∈ I) : |m*z-x| ≤ h/8 := by
    have h1 := (div_le_iff₀ m0).mp hz.1
    have h2 := (le_div_iff₀ m0).mp hz.2
    rw [abs_le]; constructor <;> linarith
  have ms : MeasurableSet I := measurableSet_Icc
  have pt (z : ℝ) : I.indicator (fun _ => v) z ≤ save m h η (α k) (α j) (κ j) z := by
    by_cases hz : z ∈ I
    · have := key _ (mem hz)
      rw [indicator_of_mem hz, save, ite_eq_left this.1]
      exact this.2.trans (le_max_right _ _)
    · rw [indicator_of_notMem hz]; exact (save_mem hh.le e0 _ _ _ z).1
  have := integral_mono ((integrable_const _).indicator ms) (save_int (m := m) hh.le e0 (α k) (α j) (κ j)) pt
  rw [integral_indicator ms, setIntegral_const, smul_eq_mul] at this
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hv) this
  have hle : (x-h/8)/m ≤ (x+h/8)/m := by gcongr; linarith
  rw [nor_Icc hle]
  have b : ∀ z ∈ Icc ((x-h/8)/m) ((x+h/8)/m), dens h ≤ dens z := fun z hz => dens_anti (by
    have h1 := abs_le.mp (mem hz)
    have h2 := abs_le.mp hx
    have : |m*z| ≤ h/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos m0] at this
    rw [abs_of_pos hh]
    nlinarith [abs_nonneg z])
  have c := intervalIntegral.integral_mono_on (μ := volume) hle
    ((continuous_const (y := dens h)).intervalIntegrable (μ := volume) _ _) (dens_cont.intervalIntegrable _ _) b
  rw [intervalIntegral.integral_const, smul_eq_mul] at c
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 _)) c
  rw [← sub_div, le_div_iff₀ m0]; nlinarith

/-- At most first order is saved. -/
theorem Node.known_mean_low (hs : ∀ z, s z ∈ S) (ht0 : 0 ≤ t) (hB : 0 ≤ B) (ht : t+h^2 ≤ B+D)
    (hm : Measurable fun z => κ (s z)*(m*z+α (s z))) (hm2 : Measurable fun z => h/κ (s z)) :
    ∫ z, stepCost h B t z ∂nor ≤ ∫ z, stepCost (h/κ (s z)) B t (κ (s z)*(m*z+α (s z))) ∂nor + max D 0 +
      4*(h^2+B)*(A+2*|m-1| * (h+A)) := by
  have h0 := N.h0
  have A0 := N.A0
  have M0 := abs_nonneg (m-1)
  have i1 := step_int hm hm2 ht0 hB ht fun z => N.bias_mem (hs z)
  have i4 := step_int (f := fun z => z) (g := fun _ => h) measurable_id measurable_const ht0 hB ht
    fun _ => ⟨h0, le_rfl⟩
  set A' := A+2*|m-1| * (h+A)
  have A0' : 0 ≤ A' := by positivity
  have b0 := box_int (m := 1) (w := h) (by simp) h0 (by positivity : 0 ≤ 2*h*A') 0
  simp only [one_mul, sub_zero] at b0
  have b1 := box_int (m := 1) (w := A') (by simp) A0' hB h
  have b2 := box_int (m := 1) (w := A') (by simp) A0' hB (-h)
  have pt := integral_mono i4 (((i1.add (integrable_const (max D 0))).add b0.1).add (b1.1.add b2.1))
    fun z => N.known_low (hs z) ht0 hB ht
  have e1 := integral_add ((i1.add (integrable_const (max D 0))).add b0.1) (b1.1.add b2.1)
  have e2 := integral_add (i1.add (integrable_const (max D 0))) b0.1
  have e3 := integral_add i1 (integrable_const (max D 0))
  have e4 := integral_add b1.1 b2.1
  simp only [Pi.add_apply] at pt e1 e2 e3 e4
  rw [e1, e2, e3, e4, integral_const, probReal_univ, one_smul] at pt
  linarith [b0.2, b1.2, b2.2]

end OracleCount.RandomCuts.WindowCuts
