module

public import RegularSecond.Values.Basic

/-! # What one stage of the construction provides, and the risk before the stage -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {h k : ℝ → ℝ} {m n N : ℕ}

/-- The scale of γ_n when m₀ is near N. -/
def scale (N : ℕ) : ℝ := √(N * log N) / N ^ 3

/-- m/n plus bias. The risk differs from it by a constant and by a negligible term. -/
def rough (h : ℝ → ℝ) (n m : ℕ) : ℝ := m / n + bias (dens h) (1 / m) 0

/-- Numbers of bins near N. -/
def Win (N m : ℕ) : Prop := 0 < m ∧ 10 * |(m:ℝ) - N| ≤ N

/-- What all stages have in common: the slope k is small, and n makes N the best number of bins. -/
structure Stage (h k : ℝ → ℝ) (δ : ℝ) (N n : ℕ) : Prop where
  lip : ∃ L, 0 ≤ L ∧ ∀ x y, |k x - k y| ≤ L * |x - y|
  small : ∫ x in Ioc (0:ℝ) 1, k x ^ 2 ≤ δ ^ 2
  mean : ∫ x in (0:ℝ)..1, (∫ t in (0:ℝ)..x, k t) = 0
  large : 1 / δ ≤ N
  pos : 0 < n
  size : |slopeEnergy h * n / (6 * N ^ 3) - 1| ≤ δ

/-- One number of bins is much better than all others. -/
def Low (h : ℝ → ℝ) (δ : ℝ) (N n : ℕ) : Prop :=
  ∀ m, Win N m → m ≠ N → rough h n N + scale N / δ ≤ rough h n m

/-- $N^{1-δ}$ numbers of bins are equally good and no other is better. -/
def High (h : ℝ → ℝ) (δ : ℝ) (N n : ℕ) : Prop := ∃ l : ℝ,
  (∀ m, Win N m → l - δ * scale N ≤ rough h n m) ∧
  ∃ S : Finset ℕ, (N:ℝ) ^ (1 - δ) ≤ S.card ∧ ∀ m ∈ S, Win N m ∧ rough h n m ≤ l + δ * scale N

/-- The leading risk with n = 6N³/A. -/
def lead (A : ℝ) (N : ℕ) (x : ℝ) : ℝ := A / (12 * N ^ 2) * (2 * x / N + N ^ 2 / x ^ 2)

theorem Win.bounds (H : Win N m) : 9 / 10 * (N:ℝ) ≤ m ∧ (m:ℝ) ≤ 11 / 10 * N := by
  obtain ⟨h1, h2⟩ := abs_le.mp (show |(m:ℝ) - N| ≤ N / 10 by linarith [H.2])
  constructor <;> linarith

/-- The sample size of a stage. -/
def size (A : ℝ) (N : ℕ) : ℕ := ⌈6 * (N:ℝ) ^ 3 / A⌉₊

theorem size_bounds {A : ℝ} (hA : 0 < A) (hN : 0 < N) : 6 * (N:ℝ) ^ 3 / A ≤ size A N ∧
    (size A N : ℝ) ≤ 6 * (N:ℝ) ^ 3 / A + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩

theorem size_near {A : ℝ} (hA : 0 < A) (hN : 0 < N) :
    |A * size A N / (6 * N ^ 3) - 1| ≤ A / (6 * N) := by
  obtain ⟨h1, h2⟩ := size_bounds hA hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have e : A * (size A N : ℝ) / (6 * N ^ 3) - 1 = A / (6 * N ^ 3) * (size A N - 6 * (N:ℝ) ^ 3 / A) := by
    field_simp
  rw [e, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  calc _ ≤ A / (6 * N ^ 3) * 1 := by gcongr; linarith
    _ ≤ A / (6 * N) := by
      rw [mul_one]; gcongr
      calc (N:ℝ) = N ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hN' (by norm_num)

/-- **The risk before the stage.** -/
theorem rough_base (H : Good h) : ∃ C : ℝ, 0 < C ∧ ∀ N m : ℕ, 0 < N → Win N m →
    |rough h (size (slopeEnergy h) N) m - lead (slopeEnergy h) N m| ≤ C * (√N / N ^ 3) := by
  obtain ⟨C, hC, hb⟩ := H.unitDensity.bias_expansion
  have hA := H.energy
  set A := slopeEnergy h
  refine ⟨2 * C + A ^ 2, by positivity, fun N m hN hw => ?_⟩
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨w1, w2⟩ := hw.bounds
  have hm : (0:ℝ) < m := by exact_mod_cast hw.1
  obtain ⟨n1, n2⟩ := size_bounds hA hN
  set n := size A N
  have hn : (0:ℝ) < n := lt_of_lt_of_le (by positivity) n1
  have hs : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr hN'
  have hss : √(N:ℝ) * √N = N := Real.mul_self_sqrt (by linarith)
  have t1 : |bias (dens h) (1 / m) 0 - A / (12 * m ^ 2)| ≤ 2 * C * (√N / N ^ 3) := by
    refine (hb m hw.1).trans ?_
    have k1 : 9 / 10 * √(N:ℝ) ≤ √m := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    have k2 : (1:ℝ) / 2 * (N ^ 2 * √N) ≤ m ^ 2 * √m := by
      calc _ ≤ (9 / 10 * (N:ℝ)) ^ 2 * (9 / 10 * √N) := by
            have : 0 ≤ (N:ℝ) ^ 2 * √N := by positivity
            linarith
        _ ≤ _ := by gcongr
    calc _ ≤ C / (1 / 2 * (N ^ 2 * √N)) := by gcongr
      _ = _ := by
        have : (N:ℝ) ^ 3 = N ^ 2 * (√N * √N) := by rw [hss]; ring
        rw [this]; field_simp
  have t2 : |(m:ℝ) / n - A * m / (6 * N ^ 3)| ≤ A ^ 2 * (√N / N ^ 3) := by
    have e : (m:ℝ) / n - A * m / (6 * N ^ 3) =
        -(A * m / (6 * N ^ 3) * ((n - 6 * (N:ℝ) ^ 3 / A) / n)) := by field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) hn.le))]
    calc _ ≤ A * (11 / 10 * N) / (6 * N ^ 3) * (1 / (6 * (N:ℝ) ^ 3 / A)) := by
          gcongr; linarith
      _ = 11 / 360 * A ^ 2 / N ^ 2 * (1 / N ^ 3) := by field_simp; norm_num
      _ ≤ A ^ 2 * √N * (1 / N ^ 3) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        have : (1:ℝ) ≤ √N * N ^ 2 := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hN')
        nlinarith [sq_nonneg A]
      _ = _ := by ring
  have e : rough h n m - lead A N m = (bias (dens h) (1 / m) 0 - A / (12 * m ^ 2)) +
      ((m:ℝ) / n - A * m / (6 * N ^ 3)) := by rw [rough, lead]; field_simp; ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- The leading risk is least at N. -/
theorem lead_sub {A : ℝ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) : lead A N x - A / (4 * N ^ 2) =
    A / (12 * N ^ 2) * ((x / N - 1) ^ 2 * (2 * (x / N) + 1) / (x / N) ^ 2) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [lead]; field_simp; ring

theorem lead_ge {A : ℝ} (hA : 0 < A) (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    A / (4 * N ^ 2) ≤ lead A N x := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have := lead_sub (A := A) hN hx
  have h2 : 0 ≤ A / (12 * N ^ 2) * ((x / N - 1) ^ 2 * (2 * (x / N) + 1) / (x / N) ^ 2) := by
    positivity
  linarith

theorem lead_self {A : ℝ} (hN : 0 < N) : lead A N N = A / (4 * N ^ 2) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have := lead_sub (A := A) hN hN'
  rw [div_self hN'.ne'] at this
  simp at this; linarith

/-- The primitive of the increment. -/
def prim (k : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, k t

theorem dens_add (hh : MemLp h 2 (volume.restrict (Icc 0 1))) (hk : MemLp k 2 (volume.restrict (Icc 0 1)))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : dens (fun t => h t + k t) x = dens h x + prim k x := by
  have i {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Icc 0 1))) : IntervalIntegrable u volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
    exact (hu.integrable one_le_two).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)
  rw [dens_of_mem hx, dens_of_mem hx, prim, intervalIntegral.integral_add (i hh) (i hk)]
  ring

/-- **On each bin the density is nearly the line through its mean.** -/
theorem near_line (H : Good h) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x y, |h x - h y| ≤ L * |x - y|)
    (hm : 0 < m) {j : ℕ} (hj : j < m) {x : ℝ} (hx : x ∈ ucell m j) :
    |dens h x - m * pr (dens h) m j - h ((j + 1 / 2) / m) * (x - (j + 1 / 2) / m)| ≤ L / m ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set c := ((j:ℝ) + 1 / 2) / m
  set a := (j:ℝ) / m
  have ec : c = a + 1 / (2 * m) := by simp only [c, a]; field_simp
  have eb : ((j:ℝ) + 1) / m = a + 2 * (1 / (2 * m)) := by simp only [a]; field_simp
  have hd : 0 < 1 / (2 * (m:ℝ)) := by positivity
  set d := 1 / (2 * (m:ℝ)) with hddef
  have hS := ucell_subset hm hj
  have hc := H.continuous
  have hcm : c ∈ ucell m j := (mem_ucell m j c).mpr ⟨by linarith, by linarith⟩
  have cl {y : ℝ} (hy : y ∈ ucell m j) : |y - c| ≤ d := by
    obtain ⟨y1, y2⟩ := (mem_ucell m j y).mp hy
    rw [abs_le]; constructor <;> linarith
  let r : ℝ → ℝ := fun y => dens h y - dens h c - h c * (y - c)
  have hr {y : ℝ} (hy : y ∈ ucell m j) : |r y| ≤ L * d ^ 2 := by
    have e : r y = ∫ t in c..y, (h t - h c) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (by simp),
        intervalIntegral.integral_const, smul_eq_mul,
        ← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 _)
          (hc.intervalIntegrable 0 _)]
      simp only [r]
      rw [dens_of_mem (Ioc_subset_Icc_self (hS hy)), dens_of_mem (Ioc_subset_Icc_self (hS hcm))]
      ring
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := y)
      (f := fun t => h t - h c) (C := L * d) fun t ht => by
        refine (hL t c).trans ?_
        have : |t - c| ≤ |y - c| := by
          have := uIoc_subset_uIcc ht
          exact abs_sub_left_of_mem_uIcc this
        gcongr
        exact this.trans (cl hy)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [pow_two, ← mul_assoc]
    gcongr
    exact cl hy
  have cD : ContinuousOn (dens h) (Icc 0 1) := H.unitH1.continuousOn
  have iD : IntegrableOn (dens h) (ucell m j) :=
    cD.integrableOn_Icc.mono_set (hS.trans Ioc_subset_Icc_self)
  have i1 : IntegrableOn (fun y : ℝ => y - c) (ucell m j) :=
    (Continuous.integrableOn_Icc (by fun_prop) (a := 0) (b := 1)).mono_set
      (hS.trans Ioc_subset_Icc_self)
  have i0 : IntegrableOn (fun _ : ℝ => dens h c) (ucell m j) :=
    integrableOn_const (volume_ucell_ne m j)
  have ep : m * pr (dens h) m j = dens h c + m * ∫ y in ucell m j, r y := by
    have i2 : Integrable (fun y => dens h y - dens h c) (volume.restrict (ucell m j)) := iD.sub i0
    simp only [r]
    rw [integral_sub i2 (Integrable.const_mul i1 _), integral_sub iD i0, integral_const_mul,
      (integral_centered hm j).1, setIntegral_const, volume_ucell hm, smul_eq_mul, pr_eq]
    field_simp; ring
  have b1 := abs_ucell_le hm j (u := r) fun y hy => hr hy
  have b2 : |m * ∫ y in ucell m j, r y| ≤ L * d ^ 2 := by
    rw [abs_mul, abs_of_pos hm']
    rw [le_div_iff₀ hm'] at b1; linarith
  have e : dens h x - m * pr (dens h) m j - h c * (x - c) = r x - m * ∫ y in ucell m j, r y := by
    rw [ep]; simp only [r]; ring
  rw [e]
  have e2 : L * d ^ 2 = L / m ^ 2 / 4 := by rw [hddef]; field_simp; norm_num
  have := hr hx
  have : 0 ≤ L / (m:ℝ) ^ 2 := by positivity
  refine (abs_sub _ _).trans ?_
  linarith

end OracleCount.RegularSecond.Values
