module
public import RegularSecond.Continuous.RealBesselWave

/-! # Exceptional separated real frequencies on the line

On each translated unit interval the translation changes the phase by
a frequency-dependent amount. The real-frequency Bessel bound is uniform
in these phases, so we can sum the pieces without truncating the line. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol unitVol_int cont_memLp)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
variable {ι : Type*} {ψ : ℝ → ℝ} {S : Finset ι} {μ : ι → ℝ}

open LineSpline
open Spline (cs wav wav_abs mul_bdd_memLp int_mul_bdd_sq_le av av_memLp av_sup)

variable {U : Set ℝ} {u v w r : ℝ → ℝ} {C δ : ℝ} {K : ℕ}

def wave (v : ℝ → ℝ) (δ μ b : ℝ) : ℝ :=
  ∫ x, v x * LineSpline.dev v δ x * wav (μ * x - b)

private theorem measurable_wave (μ b : ℝ) : Measurable (fun x => wav (μ * x - b)) :=
  Spline.measurable_wav.comp (by fun_prop : Measurable (fun x : ℝ => μ * x - b))

theorem cs3 (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (μ b : ℝ) :
    |∫ x, u x * w x * wav (μ * x - b)| ≤ √(∫ x, u x ^ 2) * √(∫ x, w x ^ 2) := by
  have h1 := mul_bdd_memLp hw (measurable_wave μ b) fun x => wav_abs _
  simp only [mul_assoc]
  exact (cs hu h1).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (int_mul_bdd_sq_le hw (measurable_wave μ b) fun x => wav_abs _)) (sqrt_nonneg _))

theorem int3 (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (μ b : ℝ) :
    Integrable fun x => u x * w x * wav (μ * x - b) := by
  have h1 := mul_bdd_memLp hw (measurable_wave μ b) fun x => wav_abs _
  have : Integrable (fun x => u x * (w x * wav (μ * x - b))) := hu.integrable_mul h1
  simpa only [mul_assoc] using this

/-- Bessel for the product of a coarse step function and any function on the line. -/
theorem fold_bessel (hv : MemLp v 2 volume) (hr : MemLp r 2 volume) (hK : 0 < K) (S : Finset ι)
    (hμ : ∀ i ∈ S, 1 ≤ μ i) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |μ i - μ j|)
    (b : ι → ℝ) : ∑ m ∈ S, (∫ x, avg v (1 / K) 0 x * r x * wav (μ m * x - b m)) ^ 2 ≤
      K * (∫ x, v x ^ 2) * ∫ x, r x ^ 2 := by
  have hh : (0:ℝ) < 1 / K := by positivity
  have ha := memLp_avg (a := 0) hh hv
  set T : ι → ℝ := fun m => ∫ x, avg v (1 / K) 0 x * r x * wav (μ m * x - b m) with hT
  set Q := ∑ m ∈ S, T m ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s1 : HasSum (fun i : ℤ => ∑ m ∈ S, T m * ∫ x, sh i (fun x => avg v (1 / K) 0 x * r x * wav (μ m * x - b m)) x ∂unitVol)
      (∑ m ∈ S, T m * T m) := hasSum_sum fun m _ => (units (int3 ha hr (μ m) (b m))).mul_left _
  have key := sum_cs (c := √K * √Q) (by positivity) s1 (units hv.integrable_sq) (units hr.integrable_sq)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
    fun i => by
      set V := ∫ x, sh i (fun x => v x ^ 2) x ∂unitVol
      set R := ∫ x, sh i (fun x => r x ^ 2) x ∂unitVol
      have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
      have hR : 0 ≤ R := integral_nonneg fun _ => sq_nonneg _
      have hvi := sh_memLp hv i
      have hri := sh_memLp hr i
      set ψ : ℝ → ℝ := fun x => av K (sh i v) x * sh i r x with hψd
      have hb (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : av K (sh i v) x ^ 2 ≤ K * V := av_sup hK hvi hx
      have hψ : MemLp ψ 2 unitVol := by
        refine (hri.const_mul √(K * V)).mono ((av_memLp hK _).aestronglyMeasurable.mul
          hri.aestronglyMeasurable) ?_
        filter_upwards [unit_ae] with x hx
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_le_sqrt (hb x hx)) (norm_nonneg _)
      have hψ2 : ∫ x, ψ x ^ 2 ∂unitVol ≤ K * V * R := by
        calc _ ≤ ∫ x, K * V * sh i r x ^ 2 ∂unitVol := by
              refine integral_mono_ae hψ.integrable_sq (hri.integrable_sq.const_mul _) ?_
              filter_upwards [unit_ae] with x hx
              rw [hψd, mul_pow]
              exact mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg _)
          _ = _ := by rw [integral_const_mul]; rfl
      have e (m : ι) : ∫ x, sh i (fun x => avg v (1 / K) 0 x * r x * wav (μ m * x - b m)) x ∂unitVol =
          ∫ x, ψ x * wav (μ m * x - (b m - μ m * i)) ∂unitVol := by
        refine integral_congr_ae ?_
        filter_upwards [unit_ae] with x hx
        simp only [sh, hψd]
        rw [sh_avg hK i v hx, show μ m * (x + i) - b m = μ m * x - (b m - μ m * i) by ring]
      simp only [e]
      have h2 := wave_sum hψ hμ hsep (fun m => b m - μ m * i)
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq S T fun m => ∫ x, ψ x * wav (μ m * x - (b m - μ m * i)) ∂unitVol
      have h4 : (∑ m ∈ S, T m * ∫ x, ψ x * wav (μ m * x - (b m - μ m * i)) ∂unitVol) ^ 2 ≤ Q * (K * V * R) :=
        h3.trans (mul_le_mul_of_nonneg_left (h2.trans hψ2) hQ0)
      refine (abs_le_sqrt h4).trans_eq ?_
      rw [sqrt_mul hQ0, sqrt_mul (by positivity), sqrt_mul (by positivity)]; ring
  have e2 : ∑ m ∈ S, T m * T m = Q := Finset.sum_congr rfl fun m _ => by ring
  rw [e2, abs_of_nonneg hQ0] at key
  have hV : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hR : 0 ≤ ∫ x, r x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h5 := pow_le_pow_left₀ hQ0 key 2
  have e3 : (√K * √Q * (√(∫ x, v x ^ 2) * √(∫ x, r x ^ 2))) ^ 2 =
      Q * (K * (∫ x, v x ^ 2) * ∫ x, r x ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt hQ0, sq_sqrt hV, sq_sqrt hR]
    ring
  rw [e3, pow_two] at h5
  rcases hQ0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left h5 h

private theorem wave_le_coarse (M : LineSpline.Mod U v C 1) (hU : IsDom U)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hK : 0 < K) (μ b : ℝ) :
    |wave v δ μ b| ≤ √(2 * C * (1 / K)) * √(2 * C * δ) +
      |∫ x, avg v (1 / K) 0 x * dev v δ x * wav (μ * x - b)| := by
  have hh : (0:ℝ) < 1 / K := by positivity
  have hK1 : (1:ℝ) / K ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
  have hv := M.sq
  have ha := memLp_avg (a := 0) hh hv
  have hr := dev_memLp hδ hv
  have hr' := dev_memLp hh hv
  have e : wave v δ μ b = (∫ x, dev v (1 / K) x * dev v δ x * wav (μ * x - b)) +
      ∫ x, avg v (1 / K) 0 x * dev v δ x * wav (μ * x - b) := by
    rw [← integral_add (int3 hr' hr μ b) (int3 ha hr μ b), wave]
    congr 1; ext x; simp only [dev]; ring
  have h2 := (cs3 hr' hr μ b).trans (mul_le_mul (dev_norm M hU hh hK1) (dev_norm M hU hδ h1)
    (sqrt_nonneg _) (sqrt_nonneg _))
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h2 le_rfl)

/-- Squared energy over separated frequencies at auxiliary resolution K. -/
theorem wave_energy (M : LineSpline.Mod U v C 1) (hU : IsDom U)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hK : 0 < K) (S : Finset ι)
    (hμ : ∀ i ∈ S, 1 ≤ μ i) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |μ i - μ j|)
    (b : ι → ℝ) :
    ∑ i ∈ S, wave v δ (μ i) (b i) ^ 2 ≤
      2 * (S.card * (2 * C * (1 / K)) + K * (∫ x, v x ^ 2)) * (2 * C * δ) := by
  have hC := M.pos
  let T := fun i => ∫ x, avg v (1 / K) 0 x * dev v δ x * wav (μ i * x - b i)
  have hV : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hT : ∑ i ∈ S, T i ^ 2 ≤ K * (∫ x, v x ^ 2) * (2 * C * δ) :=
    (fold_bessel M.sq (dev_memLp hδ M.sq) hK S hμ hsep b).trans
      (mul_le_mul_of_nonneg_left (M.var hU hδ h1) (by positivity))
  let A := √(2 * C * (1 / (K:ℝ))) * √(2 * C * δ)
  have hA : A ^ 2 = 2 * C * (1 / K) * (2 * C * δ) := by
    unfold A
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  calc _ ≤ ∑ i ∈ S, (2 * A ^ 2 + 2 * T i ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := pow_le_pow_left₀ (abs_nonneg _) (wave_le_coarse M hU hδ h1 hK (μ i) (b i)) 2
          change |wave v δ (μ i) (b i)| ^ 2 ≤ (A + |T i|) ^ 2 at h
          rw [sq_abs] at h
          nlinarith [sq_nonneg (A - |T i|), sq_abs (T i)]
       _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hA, ← Finset.mul_sum]
          linarith

/-- Only a few separated frequencies can exceed the threshold. -/
theorem wave_few (M : LineSpline.Mod U v C 1) (hU : IsDom U) (hδ : 0 < δ) (h1 : δ ≤ 1) (hK : 0 < K) {t : ℝ}
    (ht : 0 < t) (S : Finset ι)
    (hμ : ∀ i ∈ S, 1 ≤ μ i) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |μ i - μ j|)
    (b : ι → ℝ)
    (hS : ∀ m ∈ S, √(2 * C * (1 / K)) * √(2 * C * δ) + t < |wave v δ (μ m) (b m)|) :
    (S.card : ℝ) ≤ K * (∫ x, v x ^ 2) * (2 * C * δ) / t ^ 2 := by
  have key (m : ι) (hm : m ∈ S) :
      t ^ 2 ≤ (∫ x, avg v (1 / K) 0 x * dev v δ x * wav (μ m * x - b m)) ^ 2 := by
    rw [← sq_abs (∫ x, avg v (1 / K) 0 x * dev v δ x * wav (μ m * x - b m))]
    exact pow_le_pow_left₀ ht.le (le_of_add_le_add_left
      ((hS m hm).le.trans (wave_le_coarse M hU hδ h1 hK (μ m) (b m)))) 2
  have hV : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum S _ _ key).trans
    ((fold_bessel M.sq (dev_memLp hδ M.sq) hK S hμ hsep b).trans
      (mul_le_mul_of_nonneg_left (M.var hU hδ h1) (by positivity)))

end OracleCount.RegularSecond.Continuous
