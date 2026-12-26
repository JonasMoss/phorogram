module

public import RegularSecond.LineSpline.Wave

/-! # Only few integers have a large wave

The product $\psi=v_K(v-v_\delta)$ is folded onto the unit interval, and Bessel is applied to the pieces.
The norm of the folded function is at most $\sum_i\sup_i|v_K|\,\|v-v_\delta\|_i$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol)
open OracleCount.RegularSecond.Spline (cs wav wav_abs mul_bdd_memLp av av_memLp av_sup wave_sum)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {v r : ℝ → ℝ} {C T δ h x : ℝ} {m K : ℕ} {j : ℤ}

/-- Bessel for the product of a coarse step function and any function on the line. -/
theorem fold_bessel (hv : MemLp v 2 volume) (hr : MemLp r 2 volume) (hK : 0 < K) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 0 < m) : ∑ m ∈ S, (∫ x, avg v (1 / K) 0 x * r x * wav (m * x)) ^ 2 ≤
      K * (∫ x, v x ^ 2) * ∫ x, r x ^ 2 := by
  have hh : (0:ℝ) < 1 / K := by positivity
  have ha := memLp_avg (a := 0) hh hv
  set T : ℕ → ℝ := fun m => ∫ x, avg v (1 / K) 0 x * r x * wav (m * x) with hT
  set Q := ∑ m ∈ S, T m ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s1 : HasSum (fun i : ℤ => ∑ m ∈ S, T m * ∫ x, sh i (fun x => avg v (1 / K) 0 x * r x * wav (m * x)) x ∂unitVol)
      (∑ m ∈ S, T m * T m) := hasSum_sum fun m _ => (units (int3 ha hr m)).mul_left _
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
      have e (m : ℕ) : ∫ x, sh i (fun x => avg v (1 / K) 0 x * r x * wav (m * x)) x ∂unitVol =
          ∫ x, ψ x * wav (m * x) ∂unitVol := by
        refine integral_congr_ae ?_
        filter_upwards [unit_ae] with x hx
        simp only [sh, sh_wav, hψd]
        rw [sh_avg hK i v hx]
      simp only [e]
      have h2 := wave_sum hψ S hS
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq S T fun m => ∫ x, ψ x * wav (m * x) ∂unitVol
      have h4 : (∑ m ∈ S, T m * ∫ x, ψ x * wav (m * x) ∂unitVol) ^ 2 ≤ Q * (K * V * R) :=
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

/-- **Off few m.** -/
theorem wave_few (M : Mod U v C 1) (hU : IsDom U) (hδ : 0 < δ) (h1 : δ ≤ 1) (hK : 0 < K) {t : ℝ}
    (ht : 0 < t) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 0 < m ∧ √(2 * C * (1 / K)) * √(2 * C * δ) + t < |wave v δ m|) :
    (S.card : ℝ) ≤ K * (∫ x, v x ^ 2) * (2 * C * δ) / t ^ 2 := by
  have hh : (0:ℝ) < 1 / K := by positivity
  have hK1 : (1:ℝ) / K ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
  have hv := M.sq
  have ha := memLp_avg (a := 0) hh hv
  have hr := dev_memLp hδ hv
  have hr' := dev_memLp hh hv
  have key (m : ℕ) (hm : m ∈ S) : t ^ 2 ≤ (∫ x, avg v (1 / K) 0 x * dev v δ x * wav (m * x)) ^ 2 := by
    have e : wave v δ m = (∫ x, dev v (1 / K) x * dev v δ x * wav (m * x)) +
        ∫ x, avg v (1 / K) 0 x * dev v δ x * wav (m * x) := by
      rw [← integral_add (int3 hr' hr m) (int3 ha hr m), wave]
      congr 1; ext x; simp only [dev]; ring
    have h2 := (cs3 hr' hr m).trans (mul_le_mul (dev_norm M hU hh hK1) (dev_norm M hU hδ h1)
      (sqrt_nonneg _) (sqrt_nonneg _))
    have h3 := (hS m hm).2
    rw [e] at h3
    have h4 := abs_add_le (∫ x, dev v (1 / K) x * dev v δ x * wav (m * x))
      (∫ x, avg v (1 / K) 0 x * dev v δ x * wav (m * x))
    rw [← sq_abs (∫ x, avg v (1 / K) 0 x * dev v δ x * wav (m * x))]
    exact pow_le_pow_left₀ ht.le (by linarith) 2
  have hV : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum S _ _ key).trans
    ((fold_bessel hv hr hK S fun m hm => (hS m hm).1).trans
      (mul_le_mul_of_nonneg_left (M.var hU hδ h1) (by positivity)))

end OracleCount.RegularSecond.LineSpline
