module

public import RegularSecond.Aggregate.PhaseWave
public import RegularSecond.LineSpline.Exception
public import RegularSecond.Spline.Bessel
public import RegularSecond.LineSpline.NoiseMain
public import RegularSecond.LineSpline.Inputs

/-! # Exceptional counts with moving grid origins

An arbitrary deterministic real edge b m is allowed at every count.
At each Fourier harmonic the translated cosines remain orthogonal.
The folding and power estimates follow LineSpline.Few and LineSpline.Exception.
-/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.GeneralPilot (unitVol)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases.Moving
open LineSpline
open Spline (wav wav_hasSum l2_int Ord ord_small av av_memLp av_sup)

variable {ψ : ℝ → ℝ}

def basis (b : ℕ → ℝ) (l m : ℕ) (x : ℝ) :=
  (if m = 0 then 1 else √2) * cos (2 * π * (l * m) * (x - b m))

theorem basis_cont (b : ℕ → ℝ) (l m : ℕ) : Continuous (basis b l m) := by
  unfold basis
  fun_prop

theorem cos_freq (i : ℤ) (a : ℝ) :
    (∫ x in (0:ℝ)..1, cos (2 * π * i * x + a)) = if i = 0 then cos a else 0 := by
  by_cases hi : i = 0
  · simp [hi]
  have hk : 2 * π * (i:ℝ) ≠ 0 := by
    have : (i:ℝ) ≠ 0 := by exact_mod_cast hi
    positivity
  rw [intervalIntegral.integral_comp_mul_left (fun y => cos (y + a)) hk,
    intervalIntegral.integral_comp_add_right cos, integral_cos,
    show 2 * π * (i:ℝ) * 1 + a = a + i * (2 * π) by ring, sin_add_int_mul_two_pi]
  simp [hi]

theorem basis_ortho (b : ℕ → ℝ) {l : ℕ} (hl : 0 < l) :
    GeneralPilot.Series.Ortho (basis b l) := by
  intro j k
  let a := (l:ℤ) * (k + (j:ℤ))
  let d := (l:ℤ) * (k - (j:ℤ))
  let r (m : ℕ) := -(2 * π * (l * m) * b m)
  let u (m : ℕ) : ℝ := if m = 0 then 1 else √2
  have e (x : ℝ) : basis b l k x * basis b l j x = u k * u j / 2 *
      (cos (2 * π * a * x + (r k + r j)) + cos (2 * π * d * x + (r k - r j))) := by
    have ha : 2 * π * a * x + (r k + r j) = 2 * π * (l*k) * (x-b k) +
        2 * π * (l*j) * (x-b j) := by unfold a r; push_cast; ring
    have hd : 2 * π * d * x + (r k - r j) = 2 * π * (l*k) * (x-b k) -
        2 * π * (l*j) * (x-b j) := by unfold d r; push_cast; ring
    rw [ha, hd, cos_add, cos_sub]
    unfold basis u
    ring
  have hi (i : ℤ) (t : ℝ) : IntervalIntegrable (fun x => cos (2 * π * i * x + t)) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => cos (2 * π * i * x + t))).intervalIntegrable _ _
  unfold GeneralPilot.Series.coef
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi a _) (hi d _),
    cos_freq, cos_freq]
  have hl' : (l:ℤ) ≠ 0 := by omega
  by_cases h : j = k
  · subst j
    by_cases hk : k = 0
    · simp [hk, u, a, d, r]; norm_num
    · have ha : a ≠ 0 := mul_ne_zero hl' (by omega)
      simp [ha, d, u, hk, Real.mul_self_sqrt]
  · have ha : a ≠ 0 := mul_ne_zero hl' (by omega)
    have hd : d ≠ 0 := mul_ne_zero hl' (by omega)
    simp [ha, hd, h]

/-- Bessel's inequality for cosines. -/
theorem bessel (b : ℕ → ℝ) {l : ℕ} (hl : 0 < l) (hψ : MemLp ψ 2 unitVol) (F : Finset ℕ) :
    ∑ k ∈ F, (∫ x, basis b l k x * ψ x ∂unitVol) ^ 2 ≤ ∫ x, ψ x ^ 2 ∂unitVol := by
  classical
  let w : ℕ → ℝ := fun k => if k ∈ F then 1 else 0
  have hw (k : ℕ) : w k ∈ Icc (0:ℝ) 1 := by simp only [w]; split_ifs <;> simp
  have h := GeneralPilot.Series.contraction (m := F.sup id) (basis_cont b l)
    (basis_ortho b hl) hw hψ
  rw [GeneralPilot.Series.apply_eq (basis_cont b l) hψ,
    GeneralPilot.Series.energy (basis_cont b l) (basis_ortho b hl),
    GeneralPilot.unitVol_int] at h
  refine le_trans (le_of_eq ?_) h
  have hs : F ⊆ Finset.range (F.sup id + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  rw [← Finset.sum_subset hs fun k _ hk => by simp [w, hk]]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [w, hk, GeneralPilot.Series.coef, GeneralPilot.unitVol_int]

theorem cos_mul_int (hψ : MemLp ψ 2 unitVol) (a b : ℝ) :
    Integrable (fun t => ψ t * cos (a * (t - b))) unitVol := by
  refine (l2_int hψ).mono (hψ.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

theorem wave_hasSum (b : ℕ → ℝ) (hψ : MemLp ψ 2 unitVol) (m : ℕ) :
    HasSum (fun k : ℕ => 1 / (k:ℝ) ^ 2 * ∫ t, ψ t * cos (2 * π * (k * m) * (t - b m)) ∂unitVol)
      (-(2 * π ^ 2) * ∫ t, ψ t * wav (m * (t - b m)) ∂unitVol) := by
  have h2 : Summable fun k : ℕ => 1 / (k:ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr one_lt_two
  have h := hasSum_integral_of_dominated_convergence (μ := unitVol)
    (F := fun (k : ℕ) t => 1 / (k:ℝ) ^ 2 * (ψ t * cos (2 * π * (k * m) * (t - b m))))
    (f := fun t => -(2 * π ^ 2) * (ψ t * wav (m * (t - b m))))
    (fun k t => 1 / (k:ℝ) ^ 2 * ‖ψ t‖)
    (fun k => ((cos_mul_int hψ _ _).const_mul _).aestronglyMeasurable)
    (fun k => .of_forall fun t => by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ) ^ 2)]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _))
    (.of_forall fun t => h2.mul_right _)
    (by simp_rw [tsum_mul_right]; exact (l2_int hψ).norm.const_mul _)
    (.of_forall fun t => by
      convert (wav_hasSum (m * (t - b m))).mul_left (ψ t) using 1
      · ext k; rw [show 2 * π * (k * m) * (t - b m) = 2 * π * k * (m * (t - b m)) by ring]; ring
      · ring)
  simpa only [integral_const_mul] using h

/-- **Almost orthogonality.** -/
theorem wave_sum (b : ℕ → ℝ) (hψ : MemLp ψ 2 unitVol) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) :
    ∑ m ∈ S, (∫ t, ψ t * wav (m * (t - b m)) ∂unitVol) ^ 2 ≤ ∫ t, ψ t ^ 2 ∂unitVol := by
  set T : ℕ → ℝ := fun m => ∫ t, ψ t * wav (m * (t - b m)) ∂unitVol
  set c : ℕ → ℕ → ℝ := fun k m => ∫ t, ψ t * cos (2 * π * (k * m) * (t - b m)) ∂unitVol
  set P := ∫ t, ψ t ^ 2 ∂unitVol
  set Q := ∑ m ∈ S, T m ^ 2
  have hP : 0 ≤ P := integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : HasSum (fun k : ℕ => 1 / (k:ℝ) ^ 2 * ∑ m ∈ S, T m * c k m) (-(2 * π ^ 2) * Q) := by
    have := hasSum_sum fun m (_ : m ∈ S) => (wave_hasSum b hψ m).mul_left (T m)
    convert this using 1
    · ext k; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by simp only [c]; ring
    · simp only [Q, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by simp only [T]; ring
  have h2 (k : ℕ) : |∑ m ∈ S, T m * c k m| ≤ √Q * √P ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact .inr hk
    left
    have h3 : ∑ m ∈ S, c k m ^ 2 ≤ P := by
      have := bessel b hk hψ S
      refine (Finset.sum_le_sum fun m hm => ?_).trans this
      have e : ∫ x, basis b k m x * ψ x ∂unitVol = √2 * c k m := by
        simp only [c]
        rw [← integral_const_mul]
        congr 1; ext x
        rw [basis, ite_eq_right (hS m hm).ne']
        ring
      rw [e, mul_pow, sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg (c k m)]
    rw [← sqrt_mul hQ]
    refine abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq S T (c k)).trans ?_)
    gcongr
  have h4 : 2 * π ^ 2 * Q ≤ π ^ 2 / 6 * (√Q * √P) := by
    have h5 := (hasSum_zeta_two).mul_right (√Q * √P)
    have h6 := h1.norm_le_of_bounded h5 fun k => ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hQ] at h6
      exact h6
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      rcases h2 k with h | h
      · gcongr
      · simp [h]
  have h7 : √Q * √Q = Q := mul_self_sqrt hQ
  have h8 : √P * √P = P := mul_self_sqrt hP
  have hpi : 0 < π ^ 2 := by positivity
  have h9 : 12 * Q ≤ √Q * √P := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hpi]
  nlinarith [sq_nonneg (√Q - √P)]


variable {U : Set ℝ} {v r : ℝ → ℝ} {C T δ h x : ℝ} {m K : ℕ} {j : ℤ}

/-- Bessel for the product of a coarse step function and any function on the line. -/
theorem fold_bessel (b : ℕ → ℝ) (hv : MemLp v 2 volume) (hr : MemLp r 2 volume) (hK : 0 < K) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 0 < m) : ∑ m ∈ S, (∫ x, avg v (1 / K) 0 x * r x * wav (m * (x - b m))) ^ 2 ≤
      K * (∫ x, v x ^ 2) * ∫ x, r x ^ 2 := by
  have hh : (0:ℝ) < 1 / K := by positivity
  have ha := memLp_avg (a := 0) hh hv
  set T : ℕ → ℝ := fun m => ∫ x, avg v (1 / K) 0 x * r x * wav (m * (x - b m)) with hT
  set Q := ∑ m ∈ S, T m ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s1 : HasSum (fun i : ℤ => ∑ m ∈ S, T m * ∫ x, sh i (fun x => avg v (1 / K) 0 x * r x * wav (m * (x - b m))) x ∂unitVol)
      (∑ m ∈ S, T m * T m) := hasSum_sum fun m _ => (units (int3 (b m) ha hr m)).mul_left _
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
      have e (m : ℕ) : ∫ x, sh i (fun x => avg v (1 / K) 0 x * r x * wav (m * (x - b m))) x ∂unitVol =
          ∫ x, ψ x * wav (m * (x - b m)) ∂unitVol := by
        refine integral_congr_ae ?_
        filter_upwards [unit_ae] with x hx
        simp only [sh, hψd]
        rw [show x + (i:ℝ) - b m = x - b m + i by ring, sh_wav]
        rw [sh_avg hK i v hx]
      simp only [e]
      have h2 := wave_sum b hψ S hS
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq S T fun m => ∫ x, ψ x * wav (m * (x - b m)) ∂unitVol
      have h4 : (∑ m ∈ S, T m * ∫ x, ψ x * wav (m * (x - b m)) ∂unitVol) ^ 2 ≤ Q * (K * V * R) :=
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
theorem wave_few (b : ℕ → ℝ) (M : LineSpline.Mod U v C 1) (hU : IsDom U) (hδ : 0 < δ) (h1 : δ ≤ 1) (hK : 0 < K) {t : ℝ}
    (ht : 0 < t) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 0 < m ∧ √(2 * C * (1 / K)) * √(2 * C * δ) + t < |wave (b m) v δ m|) :
    (S.card : ℝ) ≤ K * (∫ x, v x ^ 2) * (2 * C * δ) / t ^ 2 := by
  have hh : (0:ℝ) < 1 / K := by positivity
  have hK1 : (1:ℝ) / K ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
  have hv := M.sq
  have ha := memLp_avg (a := 0) hh hv
  have hr := dev_memLp hδ hv
  have hr' := dev_memLp hh hv
  have key (m : ℕ) (hm : m ∈ S) : t ^ 2 ≤ (∫ x, avg v (1 / K) 0 x * dev v δ x * wav (m * (x - b m))) ^ 2 := by
    have e : wave (b m) v δ m = (∫ x, dev v (1 / K) x * dev v δ x * wav (m * (x - b m))) +
        ∫ x, avg v (1 / K) 0 x * dev v δ x * wav (m * (x - b m)) := by
      rw [← integral_add (int3 (b m) hr' hr m) (int3 (b m) ha hr m), wave]
      congr 1; ext x; simp only [dev]; ring
    have h2 := (cs3 (b m) hr' hr m).trans (mul_le_mul (dev_norm M hU hh hK1) (dev_norm M hU hδ h1)
      (sqrt_nonneg _) (sqrt_nonneg _))
    have h3 := (hS m hm).2
    rw [e] at h3
    have h4 := abs_add_le (∫ x, dev v (1 / K) x * dev v δ x * wav (m * (x - b m)))
      (∫ x, avg v (1 / K) 0 x * dev v δ x * wav (m * (x - b m)))
    rw [← sq_abs (∫ x, avg v (1 / K) 0 x * dev v δ x * wav (m * (x - b m)))]
    exact pow_le_pow_left₀ ht.le (by linarith) 2
  have hV : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum S _ _ key).trans
    ((fold_bessel b hv hr hK S fun m hm => (hS m hm).1).trans
      (mul_le_mul_of_nonneg_left (M.var hU hδ h1) (by positivity)))

variable {f f' : ℝ → ℝ} {c : ℝ} {n : ℕ}
open Formula (lev lev_le)

open Classical in
/-- The exceptional grids. -/
def bad (b : ℕ → ℝ) (v : ℝ → ℝ) (C c : ℝ) (n : ℕ) : Finset ℕ :=
  (window (LineSpline.pr v) (1 / 20) n).filter fun m =>
    thr C c * (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) < |wave (b m) v (gap4 c n) m|

theorem mem_bad (b : ℕ → ℝ) : m ∈ bad b v C c n ↔ m ∈ window (LineSpline.pr v) (1 / 20) n ∧
    thr C c * (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) < |wave (b m) v (gap4 c n) m| := by
  classical
  simp [bad]

theorem bad_card (b : ℕ → ℝ) (D : LineSpline.Dens univ f v C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((bad b v C c n).card : ℝ) ≤ bestCount (LineSpline.pr v) n ^ (13 / 20 : ℝ) := by
  have hA := D.energy_pos
  have hC := D.mod.pos
  set A := ∫ x, v x ^ 2 with hAd
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  set a := (slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  filter_upwards [nums D hc, window_near hA (by norm_num : (1 / 20 : ℝ) < 1 / 4),
    ord_small (2 * A * (2 * C * c)) (a := 31 / 300 - 1 / 4 + 2 * (1 / 6 + 1 / 100))
      (b := 13 / 60) (ε := a ^ (13 / 20 : ℝ)) (by norm_num) (by positivity)] with n O h1 h2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  set δ := gap4 c n
  have hδ : 0 < δ := O.pos
  set K := ⌈(n:ℝ) ^ (31 / 300 : ℝ)⌉₊
  have hp1 : 1 ≤ (n:ℝ) ^ (31 / 300 : ℝ) := one_le_rpow hn1 (by norm_num)
  have hK0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK1 : (n:ℝ) ^ (31 / 300 : ℝ) ≤ K := Nat.le_ceil _
  have hK2 : (K:ℝ) ≤ 2 * (n:ℝ) ^ (31 / 300 : ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ) ^ (31 / 300 : ℝ))).le
    linarith
  set t := (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have hthr : √(2 * C * (1 / K)) * √(2 * C * δ) + t ≤ thr C c * t := by
    have o1 : Ord n ((K:ℝ)⁻¹) 1 (-(31 / 300)) := by
      simpa using Ord.inv hn one_pos (by rw [one_mul]; exact hK1)
    have k := Ord.const (N := (n:ℝ)) (show 0 ≤ 2 * C by positivity)
    have b3 := (((k.mul hn o1).sqrt hn).mul hn ((k.mul hn O.d).sqrt hn)).2
    rw [show (0 + -(31 / 300)) / 2 + (0 + -(1 / 4)) / 2 = (-(1 / 6 + 1 / 100) : ℝ) by norm_num,
      mul_one] at b3
    rw [thr, one_div]
    change √(2 * C * (K:ℝ)⁻¹) * √(2 * C * δ) ≤ _ * t at b3
    linarith
  have h3 := wave_few b D.mod D.dom hδ O.le hK0 ht0 (bad b v C c n) fun m hm => by
    obtain ⟨m1, m2⟩ := (mem_bad b).mp hm
    exact ⟨(O.menu m (O.close m (h1 m m1)).1).1, hthr.trans_lt m2⟩
  refine h3.trans ?_
  have o : Ord n (K * A * (2 * C * δ) / t ^ 2) (2 * A * (2 * C * c))
      (31 / 300 - 1 / 4 + 2 * (1 / 6 + 1 / 100)) := by
    refine ⟨by positivity, ?_⟩
    have b1 : 2 * C * δ ≤ 2 * C * c * (n:ℝ) ^ (-(1/4) : ℝ) := by
      rw [mul_assoc (2 * C)]; exact mul_le_mul_of_nonneg_left O.d.2 (by positivity)
    have e : (t ^ 2)⁻¹ = (n:ℝ) ^ (2 * (1 / 6 + 1 / 100) : ℝ) := by
      rw [ht, ← rpow_natCast, ← rpow_mul hn.le, ← rpow_neg hn.le]; congr 1; push_cast; ring
    rw [div_eq_mul_inv _ (t ^ 2), e, rpow_add hn, sub_eq_add_neg, rpow_add hn]
    calc _ ≤ (2 * (n:ℝ) ^ (31 / 300 : ℝ)) * A * (2 * C * c * (n:ℝ) ^ (-(1/4) : ℝ)) *
          (n:ℝ) ^ (2 * (1 / 6 + 1 / 100) : ℝ) := by gcongr
      _ = _ := by ring
  refine (h2 _ o).trans_eq ?_
  rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num

/-- Uniform in the choice of deterministic short lists in the central window. -/
theorem list_rate (a : ℕ → ℝ) (hf : LineH1 univ f f')
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') :
    ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ window (LineSpline.pr v) (1/20) n →
      (S.card : ℝ) ≤ bestCount (LineSpline.pr v) n ^ (13/20 : ℝ) →
      sampleLaw f n {X | ¬ ∀ m ∈ S,
        risk f n (1/m) (a m) - 96 / 100 * lineScale f f' n ≤ loss f (1/m) (a m) X} ≤
        ENNReal.ofReal ((n:ℝ)^(-α)) := by
  have hA := D.energy_pos
  let e : ℝ := 1 / 100
  have he0 : 0 < e := by norm_num [e]
  have he1 : e ≤ 1 / 100 := le_rfl
  obtain ⟨T, hT, α, hα, hN⟩ := noise_upper_rate a univ domain f f' hf e he0
  refine ⟨α,hα,?_⟩
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  filter_upwards [hN, line_pos D, (tendsto_bestCount hA).eventually_ge_atTop (exp 1),
    (tendsto_bestCount_rpow hA (by norm_num : (0:ℝ) < 1 / 5)).eventually_ge_atTop (T:ℝ)]
    with n h1 h3 h4 h5 S hwin h2
  rw [← scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv.symm] at h3
  have eM : lineCount f' n = bestCount (LineSpline.pr v) n := by rw [pr_count, LineSpline.count_congr hv.symm]
  rw [eM] at h1
  set M := bestCount (LineSpline.pr v) n
  have hM : 0 < M := (exp_pos 1).trans_le h4
  have hl : 1 ≤ log M := by rwa [le_log_iff_exp_le hM]
  have hsub (m : ℕ) (hm : m ∈ S) : T * |(m:ℝ) - M| ≤ M := by
    have := mem_window.mp (hwin hm)
    calc (T:ℝ) * |(m:ℝ) - M| ≤ M ^ (1 / 5 : ℝ) * M ^ (3 / 4 + 1 / 20 : ℝ) := by gcongr
      _ = M := by rw [← rpow_add hM]; norm_num
  have hlev : lev M S.card ≤ 95 / 100 := by
    refine lev_le (by linarith) (by norm_num) ?_
    have : log (S.card : ℝ) ≤ 13 / 20 * log M := by
      rcases Nat.eq_zero_or_pos S.card with h0 | h0
      · rw [h0, Nat.cast_zero, log_zero]; positivity
      · rw [← log_rpow hM]; exact log_le_log (by exact_mod_cast h0) h2
    linarith
  refine (measure_mono fun X hX => ?_).trans (h1 _ hsub)
  simp only [mem_ofPred_eq, not_forall, not_le] at hX ⊢
  obtain ⟨m, hm, hlt⟩ := hX
  have h6 := mul_le_mul_of_nonneg_right (show lev M S.card + e ≤ 96 / 100 by linarith) h3.le
  exact ⟨m, hm, by linarith⟩

/-- The phase detecting an exceptional count and the phase tested for low loss
may be different. -/
theorem bad_rate (a b : ℕ → ℝ) (hf : LineH1 univ f f') (hc : 0 < c)
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') :
    ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ ∀ m ∈ bad b v C c n,
      risk f n (1/m) (a m) - 96 / 100 * lineScale f f' n ≤ loss f (1/m) (a m) X} ≤
      ENNReal.ofReal ((n:ℝ)^(-α)) := by
  obtain ⟨α,hα,h⟩ := list_rate a hf D hv
  refine ⟨α,hα,?_⟩
  filter_upwards [h, bad_card b D hc] with n hn hcard
  exact hn _ (fun _ hm => ((mem_bad b).mp hm).1) hcard

/-- **The exceptional grids.** -/
theorem bad_likely (b : ℕ → ℝ) (hf : LineH1 univ f f') (hc : 0 < c)
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') :
    Likely f fun n X => ∀ m ∈ bad b v C c n,
      risk f n (1/m) (b m) - 96 / 100 * lineScale f f' n ≤ loss f (1/m) (b m) X := by
  obtain ⟨α,hα,h⟩ := bad_rate b b hf hc D hv
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have ht := ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop hα).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))))
  rw [ENNReal.ofReal_zero] at ht
  filter_upwards [h, ht.eventually_le_const hε] with n hn he
  exact hn.trans he

end OracleCount.RegularSecond.Aggregate.Phases.Moving
