module

public import RegularSecond.LineValues.Sums
public import RegularSecond.LineValues.HighParts

/-! # The increment made of one wave

$φ=βψ\cos(πNx)$ with a fixed bump ψ, and r = φ'. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues

variable {ψ : ℝ → ℝ} {β ρ p q : ℝ} {N : ℕ}

theorem exists_bump (hρ : 0 < ρ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ x ∉ Icc (ρ / 4) (ρ / 2), ψ x = 0) ∧ 0 < ∫ x, ψ x ^ 2 := by
  let b : ContDiffBump (3 * ρ / 8) := ⟨ρ / 16, ρ / 8, by positivity, by linarith⟩
  have z (x : ℝ) (hx : x ∉ Icc (ρ / 4) (ρ / 2)) : b x = 0 := by
    refine b.zero_of_le_dist ?_
    change ρ / 8 ≤ _
    rw [Real.dist_eq]
    by_contra hc
    have := abs_lt.mp (not_le.mp hc)
    exact hx ⟨by linarith [this.1], by linarith [this.2]⟩
  refine ⟨b, b.contDiff, z, ?_⟩
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 3 * ρ / 8)
    (b.continuous.pow 2) ?_ (fun x => sq_nonneg _) ?_
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := ρ / 4) (b := ρ / 2)) fun x hx => ?_
    by_contra hc
    exact hx (by simp only [z x hc]; norm_num)
  · have : b (3 * ρ / 8) = 1 := b.one_of_mem_closedBall (by simp [b.rIn_pos.le])
    simp only [this]; norm_num

/-- The derivative vanishes where the function does. -/
theorem deriv_zero {u u' : ℝ → ℝ} (hd : ∀ x, HasDerivAt u (u' x) x) (h0 : ∀ x ∉ Icc p q, u x = 0) :
    ∀ x ∉ Icc p q, u' x = 0 := by
  intro x hx
  refine (hd x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy using h0 y hy

/-- The slope of the wave, and its derivative. -/
def waveR (β : ℝ) (ψ ψ₁ : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  β * (ψ₁ x * cos (π * N * x) - π * N * (ψ x * sin (π * N * x)))
def waveR' (β : ℝ) (ψ ψ₁ ψ₂ : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  β * (ψ₂ x * cos (π * N * x) - 2 * (π * N) * (ψ₁ x * sin (π * N * x)) -
    (π * N) ^ 2 * (ψ x * cos (π * N * x)))

/-- **The wave.** -/
theorem wave_facts (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ∉ Icc p q, ψ x = 0) (hp : 0 < p) (hpq : p ≤ q)
    (hq : q ≤ 1) : ∃ (ψ₁ ψ₂ : ℝ → ℝ) (D : ℝ), Bdd ψ ψ₁ q ∧ 0 < D ∧ ∀ (β : ℝ) (N : ℕ), 0 < β → 0 < N →
      (∀ x, HasDerivAt (wave β ψ N) (waveR β ψ ψ₁ N x) x) ∧
      Smooth (waveR β ψ ψ₁ N) (waveR' β ψ ψ₁ ψ₂ N) ∧
      (∀ x ∉ Icc p q, waveR β ψ ψ₁ N x = 0) ∧ (∀ x, |waveR β ψ ψ₁ N x| ≤ β * N ^ 2 * D) ∧
      ∫ x, waveR' β ψ ψ₁ ψ₂ N x ^ 2 ≤ (β * N ^ 2 * D) ^ 2 := by
  have c1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  have c2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp c1).2
  have d0 (x : ℝ) : HasDerivAt ψ (deriv ψ x) x := (hψ.differentiable (by simp) x).hasDerivAt
  have d1 (x : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x :=
    (c1.differentiable (by simp) x).hasDerivAt
  have z1 := deriv_zero d0 h0
  have z2 := deriv_zero d1 z1
  have far (x : ℝ) (hx : q < |x|) : x ∉ Icc p q := fun hc => by
    rw [abs_of_nonneg (hp.le.trans hc.1)] at hx; linarith [hc.2]
  have bd {u : ℝ → ℝ} (hu : Continuous u) (h : ∀ x ∉ Icc p q, u x = 0) :
      ∃ M, 0 ≤ M ∧ ∀ x, |u x| ≤ M := (Ev.of_supp hu fun x hx => h x (far x hx)).bound
  obtain ⟨M0, m0, b0⟩ := bd hψ.continuous h0
  obtain ⟨M1, m1, b1⟩ := bd c1.continuous z1
  obtain ⟨M2, m2, b2⟩ := bd c2.continuous z2
  set M := M0 + M1 + M2
  refine ⟨deriv ψ, deriv (deriv ψ), 25 * M + 1, ⟨d0, c1.continuous, fun x hx => h0 x (far x hx),
    fun x hx => z1 x (far x hx)⟩, by positivity, fun β N hβ hN => ?_⟩
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have e1 (x : ℝ) : HasDerivAt (fun x : ℝ => π * N * x) (π * N) x := by
    simpa using (hasDerivAt_id x).const_mul (π * N)
  have dc (x : ℝ) := (e1 x).cos
  have ds (x : ℝ) := (e1 x).sin
  have hr0 : ∀ x ∉ Icc p q, waveR β ψ (deriv ψ) N x = 0 := fun x hx => by
    rw [waveR, h0 x hx, z1 x hx]; ring
  have hr1 : ∀ x ∉ Icc p q, waveR' β ψ (deriv ψ) (deriv (deriv ψ)) N x = 0 := fun x hx => by
    rw [waveR', h0 x hx, z1 x hx, z2 x hx]; ring
  have small {u v : ℝ} {K : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ 1) : |u * v| ≤ K := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  have hπ : π * N ≤ 4 * N := by gcongr; exact pi_lt_four.le
  have hπ0 : 0 < π * N := by positivity
  have t0 (x : ℝ) : |ψ x| ≤ M := (b0 x).trans (by linarith)
  have t1 (x : ℝ) : |deriv ψ x| ≤ M := (b1 x).trans (by linarith)
  have t2 (x : ℝ) : |deriv (deriv ψ) x| ≤ M := (b2 x).trans (by linarith)
  have hM : 0 ≤ M := by positivity
  have hNN : (N:ℝ) ≤ N ^ 2 := by nlinarith
  have hb1 (x : ℝ) : |waveR β ψ (deriv ψ) N x| ≤ β * N ^ 2 * (25 * M + 1) := by
    have a1 := small (t1 x) (abs_cos_le_one (π * N * x))
    have a2 := small (t0 x) (abs_sin_le_one (π * N * x))
    rw [waveR, abs_mul, abs_of_pos hβ, mul_assoc β]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (π * N), abs_of_pos hπ0]
    calc _ ≤ M + 4 * N * M := by gcongr
      _ ≤ N ^ 2 * (25 * M + 1) := by nlinarith
  have hb2 (x : ℝ) : |waveR' β ψ (deriv ψ) (deriv (deriv ψ)) N x| ≤ β * N ^ 2 * (25 * M + 1) := by
    have a0 := small (t2 x) (abs_cos_le_one (π * N * x))
    have a1 := small (t1 x) (abs_sin_le_one (π * N * x))
    have a2 := small (t0 x) (abs_cos_le_one (π * N * x))
    rw [waveR', abs_mul, abs_of_pos hβ, mul_assoc β]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul (2 * (π * N)), abs_of_pos (by positivity : 0 < 2 * (π * N)),
      abs_mul ((π * N) ^ 2), abs_of_pos (by positivity : 0 < (π * N) ^ 2)]
    calc _ ≤ M + 2 * (4 * N) * M + (4 * N) ^ 2 * M := by gcongr
      _ ≤ N ^ 2 * (25 * M + 1) := by nlinarith [mul_nonneg hM (by linarith : (0:ℝ) ≤ N ^ 2 - N)]
  have hc' : ContDiff ℝ ∞ (waveR' β ψ (deriv ψ) (deriv (deriv ψ)) N) := by
    unfold waveR'; fun_prop
  refine ⟨fun x => ?_, ⟨fun x => ?_, ?_, q, by linarith, fun x hx => hr1 x (far x hx)⟩, hr0, hb1, ?_⟩
  · exact (((d0 x).const_mul β).mul (dc x)).congr_deriv (by rw [waveR]; ring)
  · exact ((((d1 x).mul (dc x)).sub (((d0 x).mul (ds x)).const_mul (π * N))).const_mul β).congr_deriv
      (by rw [waveR']; ring)
  · have hs : HasCompactSupport (waveR' β ψ (deriv ψ) (deriv (deriv ψ)) N) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := p) (b := q)) fun x hx => by
        by_contra hc; exact hx (hr1 x hc)
    obtain ⟨K, hK⟩ := hc'.lipschitzWith_of_hasCompactSupport hs (by simp)
    refine ⟨K, K.2, fun x y => ?_⟩
    have := hK.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq] at this
  · set c := β * N ^ 2 * (25 * M + 1)
    have i2 : Integrable ((Icc p q).indicator fun _ => c ^ 2) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) i2 (.of_forall fun x => ?_)).trans ?_
    · by_cases hx : x ∈ Icc p q
      · rw [indicator_of_mem hx]
        exact sq_le_sq' (abs_le.mp (hb2 x)).1 (abs_le.mp (hb2 x)).2
      · rw [indicator_of_notMem hx]; simp only [hr1 x hx]; norm_num
    · rw [integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le hpq, smul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)

end OracleCount.RegularSecond.LineValues
