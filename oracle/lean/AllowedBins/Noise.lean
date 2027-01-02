module
public import AllowedBins.Path
public import Count.Condition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The uniform noise bound for an iid sample. Outside an event of probability 1/n^2 it holds for
all partitions with bins of width at least a log n / n at once. -/
open Set MeasureTheory Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins

/-- A bound for the error of a height. It is small when the least width a log n / n has large a. -/
def heightError (a M : ℝ) : ℝ := 6*√(288*max M (18/a)/a)

/-- Two partitions B and C with C cut from B at scale τ. -/
structure Pair (s τ : ℝ) (B C : Bins) : Prop where
  left : FreePartition B
  wide : ∀ e ∈ B, s ≤ e.2-e.1
  scale : s ≤ τ
  right : FreePartition C
  cut : Cut τ B C

/-- The noise bound for one sample X, with the constant K. -/
def Calm (f : ℝ → ℝ) (a M K : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∀ (τ : ℝ) (B C : Bins), 0 < τ → Pair (a*log n/n) τ B C →
    ∃ R : ℝ × ℝ → ℝ, Controls f X C R ∧ (∀ c ∈ C, 0 ≤ R c ∧ R c ≤ heightError a M*(c.2-c.1)) ∧
      n*∑ c ∈ C, R c^2/(c.2-c.1) ≤ K*(B.card + variation B + 1/τ + log n)

theorem massBound {f g : ℝ → ℝ} (hf : Dens f g) {M : ℝ} (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) :
    MassBound (densLaw f) M := by
  intro l r hl hlr hr
  have h1 := Penalised.Extreme.centered_eq hf one_pos (fun _ : Fin 1 => (0:ℝ)) hl hlr hr
  have h2 : (densLaw f).real (Ico l r) = prim f r - prim f l := by
    have hc : Penalised.Extreme.count (Ico l r) (fun _ : Fin 1 => (0:ℝ)) =
        sampleMass (fun _ : Fin 1 => (0:ℝ)) l r := by
      simp [Penalised.Extreme.count, sampleMass, indicator_apply]
    rw [Penalised.Extreme.centered, Penalised.Extreme.mean, hc, massErr] at h1
    push_cast at h1
    linarith
  rw [h2, prim_sub hf.cont]
  refine (intervalIntegral.integral_mono_on hlr (hf.cont.intervalIntegrable _ _)
    intervalIntegrable_const fun x hx => hM x ⟨hl.trans hx.1, hx.2.trans hr⟩).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem sample_noise {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : ℝ → ℝ, Dens f g → (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) →
      ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
        (iidLaw (densLaw f) n).real E ≤ 1/(n:ℝ)^2 ∧ ∀ X, X ∉ E → Calm f a M K X := by
  obtain ⟨K₀, hK₀, hE⟩ := enough_exists
  set M' := max M (18/a) with hM'
  have hMp : 0 < M' := hM.trans_le (le_max_left _ _)
  refine ⟨384*M'*(26*K₀+8), by positivity, fun f g hf hfM => ?_⟩
  have := hf.prob
  have hμ : MassBound (densLaw f) M' := massBound hf fun x hx => (hfM x hx).trans (le_max_left _ _)
  obtain ⟨C, hC, htr⟩ := iid_transfer (densLaw f)
  have hlim : Tendsto (fun n : ℕ => a*(log n/n)) atTop (nhds 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul a
    simpa using this
  filter_upwards [eventually_ge_atTop 3, hlim.eventually_lt_const zero_lt_one,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C*(8/a+1))] with n hn hs1 hnC
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hL : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn']
    exact exp_one_lt_three.le.trans (by exact_mod_cast hn)
  set L := log n with hLdef
  set s := a*L/n with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (y := (1/2:ℝ)) hs0
    (by rw [hs, mul_div_assoc]; exact hs1.le) (by norm_num) (by norm_num)
  set d := k+1 with hd
  have hd1 : 1/2^d ≤ s := by rw [← one_div_pow]; exact hk1.le
  have hd2 : s*2^d ≤ 2 := by
    rw [one_div_pow, le_div_iff₀ (by positivity)] at hk2
    rw [hd, pow_succ]; linarith
  have hd3 : (2:ℝ)^d ≤ 2*n/(a*L) := by
    rw [le_div_iff₀ (by positivity)]
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ hn'] at hd2
    linarith
  set N := ⌈8*L⌉₊ with hN
  have hN1 : 8*L ≤ N := Nat.le_ceil _
  have hN2 : (N:ℝ) ≤ 9*L := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 8*L by positivity)]
  have hN0 : 0 < N := Nat.ceil_pos.2 (by positivity)
  have hNM : (N:ℝ) ≤ M'*n*(1/2^d) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    calc (N:ℝ)*2^d ≤ (9*L)*(2*n/(a*L)) := mul_le_mul hN2 hd3 (by positivity) (by positivity)
      _ = 18/a*n := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le
  let P := poissonSample (densLaw f) n
  let F : Set Batch := Rough (densLaw f) M' n N d 0 1 ∪ {w | exp (4*L) ≤ Z (densLaw f) M' n N K₀ d 0 1 w}
  have hZm : Measurable (Z (densLaw f) M' n N K₀ d 0 1) :=
    (Z_zone (a := 0) (b := 1) zero_lt_one le_rfl (by norm_num)).mono (zone_le 0 1) le_rfl
  have hF : MeasurableSet F := rough_meas.union (measurableSet_le measurable_const hZm)
  have hexp (j : ℕ) : exp (-(j*L)) = 1/(n:ℝ)^j := by
    rw [exp_neg, ← log_pow, exp_log (by positivity), one_div]
  have hPF : P.real F ≤ (8/a+1)/(n:ℝ)^4 := by
    have h1 := rough_prob (d := d) hμ hMp.le le_rfl zero_lt_one (by norm_num) hN0 hNM
    obtain ⟨h2, h3⟩ := Z_mean (d := d) hμ hMp.le hE le_rfl zero_lt_one (by norm_num) hNM
    have h4 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => (Z_pos w).le) h2 (exp (4*L))
    have h5 : P.real {w | exp (4*L) ≤ Z (densLaw f) M' n N K₀ d 0 1 w} ≤ 1/(n:ℝ)^4 := by
      have h6 := hexp 4
      rw [exp_neg, inv_eq_one_div] at h6
      push_cast at h6
      rw [← h6, le_div_iff₀' (exp_pos _)]
      linarith
    have h6 : exp (-(N:ℝ)) ≤ 1/(n:ℝ)^8 := by
      rw [← hexp 8]; exact exp_le_exp.2 (by push_cast; linarith)
    have h7 : (2:ℝ)^(d+1)-1 ≤ 4*n/a := by
      have : 2*n/(a*L) ≤ 2*n/a := div_le_div_of_nonneg_left (by positivity) ha
        (le_mul_of_one_le_right ha.le hL)
      rw [pow_succ, show 4*(n:ℝ)/a = 2*n/a*2 by ring]
      linarith
    have h8 : (2^(d+1)-1)*(2*exp (-(N:ℝ))) ≤ 8/a/(n:ℝ)^4 := by
      refine (mul_le_mul h7 (mul_le_mul_of_nonneg_left h6 zero_le_two) (by positivity)
        (by positivity)).trans ?_
      have h9 : (1:ℝ)/n^7 ≤ 1/n^4 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hn1 (by norm_num))
      calc _ = 8/a*(1/(n:ℝ)^7) := by field_simp; ring
        _ ≤ 8/a*(1/n^4) := mul_le_mul_of_nonneg_left h9 (by positivity)
        _ = _ := by ring
    refine (measureReal_union_le _ _).trans ((add_le_add (h1.trans h8) h5).trans_eq ?_)
    ring
  refine ⟨draw n ⁻¹' F, measurable_draw n hF, ?_, ?_⟩
  · refine ((htr n hn0).1 F hF).trans ?_
    have h1 : √(n:ℝ) ≤ n := by
      rw [sqrt_le_left hn'.le]; nlinarith
    calc _ ≤ C*n*((8/a+1)/(n:ℝ)^4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) hPF measureReal_nonneg (by positivity)
      _ = C*(8/a+1)/n^3 := by field_simp
      _ ≤ n/n^3 := div_le_div_of_nonneg_right hnC (by positivity)
      _ = _ := by field_simp
  · intro X hX τ B D hτ hp
    simp only [F, mem_preimage, mem_union, not_or, mem_ofPred_eq, not_le] at hX
    obtain ⟨R, h1, h2, h3⟩ := path_noise (q := √(288*M'/a)) hf hμ hMp hn0 hK₀ hX.1 hX.2 hp.left
      hp.wide hp.scale hτ hd1 hp.right hp.cut (sqrt_nonneg _) (by
        rw [sq_sqrt (by positivity)]
        calc _ ≤ 16*M'*(9*L)*(2*n/(a*L)) := by gcongr
          _ = _ := by field_simp; ring)
    refine ⟨R, h1, h2, h3.trans ?_⟩
    have h4 := variation_nonneg B
    have h5 : 0 ≤ 1/τ := by positivity
    have h6 : 0 ≤ (B.card:ℝ) := by positivity
    rw [mul_assoc (384*M')]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_nonneg hK₀ h4, mul_nonneg hK₀ h5, mul_nonneg hK₀ h6,
      mul_nonneg hK₀ (sub_nonneg.2 hL)]

end OracleCount.AllowedBins
