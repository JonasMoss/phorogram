module

public import GridH1.CountOrder
public import Tolerance.CalmMean
public import Tolerance.Small
import Mathlib.Tactic

/-! # The order of the number of bins within a small tolerance

For a density f > 0 in H¹[0,1] and a tolerance 0 < τ ≤ n^{-2/3}, a histogram with at most
K min((n/τ)^{1/5}, n^{2/3}) bins has loss at most the least loss plus τ, with probability at least
1 - δ. Here K depends on δ and f only (`needed_upper_at`, `needed_upper`). Together with
`needed_small` this gives the order of `leastBins` (`needed_small_order`). These are statements (U)
and (L) of `oracle/notes/tolerance-general.md`. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk AlmostSure SharpCount GridH1

variable {f : ℝ → ℝ} {δ : ℝ}

/-- The length h with h^{5/2} √T a = τ. -/
theorem calm_length {T a τ : ℝ} (hT : 1 ≤ T) (ha : 1 ≤ a) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ h^3*(a*(√T*(1/√h))) = τ ∧
      √T*(1/√h) = a^(1/5:ℝ)*(T^3/τ)^(1/5:ℝ) := by
  have hT0 : 0 < T := by linarith
  have ha0 : 0 < a := by linarith
  have hR : 1 ≤ √T := one_le_sqrt.mpr hT
  obtain ⟨u, hu⟩ : ∃ u, u = τ/(a*√T) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]
    exact hτ1.trans (one_le_mul_of_one_le_of_one_le ha hR)
  have h1 : √(u^(2/5:ℝ)) = u^(1/5:ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul hu0.le]; norm_num
  refine ⟨u^(2/5:ℝ), by positivity, rpow_le_one hu0.le hu1 (by norm_num), ?_, ?_⟩
  · have h2 : (u^(2/5:ℝ))^3 = u*u^(1/5:ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hu0.le]
      nth_rw 2 [← rpow_one u]
      rw [← rpow_add hu0]; norm_num
    rw [h1, h2, hu]
    field_simp
  · have h2 : √T = (√T*√T^5)^(1/5:ℝ)*(1/√T)^(1/5:ℝ) := by
      rw [← mul_rpow (by positivity) (by positivity)]
      rw [show √T*√T^5*(1/√T) = √T^5 by field_simp, ← rpow_natCast, ← rpow_mul (by positivity)]
      norm_num
    have h3 : √T*√T^5 = T^3 := by
      calc √T*√T^5 = (√T*√T)^3 := by ring
        _ = T^3 := by rw [mul_self_sqrt hT0.le]
    rw [h3] at h2
    rw [h1, ← mul_rpow ha0.le (by positivity), one_div, ← inv_rpow hu0.le]
    nth_rw 1 [h2]
    rw [← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) (by positivity), hu]
    congr 1
    field_simp

/-- **The upper bound at one sample size**, for all tolerances up to n^{-2/3}. -/
theorem needed_upper_at (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, 0 < τ → (n:ℝ)^(2/3:ℝ)*τ ≤ 1 →
      ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (sampleLaw f n).real Eᶜ ≤ δ ∧ ∀ X ∈ E,
        (leastBins f X τ:ℝ) ≤ K*min ((n/τ)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) := by
  obtain ⟨lam, hf⟩ := h.posDens hpos
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = ∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2 := ⟨_, rfl⟩
  have hΓ0 : 0 ≤ Γ := by
    rw [hΓ]; exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨A, n₀, hA, hmain⟩ := few_mean hf (A₀ := 4*Γ+5) (by positivity)
  obtain ⟨s, hs⟩ : ∃ s, s = max 1 (A/δ) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact le_max_left _ _
  have hs0 : 0 < s := by linarith
  have hsA : A ≤ δ*s := by
    have : A/δ ≤ s := by rw [hs]; exact le_max_right _ _
    rwa [div_le_iff₀' hδ] at this
  have hroot : 1 ≤ (2*s)^(1/5:ℝ) := one_le_rpow (by linarith) (by norm_num)
  refine ⟨s*(2*s)^(1/5:ℝ), by positivity, ?_⟩
  filter_upwards [cube_atTop.eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop n₀] with n hT hn0 τ hτ hτn
  have := sampleLaw_prob h n
  obtain ⟨T, hTe⟩ : ∃ T, T = cube n := ⟨_, rfl⟩
  have hn : (n:ℝ) = T^3 := by rw [hTe]; exact (cube_pow n).symm
  have hT2 : (n:ℝ)^(2/3:ℝ) = T^2 := by rw [hTe]; exact cube_sq n
  rw [← hTe] at hT
  rw [hT2] at hτn ⊢
  have hT0 : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  have hτ1 : τ ≤ 1 := (le_mul_of_one_le_left hτ.le (one_le_pow₀ (by linarith))).trans hτn
  obtain ⟨D, hD, hD0, hDi, hDm, hDa⟩ := grid_cheap (G := ⌈2*T⌉₊) hf.toDens (by linarith) hn
    (Nat.le_ceil _)
  rw [← hΓ] at hDm
  have hprob := hf.prob
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ := calm_length (T := T) (a := 2*s) (by linarith) (by linarith)
    hτ hτ1
  obtain ⟨V, hV, hV0, hVm, hVa⟩ := hmain n T hT hn hn0 (fun X => D X + T) (hD.add_const _)
    (fun X => add_nonneg (hD0 X) hT0.le) (hDi.add (integrable_const _))
    (by rw [integral_add hDi (integrable_const _), integral_const, probReal_univ, one_smul]
        linarith) l hl0 hl1
  have hR : 0 < √T*min (1/√l) (√(n:ℝ)) := by positivity
  have hVm' : ∫ X, V X ∂iidLaw (densLaw (ext f)) n ≤ δ*(s*(√T*min (1/√l) (√(n:ℝ)))) := by
    rw [← mul_assoc δ s]
    exact hVm.trans (mul_le_mul_of_nonneg_right hsA hR.le)
  rw [h.law_ext] at hV hVm' hVa
  obtain ⟨E, hE, hEp, hEX⟩ := good_set hV0 hV hVm' (by positivity) hVa
  refine ⟨E, hE, hEp, fun X hX => ?_⟩
  obtain ⟨hB, hVX⟩ := hEX X hX
  have hloss {C : Bins} (hC : FreePartition C) : histLoss f X C = lossOf (ext f) X C := by
    rw [← histLoss_ext]; exact hC.histLoss_cont X h.dens.cont
  obtain ⟨C, hC, hCD⟩ := hDa X
  have hor : (n:ℝ)*oracleLoss f X ≤ D X :=
    (mul_le_mul_of_nonneg_left ((oracleLoss_le f X hC.free).trans_eq (hloss hC.free))
      hn'.le).trans hCD
  obtain ⟨B, hB1, -, hB2⟩ := leastBins_spec f X (half_pos hτ)
  have hnτ : (n:ℝ)*τ ≤ T := by
    calc (n:ℝ)*τ = T*(T^2*τ) := by rw [hn]; ring
      _ ≤ T*1 := by gcongr
      _ = T := mul_one T
  obtain ⟨Q, hQ, hQL, hQV⟩ := hB B hB1 (by
    rw [← hloss hB1]
    have := mul_le_mul_of_nonneg_left hB2 hn'.le
    linarith)
  have hQs : (Q.card:ℝ) ≤ s*(√T*min (1/√l) (√(n:ℝ))) := hQV.trans hVX
  have hcost : l^3*(Q.card:ℝ) ≤ τ/2 := by
    calc l^3*(Q.card:ℝ) ≤ l^3*(s*(√T*(1/√l))) := by
          gcongr
          exact hQs.trans (by gcongr; exact min_le_left _ _)
      _ = l^3*(2*s*(√T*(1/√l)))/2 := by ring
      _ = τ/2 := by rw [hl2]
  have hle : leastBins f X τ ≤ Q.card := leastBins_le f X hQ (by
    rw [hloss hQ]; rw [hloss hB1] at hB2; linarith)
  refine (Nat.cast_le.mpr hle).trans (hQs.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs0.le
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (2*s)^(1/5:ℝ)), mul_min_of_nonneg _ _
    (sqrt_nonneg T), hl3, ← hn]
  refine min_le_min le_rfl ?_
  have h1 : √T*√(n:ℝ) = T^2 := by
    rw [← sqrt_mul hT0.le, hn, show T*T^3 = (T^2)^2 by ring, sqrt_sq (by positivity)]
  rw [h1]
  exact le_mul_of_one_le_left (by positivity) hroot

/-- **The upper bound (U)** along a sequence of tolerances. -/
theorem needed_upper (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ τ : ℕ → ℝ, (∀ n, 0 < τ n) → (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ)*τ n ≤ 1) →
      Mostly f δ fun n X =>
        (leastBins f X (τ n):ℝ) ≤ K*min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) := by
  obtain ⟨K, hK, h1⟩ := needed_upper_at h hpos hδ
  refine ⟨K, hK, fun τ hτ hτ1 => ?_⟩
  filter_upwards [h1, hτ1] with n h2 h3
  exact h2 (τ n) (hτ n) h3

/-- **The number of bins within a small tolerance has the order min((n/τ)^{1/5}, n^{2/3})**, for
every density f > 0 in H¹[0,1] that is not uniform and every τ with n^{2/3} τ → 0. The constant c
depends on f only, and K depends on f and on the probability δ of failure. -/
theorem needed_small_order (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ τ : ℕ → ℝ, (∀ n, 0 < τ n) →
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0) → Mostly f δ fun n X =>
          c*min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) ≤ leastBins f X (τ n) ∧
          (leastBins f X (τ n):ℝ) ≤ K*min ((n/τ n)^(1/5:ℝ)) ((n:ℝ)^(2/3:ℝ)) := by
  obtain ⟨c, hc, hlow⟩ := needed_small h hne 1
  refine ⟨c, hc, fun δ hδ => ?_⟩
  obtain ⟨K, hK, hup⟩ := needed_upper h hpos (half_pos hδ)
  refine ⟨K, hK, fun τ hτ hlim => ?_⟩
  have h1 := (hlow τ hτ hlim).mostly (half_pos hδ)
  have h2 := hup τ hτ (hlim.eventually_le_const one_pos)
  have := h.prob
  filter_upwards [h1, h2] with n ⟨E, hE, pE, hEX⟩ ⟨F, hF, pF, hFX⟩
  refine ⟨E ∩ F, hE.inter hF, ?_, fun X hX => ⟨(hEX X hX.1).1, hFX X hX.2⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

end OracleCount.Tolerance
