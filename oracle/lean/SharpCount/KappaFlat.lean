module

public import SharpCount.WindowFlat
public import SharpCount.WindowLoss
public import SharpCount.SampleTube
public import SharpCount.RegionFamily
public import SharpRisk.Squares

/-! # Tube mass on flat pieces

On finitely many intervals where f is at least lo, the tube mass is at most a variable with a small
mean plus a multiple of the loss on these intervals. The windows have length b in time TF, and the
mean is of order b^{-1/2} T. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {a b lo : ℝ}

/-- One interval. -/
theorem flat_piece : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ p q lo a b : ℝ, 0 ≤ p →
    p < q → q ≤ 1 → 0 < lo → (∀ x ∈ Icc p q, lo ≤ f x) → 0 < a → 1 ≤ b → ∀ᶠ n : ℕ in atTop,
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C/√b*(∫ x in p..q, f x)*(n:ℝ)^(1/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        histTube a f X B p q ≤
          V X + C*√b/lo*(n*∫ x in p..q, (histogram X B x - f x)^2) := by
  obtain ⟨C, hC, h⟩ := flat_window
  refine ⟨C, hC, fun f g hD p q lo a b hp hpq hq hlo hf ha hb => ?_⟩
  have hfp := hlo.trans_le (hf p (left_mem_Icc.mpr hpq.le))
  have hfq := hlo.trans_le (hf q (right_mem_Icc.mpr hpq.le))
  have hd : prim f q - prim f p = ∫ x in p..q, f x := prim_sub hD.cont _ _
  have hlt : 0 < prim f q - prim f p := sub_pos.mpr (hD.prim_lt hpq (.inl hfp))
  have h0 : 0 ≤ prim f p := prim_zero.symm.trans_le (hD.mono hp)
  have h1 : prim f q ≤ 1 := (hD.mono hq).trans_eq hD.prim_one
  filter_upwards [cbrt_tendsto.eventually_ge_atTop 2, cbrt_tendsto.eventually_ge_atTop (2*b),
    cbrt_tendsto.eventually_ge_atTop (b/(prim f q - prim f p)),
    cbrt_tendsto.eventually_ge_atTop (1/a)] with n hT h2 h3 h4
  have hn : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := by linarith
  rw [div_le_iff₀ hlt] at h3
  obtain ⟨V, hV, hVi, hVm, hall⟩ := h f g hD n T hT hn _ _ b h0 h1 hb (by linarith) (by linarith)
  refine ⟨fun X => V X/T, fun X => div_nonneg (hV X) hT0.le, hVi.div_const T, ?_, ?_⟩
  · rw [integral_div, div_le_iff₀ hT0, ← hd]
    refine hVm.trans_eq ?_
    ring
  · filter_upwards [hall] with X hX B hB
    have h5 := (hX B hB _ (loss_energy hD hB hT0 hn hp hpq hq hlo hf)).2 a
      ((one_div_le ha hT0).mp h4)
    rw [← tube_interval hD ha hT0 hn hp hpq.le hq hfp hfq X B] at h5
    refine le_of_mul_le_mul_left (h5.trans_eq ?_) hT0
    field_simp

/-- **Tube mass on a family of intervals.** -/
theorem flat_tube : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (F : Finset (ℝ × ℝ))
    (lo a b : ℝ), Family F → 0 < lo → (∀ x ∈ cover F, lo ≤ f x) → 0 < a → 1 ≤ b →
    ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧
      Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C/√b*(n:ℝ)^(1/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        ∑ p ∈ F, histTube a f X B p.1 p.2 ≤
          V X + C*√b/lo*(n*∫ x in cover F, (histogram X B x - f x)^2) := by
  obtain ⟨C, hC, h⟩ := flat_piece
  refine ⟨C, hC, fun f g hD F lo a b hF hlo hf ha hb => ?_⟩
  have key := (Finset.eventually_all F).mpr fun p hp =>
    h f g hD p.1 p.2 lo a b (hF.mem p hp).1 (hF.mem p hp).2.1 (hF.mem p hp).2.2 hlo
      (fun x hx => hf x (mem_cover.mpr ⟨p, hp, hx⟩)) ha hb
  filter_upwards [key] with n hn
  choose! V hV hVi hVm hall using hn
  have hfi : IntegrableOn f (Icc 0 1) := hD.cont.continuousOn.integrableOn_compact isCompact_Icc
  have hmass : ∑ p ∈ F, ∫ x in p.1..p.2, f x ≤ 1 := by
    rw [hF.sum_integral_eq hfi, ← hD.mass, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hfi (ae_of_all _ hD.nonneg) (ae_of_all _ hF.sub)
  refine ⟨fun X => ∑ p ∈ F, V p X, fun X => Finset.sum_nonneg fun p hp => hV p hp X,
    integrable_finsetSum _ hVi, ?_, ?_⟩
  · rw [integral_finsetSum _ hVi]
    refine (Finset.sum_le_sum hVm).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have : 0 ≤ C/√b := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmass this
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · filter_upwards [(Finset.eventually_all F).mpr hall] with X hX B hB
    refine (Finset.sum_le_sum fun p hp => hX p hp B hB).trans_eq ?_
    have hi : IntegrableOn (fun x => (histogram X B x - f x)^2) (Icc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
        (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hF.sum_integral_eq hi]

end OracleCount.SharpCount
