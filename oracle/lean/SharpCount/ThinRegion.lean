module

public import SharpCount.ThinNear
public import GeneralPilot.Loss

/-! # Few up-crossings on a thin region

First half of Lemma 4. The factor at the excess is as small as the bound itself, so near fits of
excess one are allowed. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {K W : Set ℝ}

theorem posSet_ext (f : ℝ → ℝ) : posSet (ext f) = posSet f := by
  ext x
  exact and_congr_right fun hx => by rw [ext_eq hx]

/-- The excess is never negative. -/
theorem excess_nonneg {e : ℝ} (hn : 0 < n) (h : Excess f X B e) : 0 ≤ e := by
  have h1 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h2 : oracleLoss f X ≤ histLoss f X B :=
    ciInf_le (oracleLoss_bdd f X) (⟨B, h.1⟩ : {C : Bins // FreePartition C})
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
  exact nonneg_of_mul_nonneg_left (by linarith [h.2]) h1

/-- n^{1/3} as a number T with n = T³ and n^{2/3} = T². -/
theorem cbrt_facts (n : ℕ) : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 ∧ (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
  constructor <;> rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg] <;> norm_num

/-- **Thin region.** Let K be closed with a null boundary. If K misses little of {f > 0}, then there
are few up-crossings outside K, for all partitions at once. -/
theorem thin_region (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ θ : ℝ, 0 < θ ∧ ∀ K : Set ℝ,
    IsClosed K → volume (frontier K) = 0 → volume.real (posSet f \ K) ≤ θ →
    ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (sampleLaw f n) ∧
      (∫ X, V X ∂sampleLaw f n) ≤ ε*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
        (ups X B Kᶜ:ℝ) ≤ V X + ε*e*(n:ℝ)^(2/3:ℝ) := by
  have hD := h.dens
  obtain ⟨C, hC, hmaj⟩ := thin_majorant
  obtain ⟨F, hF⟩ := density_bound h
  let A := min 1 (ε/24)
  have hA : 0 < A := lt_min one_pos (by positivity)
  have hA1 : A ≤ 1 := min_le_left _ _
  have hAε : 24*A ≤ ε := by have : A ≤ ε/24 := min_le_right _ _; linarith
  have hF0 : 0 ≤ F := (hD.nonneg 0).trans (hF 0)
  let TV := ∫ x in (0:ℝ)..1, |(Ioc (0:ℝ) 1).indicator (deriv f) x|
  have hTV : 0 ≤ TV := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  let u (x : ℝ) := (ext f x * |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(2/3:ℝ)
  have hu0 (x : ℝ) : 0 ≤ u x := Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _
  have hsC := sharpC_nonneg
  obtain ⟨δ₁, hδ₁, hsmall⟩ := integral_small (rate_integrable hD) hu0
    (by positivity : 0 < 1/(8*(sharpC+1)))
  let D := C/A^3
  have hD0 : 0 < D := by positivity
  let θ := min (δ₁/2) (ε/(8*D*(F+1)))
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  refine ⟨θ, hθ, fun K hK hK0 hKθ => ?_⟩
  obtain ⟨δ, hδ, hnear⟩ := nearSet_small hD hK hK0 hθ
  rw [posSet_ext] at hnear
  let W := nearSet (ext f) K δ
  have hW : IsClosed W := nearSet_closed hD K δ
  have hW1 : W ⊆ Icc 0 1 := inter_subset_left
  let v := volume.real (Ioc 0 1 ∩ Pos (ext f) W)
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hv : v ≤ 2*θ := hnear.trans (by linarith)
  -- mass and sharp risk of W are small
  have hvD : D*((F+1)*v) ≤ ε/4 := by
    have h1 : θ ≤ ε/(8*D*(F+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    calc _ ≤ D*((F+1)*(2*θ)) := by gcongr
      _ ≤ _ := by linarith
  have hmass : (∫ x in Ioc 0 1 ∩ W, ext f x) ≤ F*v := by
    rw [integral_pos_part hD.nonneg hW.measurableSet fun x hx => hx]
    have h1 : (∫ x in Ioc 0 1 ∩ Pos (ext f) W, ext f x) ≤
        ∫ _ in Ioc 0 1 ∩ Pos (ext f) W, F := by
      refine setIntegral_mono (((hD.cont.intervalIntegrable 0 1).1).mono_set inter_subset_left)
        (integrableOn_const (measure_ne_top_of_subset inter_subset_left (by simp))) fun x => hF x
    refine h1.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hrisk : sharpC*(∫ x in W, (f x * |deriv f x|)^(2/3:ℝ)) ≤ 1/8 := by
    rw [← rate_ext hW.measurableSet hW1,
      integral_pos_part hD.nonneg hW.measurableSet fun x hx => by
        rw [hx, zero_mul, Real.zero_rpow (by norm_num)]]
    have h1 := hsmall _ inter_subset_left (hv.trans (by
      have : θ ≤ δ₁/2 := min_le_left _ _
      linarith))
    calc _ ≤ sharpC*(1/(8*(sharpC+1))) := by gcongr
      _ ≤ _ := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  filter_upwards [region_loss_closed h hW hW1 (by norm_num : (0:ℝ) < 1/8),
    cbrt_tendsto.eventually_ge_atTop 2, cbrt_tendsto.eventually_ge_atTop (1/δ),
    cbrt_tendsto.eventually_ge_atTop ((4*D*(TV+1)/ε)^4), eventually_gt_atTop 0]
    with n ⟨R, hR0, hRi, hRe, hRb⟩ hT2 hTδ hTe hn
  obtain ⟨hn3, hn2⟩ := cbrt_facts n
  rw [hn2]
  generalize (n:ℝ)^(1/3:ℝ) = T at *
  have hT : 0 < T := by linarith
  obtain ⟨V, hV0, hVi, hVe, hVb⟩ := hmaj _ _ hD n T hT2 hn3 A hA hA1 Kᶜ W hW.measurableSet
    (nearSet_near (by rwa [one_div_le hT hδ]))
  rw [h.law_ext] at hVi hVe hVb
  refine ⟨fun X => V X + 24*A*T*R X, fun X => add_nonneg (hV0 X) (mul_nonneg (by positivity)
    (hR0 X)), hVi.add (hRi.const_mul _), ?_, ?_⟩
  · rw [integral_add hVi (hRi.const_mul _), integral_const_mul]
    -- the fourth root of T beats the constant
    let q := √(√T)
    have hq0 : 0 < q := by positivity
    have hq2 : q^2 = √T := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hq4 : q^4 = T := by
      rw [show q^4 = (q^2)^2 by ring, hq2, Real.sq_sqrt hT.le]
    have hq : 4*D*(TV+1) ≤ ε*q := by
      have h1 : 4*D*(TV+1)/ε ≤ q := by
        rw [← hq4] at hTe
        exact le_of_pow_le_pow_left₀ (by norm_num) hq0.le hTe
      rwa [div_le_iff₀' hε] at h1
    have e1 : D*(T*√T*q*(TV+1)) ≤ ε/4*T^2 := by
      have h1 : T^2 = T*√T*q*q := by
        rw [← hq2]; nth_rw 1 [show T^2 = T*T by ring]; nth_rw 2 [← hq4]; ring
      calc _ = T*√T*q*(4*D*(TV+1))/4 := by ring
        _ ≤ T*√T*q*(ε*q)/4 := by gcongr
        _ = _ := by rw [h1]; ring
    have e2 : D*(T^2*((∫ x in Ioc 0 1 ∩ W, ext f x) + v)) ≤ ε/4*T^2 := by
      calc _ ≤ D*(T^2*(F*v + v)) := by gcongr
        _ = D*((F+1)*v)*T^2 := by ring
        _ ≤ _ := by gcongr
    have e3 : (∫ X, V X ∂sampleLaw f n) ≤ ε/2*T^2 := by
      refine hVe.trans ?_
      change D*(T^2*((∫ x in Ioc 0 1 ∩ W, ext f x) + v) + T*√T*q*(TV+1)) ≤ _
      linarith
    have e4 : 24*A*T*(∫ X, R X ∂sampleLaw f n) ≤ ε*T*(T*(1/4)) := by
      have h1 : (∫ X, R X ∂sampleLaw f n) ≤ T*(1/4) :=
        hRe.trans (mul_le_mul_of_nonneg_left (by linarith) hT.le)
      have h2 : 0 ≤ ∫ X, R X ∂sampleLaw f n := integral_nonneg hR0
      gcongr
    have : 0 ≤ ε*T^2 := by positivity
    linarith
  · filter_upwards [hVb, hRb] with X h1 h2 B e hB
    have he := excess_nonneg hn hB
    have h3 := h1 B hB.1
    have h4 := h2 B e hB
    have h5 : (∫ x in Ioc 0 1 ∩ W, (histogram X B x - ext f x)^2) =
        ∫ x in W, (histogram X B x - f x)^2 := by
      rw [← integral_inter_unit hW1]
      exact setIntegral_congr_fun (measurableSet_Ioc.inter hW.measurableSet) fun x hx => by
        simp only [ext_eq (hW1 hx.2)]
    rw [h5] at h3
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 24*A*T)
    have h7 : 24*A*(e*T^2) ≤ ε*(e*T^2) := by gcongr
    have h8 : 24*A*T*(R X + e*T) = 24*A*T*R X + 24*A*(e*T^2) := by ring
    linarith

end OracleCount.SharpCount
