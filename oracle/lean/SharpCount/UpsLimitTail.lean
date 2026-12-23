module

public import SharpCount.UpsLimit
public import SharpCount.UpsLimitLoss
public import SharpCount.KappaFlat
import Mathlib.Tactic

/-! # The tail of the up-crossings

For every ϱ the up-crossings of every partition are at most a random variable with mean at most
ϱ n^{2/3} plus a multiple of n^{1/3} times the scaled loss. With the tail of the oracle loss this
gives uniform integrability for all near fits at once. No second moment of a majorant is needed:
long windows make the noise small, and only the factor of the loss grows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ}

/-- Long windows on one interval where f is positive. -/
theorem ups_long (h : H1Density f) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hp : ∀ x ∈ Icc l r, 0 < f x) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (sampleLaw f n) ∧
      (∫ X, V X ∂sampleLaw f n) ≤ ϱ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, FreePartition B →
        (ups X B (Icc l r) : ℝ) ≤ V X + A*(n:ℝ)^(1/3:ℝ)*(n*histLoss f X B) := by
  have hD := h.dens
  have hsub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le)
    hD.cont.continuousOn
  set lo := ext f x₀
  have hlo : 0 < lo := by simp only [lo]; rw [ext_eq (hsub hx₀)]; exact hp x₀ hx₀
  have hf : ∀ x ∈ Icc l r, lo ≤ ext f x := fun x hx => hmin hx
  obtain ⟨C, hC, hwin⟩ := flat_window
  have hC0 : 0 < C := by linarith
  let b := 1 + (C/ϱ)^2
  have hb : 1 ≤ b := by simp only [b]; linarith [sq_nonneg (C/ϱ)]
  have hCb : C/√b ≤ ϱ := by
    have h1 : C/ϱ ≤ √b := Real.le_sqrt_of_sq_le (by simp only [b]; linarith)
    rw [div_le_iff₀ (by positivity)]
    rwa [div_le_iff₀ hϱ, mul_comm] at h1
  have hfl := hlo.trans_le (hf l (left_mem_Icc.mpr hlr.le))
  have hlt : 0 < prim (ext f) r - prim (ext f) l := sub_pos.mpr (hD.prim_lt hlr (.inl hfl))
  have h0 : 0 ≤ prim (ext f) l := prim_zero.symm.trans_le (hD.mono hl)
  have h1 : prim (ext f) r ≤ 1 := (hD.mono hr).trans_eq hD.prim_one
  refine ⟨C*√b/lo, by positivity, ?_⟩
  filter_upwards [cbrt_tendsto.eventually_ge_atTop 2, cbrt_tendsto.eventually_ge_atTop (2*b),
    cbrt_tendsto.eventually_ge_atTop (b/(prim (ext f) r - prim (ext f) l))] with n hT h2 h3
  obtain ⟨-, hn, he⟩ := cube_scale n
  rw [← he]
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := by linarith
  rw [div_le_iff₀ hlt] at h3
  obtain ⟨V, hV, hVi, hVm, hall⟩ := hwin _ _ hD n T hT hn _ _ b h0 h1 hb (by linarith)
    (by linarith)
  rw [h.law_ext] at hVi hVm hall
  refine ⟨V, hV, hVi, hVm.trans ?_, ?_⟩
  · have h4 : 0 ≤ C/√b*T^2 := by positivity
    calc C*T^2*(prim (ext f) r - prim (ext f) l)/√b =
          C/√b*T^2*(prim (ext f) r - prim (ext f) l) := by ring
      _ ≤ C/√b*T^2*1 := mul_le_mul_of_nonneg_left (by linarith) h4
      _ ≤ ϱ*T^2 := by rw [mul_one]; gcongr
  · have hne := time_ne hD n (prim (ext f) l)
    rw [h.law_ext] at hne
    filter_upwards [hall, hne] with X hX hXl B hB
    have h5 := (hX B hB _ (loss_energy hD hB hT0 hn hl hlr hr hlo hf)).1
    have h7 : (ups X B (Icc l r) : ℝ) ≤
        upsTime (ext f) X B (Ioc (prim (ext f) l) (prim (ext f) r)) :=
      Nat.cast_le.mpr (ups_le_of_imp fun i hi =>
        ⟨(hD.mono hi.1).lt_of_ne (hXl i).symm, hD.mono hi.2⟩)
    refine h7.trans (h5.trans (add_le_add le_rfl ?_))
    have h6 : ∫ z in l..r, (histogram X B z - ext f z)^2 ≤ histLoss f X B := by
      rw [loss_ext hl hlr.le hr]; exact loss_interval h X hB hl hlr.le hr
    calc C*T*√b*(n*(∫ z in l..r, (histogram X B z - ext f z)^2)/lo)
        ≤ C*T*√b*(n*histLoss f X B/lo) := by gcongr
      _ = _ := by ring

/-- **The tail of the up-crossings.** -/
theorem ups_tail (h : H1Density f) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (sampleLaw f n) ∧
      (∫ X, V X ∂sampleLaw f n) ≤ ϱ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, FreePartition B →
        (ups X B univ : ℝ) ≤ V X + A*(n:ℝ)^(1/3:ℝ)*(n*histLoss f X B) := by
  obtain ⟨θ, hθ, hthin⟩ := thin_region h (half_pos hϱ)
  obtain ⟨s, lo, hlo, hs, hsep, hf, hsθ⟩ := exists_thin_cover h hθ
  let ϱ' := ϱ/(2*(s.card+1))
  have hϱ' : 0 < ϱ' := by positivity
  have hpiece (p) (hp : p ∈ s) := ups_long h (hs.mem p hp).1 (hs.mem p hp).2.1 (hs.mem p hp).2.2
    (fun x hx => hlo.trans_le (hf x (mem_cover.mpr ⟨p, hp, hx⟩))) hϱ'
  choose! A hA hev using hpiece
  refine ⟨∑ p ∈ s, A p + ϱ/2, add_nonneg (Finset.sum_nonneg hA) (by positivity), ?_⟩
  filter_upwards [hthin (cover s) (cover_closed s) (cover_frontier s) hsθ,
    (Finset.eventually_all s).mpr hev, eventually_gt_atTop 0] with n ⟨W, hW0, hWi, hWm, hW⟩ hn hpos
  choose! V hV0 hVi hVm hV using hn
  obtain ⟨hT0, hn3, he⟩ := cube_scale n
  have hn' : (0:ℝ) < n := by exact_mod_cast hpos
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [← he] at hWm hVm hW ⊢
  set T := (n:ℝ)^(1/3:ℝ)
  have hSi := integrable_finsetSum s hVi
  refine ⟨fun X => ∑ p ∈ s, V p X + W X, fun X => add_nonneg (Finset.sum_nonneg fun p hp =>
    hV0 p hp X) (hW0 X), hSi.add hWi, ?_, ?_⟩
  · rw [integral_add hSi hWi, integral_finsetSum _ hVi]
    have h1 : ∑ p ∈ s, (∫ X, V p X ∂sampleLaw f n) ≤ ϱ/2*T^2 := by
      refine (Finset.sum_le_sum hVm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp only [ϱ']
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · filter_upwards [hW, (Finset.eventually_all s).mpr hV] with X h1 h2 B hB
    -- every partition has excess at most its scaled loss
    have hL : 0 ≤ histLoss f X B := histLoss_nonneg _ _ _
    have h3 := h1 B (n*histLoss f X B/T) ⟨hB, by
      change _ ≤ _ + n*histLoss f X B/T*T
      rw [div_mul_cancel₀ _ hT.ne']
      exact le_add_of_nonneg_left (mul_nonneg hn'.le (oracleLoss_nonneg f X))⟩
    have e1 : ϱ/2*(n*histLoss f X B/T)*T^2 = ϱ/2*T*(n*histLoss f X B) := by field_simp
    rw [e1] at h3
    have h4 := Finset.sum_le_sum fun p hp => h2 p hp B hB
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h4
    rw [ups_split X B s hsep]
    push_cast
    linarith

end OracleCount.SharpCount
