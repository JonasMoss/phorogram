module

public import SharpCount.GoodWindow
public import SharpCount.Flat

/-! # Most windows are good

`window_prob`: the conditions of `Window` fail with small probability. The constants are chosen in
the order growth constant, window length, modulus, cell length. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- A normal variable with large variance is rarely small. -/
theorem gauss_small {v : ℝ≥0} (hv : v ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 v).real (Icc (-u) u) ≤ u/√v := by
  have hv0 : (0:ℝ) < v := by positivity
  have hs : 0 < √(v:ℝ) := Real.sqrt_pos.2 hv0
  have hp : 2*√(v:ℝ) ≤ √(2*Real.pi*v) := by
    rw [show 2*√(v:ℝ) = √(4*v) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.two_le_pi]
  have h1 : ∀ x ∈ Icc (-u) u, gaussianPDFReal 0 v x ≤ (2*√(v:ℝ))⁻¹ := fun x _ => by
    rw [gaussianPDFReal]
    calc _ ≤ (√(2*Real.pi*v))⁻¹ * 1 := by
          gcongr
          refine Real.exp_le_one_iff.2 ?_
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
      _ ≤ _ := by rw [mul_one]; gcongr
  have h2 : ∫ x in Icc (-u) u, gaussianPDFReal 0 v x ≤ ∫ _x in Icc (-u) u, (2*√(v:ℝ))⁻¹ :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
      (integrableOn_const (by simp)) measurableSet_Icc h1
  have h3 : ∫ _x in Icc (-u) u, (2*√(v:ℝ))⁻¹ = u/√v := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    field_simp; ring
  rw [measureReal_def, gaussianReal_apply_eq_integral _ hv]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (ENNReal.ofReal_le_ofReal ?_)
  rw [← h3]; exact h2

/-- The second difference of the path is rarely small. -/
theorem bent_prob {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) {y u v : ℕ} (h1 : y ≤ u) (h2 : u < v) :
    gaussLaw.real {g | |path δ g y - 2*path δ g u + path δ g v| ≤ s} ≤ s/√(wid δ y v) := by
  let A : Set (ℕ → ℝ) := {g | |√δ * ∑ l ∈ Finset.Ico y v, g l| ≤ s}
  have hA : MeasurableSet A := by
    have h : Measurable fun g : ℕ → ℝ => √δ * ∑ l ∈ Finset.Ico y v, g l := by fun_prop
    exact measurableSet_le h.norm measurable_const
  have hm : Measurable fun (g : ℕ → ℝ) l => if l < u then -g l else g l :=
    measurable_pi_iff.2 fun l => by split_ifs <;> fun_prop
  have h3 : {g | |path δ g y - 2*path δ g u + path δ g v| ≤ s} =
      (fun (g : ℕ → ℝ) l => if l < u then -g l else g l) ⁻¹' A := by
    ext g
    have e1 := path_sub δ g h1
    have e2 := path_sub δ g h2.le
    have e3 : ∑ l ∈ Finset.Ico y v, (if l < u then -g l else g l) =
        -(∑ l ∈ Finset.Ico y u, g l) + ∑ l ∈ Finset.Ico u v, g l := by
      rw [← Finset.sum_Ico_consecutive _ h1 h2.le, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Ico] at hl; rw [ite_eq_left hl.2]
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Ico] at hl; rw [ite_eq_right (by omega)]
    change |_| ≤ s ↔ |√δ * ∑ l ∈ Finset.Ico y v, (if l < u then -g l else g l)| ≤ s
    rw [e3, mul_add, mul_neg, ← e1, ← e2]
    have : path δ g y - 2*path δ g u + path δ g v =
      -(path δ g u - path δ g y) + (path δ g v - path δ g u) := by ring
    rw [this]
  have h4 : gaussLaw.real ((fun (g : ℕ → ℝ) l => if l < u then -g l else g l) ⁻¹' A) =
      gaussLaw.real A := by
    conv_rhs => rw [← sign_law (· < u)]
    rw [measureReal_def, measureReal_def, Measure.map_apply hm hA]
  have h5 : A = (fun g : ℕ → ℝ => ∑ l ∈ Finset.Ico y v, g l) ⁻¹' Icc (-(s/√δ)) (s/√δ) := by
    have h6 : 0 < √δ := Real.sqrt_pos.2 hδ
    ext g
    change |√δ * _| ≤ s ↔ _ ∈ Icc _ _
    rw [mem_Icc, ← abs_le, le_div_iff₀ h6, abs_mul, abs_of_pos h6, mul_comm]
  have hc : ((Finset.Ico y v).card : ℝ≥0) ≠ 0 := by
    rw [Nat.card_Ico]; exact Nat.cast_ne_zero.2 (by omega)
  have h7 := gauss_small hc (show 0 ≤ s/√δ by positivity)
  rw [← (gaussLaw_sum (Finset.Ico y v)).map_eq, measureReal_def,
    Measure.map_apply_of_aemeasurable (gaussLaw_sum _).aemeasurable measurableSet_Icc, ← h5,
    ← measureReal_def] at h7
  rw [h3, h4]
  refine h7.trans (le_of_eq ?_)
  rw [div_div, ← Real.sqrt_mul hδ.le, mul_comm δ]
  congr 2
  rw [← card_mul (by omega), NNReal.coe_natCast]

/-- The path is smooth on two neighbouring cells. -/
theorem smooth_prob {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) {H : ℕ} (hH : 0 < H) (z : ℕ) :
    gaussLaw.real {g | ¬ ∀ j j', z < j → j < z+2*H → z < j' → j' < z+2*H →
      |path δ g j - path δ g j'| ≤ σ} ≤ 43520*fourth*(H*δ)^2/σ^4 := by
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (show 1 ≤ H from hH) one_lt_two
  have hJ : 2*H ≤ 2^(J+2) := by rw [pow_succ]; omega
  have hJ' : (2:ℝ)^(J+2) ≤ 4*H := by
    have : ((2^J : ℕ):ℝ) ≤ H := Nat.cast_le.2 hJ1
    push_cast at this
    rw [pow_add]; linarith
  have hf := fourth_nonneg
  have hm : MeasurableSet {g : ℕ → ℝ | ∃ d ≤ 2^(J+2), σ/2 < |psum δ g d|} := by
    have e : {g : ℕ → ℝ | ∃ d ≤ 2^(J+2), σ/2 < |psum δ g d|} =
        ⋃ d, ⋃ _ : d ≤ 2^(J+2), {g | σ/2 < |psum δ g d|} := by ext g; simp
    rw [e]
    exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (psum_measurable δ d).norm
  have h1 := block_max hδ (J+2) (show 0 < σ/2 by positivity)
  rw [← comp_prob (add_right_injective z) hm] at h1
  refine le_trans (measureReal_mono fun g hg => ?_) (h1.trans ?_)
  · by_contra hc
    refine hg fun j j' a1 a2 a3 a4 => ?_
    have key (i : ℕ) (b1 : z < i) (b2 : i < z+2*H) : |path δ g i - path δ g z| ≤ σ/2 := by
      rw [path_right δ g b1.le]
      by_contra h
      exact hc ⟨i-z, by omega, not_le.1 h⟩
    have e : path δ g j - path δ g j' =
      (path δ g j - path δ g z) - (path δ g j' - path δ g z) := by ring
    rw [e]
    linarith [abs_sub (path δ g j - path δ g z) (path δ g j' - path δ g z), key j a1 a2,
      key j' a3 a4]
  · calc _ ≤ 170*fourth*(4*H*δ)^2/(σ/2)^4 := by gcongr
      _ = _ := by field_simp; ring

/-- **Good windows are likely.** -/
theorem window_prob {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ Y : ℝ, 1 ≤ Y ∧ ∃ K₁ : ℝ, 2 ≤ K₁ ∧
    ∀ K : ℝ, K₁ ≤ K → ∀ σ : ℝ, 0 < σ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (δ : ℝ) (H n y m : ℕ), 0 < δ → δ ≤ 1 →
      0 < H → H*δ ≤ r₀ → K ≤ 2*n*(H*δ) → 2*n*(H*δ) ≤ 3*K →
      gaussLaw.real {g | ¬ Window δ (path δ g) m y H n Y σ} ≤ ϑ := by
  obtain ⟨C, hC, htail⟩ := growth_tail
  have hf := fourth_nonneg
  set Y := 12*C/ϑ + 1 with hYdef
  have hY : 1 ≤ Y := le_add_of_nonneg_left (by positivity)
  have hY4 : C/Y^4 ≤ ϑ/12 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : Y ≤ Y^4 := le_self_pow₀ hY (by norm_num)
    have h2 : ϑ/12*Y = C + ϑ/12 := by rw [hYdef]; field_simp
    have h3 : ϑ/12*Y ≤ ϑ/12*Y^4 := by gcongr
    linarith
  set s := 4*(148*(1+Y)^2) + 1 with hs
  have hs0 : 0 < s := by positivity
  refine ⟨Y, hY, (4*s/ϑ)^2 + 2, le_add_of_nonneg_left (sq_nonneg _), fun K hK σ hσ => ?_⟩
  have hK0 : 0 < K := by linarith [sq_nonneg (4*s/ϑ)]
  set A := 3*K*(43520*fourth/σ^4) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨ϑ/(4*(A+1)), by positivity, fun δ H n y m hδ hδ1 hH hr hK1 hK2 => ?_⟩
  have hHδ : 0 < H*δ := by positivity
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h] at hK1; norm_num at hK1; linarith
  have hw : wid δ y (y+2*n*H) = 2*n*(H*δ) := by unfold wid; push_cast; ring
  have b1 : gaussLaw.real {g | |path δ g y - 2*path δ g (y+n*H) + path δ g (y+2*n*H)| ≤ s} ≤
      ϑ/4 := by
    have hnH : 0 < n*H := Nat.mul_pos hn hH
    refine (bent_prob hδ hs0.le (by omega) (by rw [mul_assoc]; omega)).trans ?_
    rw [hw, div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
    have : 4*s/ϑ ≤ √(2*n*(H*δ)) := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hϑ] at this
    linarith
  have b2 : gaussLaw.real {g | ∃ k ∈ Finset.range (2*n), ¬ ∀ j j', y+k*H < j → j < y+k*H+2*H →
      y+k*H < j' → j' < y+k*H+2*H → |path δ g j - path δ g j'| ≤ σ} ≤ ϑ/4 := by
    have e : {g | ∃ k ∈ Finset.range (2*n), ¬ ∀ j j', y+k*H < j → j < y+k*H+2*H →
        y+k*H < j' → j' < y+k*H+2*H → |path δ g j - path δ g j'| ≤ σ} =
        ⋃ k ∈ Finset.range (2*n), {g | ¬ ∀ j j', y+k*H < j → j < y+k*H+2*H →
          y+k*H < j' → j' < y+k*H+2*H → |path δ g j - path δ g j'| ≤ σ} := by ext g; simp
    rw [e]
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ =>
      smooth_prob hδ hσ hH (y+k*H)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ = 2*n*(H*δ)*(43520*fourth/σ^4)*(H*δ) := by push_cast; ring
      _ ≤ 3*K*(43520*fourth/σ^4)*(ϑ/(4*(A+1))) := by gcongr
      _ = A*(ϑ/(4*(A+1))) := by rw [hA]
      _ ≤ (A+1)*(ϑ/(4*(A+1))) := by gcongr; linarith
      _ = _ := by field_simp
  have t1 := (htail δ hδ hδ1 y m Y (by linarith)).trans hY4
  have t2 := (htail δ hδ hδ1 (y+n*H) m Y (by linarith)).trans hY4
  have t3 := (htail δ hδ hδ1 (y+2*n*H) m Y (by linarith)).trans hY4
  set B1 := {g | |path δ g y - 2*path δ g (y+n*H) + path δ g (y+2*n*H)| ≤ s}
  set B2 := {g | ∃ k ∈ Finset.range (2*n), ¬ ∀ j j', y+k*H < j → j < y+k*H+2*H →
      y+k*H < j' → j' < y+k*H+2*H → |path δ g j - path δ g j'| ≤ σ}
  set T1 := {g | ¬ Grow δ (path δ g) m y Y}
  set T2 := {g | ¬ Grow δ (path δ g) m (y+n*H) Y}
  set T3 := {g | ¬ Grow δ (path δ g) m (y+2*n*H) Y}
  have hsub : {g | ¬ Window δ (path δ g) m y H n Y σ} ⊆ B1 ∪ (B2 ∪ (T1 ∪ (T2 ∪ T3))) := by
    intro g hg
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    refine hg ⟨not_not.1 c3, not_not.1 c4, not_not.1 c5, not_le.1 c1,
      fun k hk j j' a1 a2 a3 a4 => ?_⟩
    have e : y+(k+2)*H = y+k*H+2*H := by ring
    rw [e] at a2 a4
    by_contra h
    exact c2 ⟨k, Finset.mem_range.2 (by omega), fun h' => h (h' j j' a1 a2 a3 a4)⟩
  have u1 := measureReal_union_le (μ := gaussLaw) B1 (B2 ∪ (T1 ∪ (T2 ∪ T3)))
  have u2 := measureReal_union_le (μ := gaussLaw) B2 (T1 ∪ (T2 ∪ T3))
  have u3 := measureReal_union_le (μ := gaussLaw) T1 (T2 ∪ T3)
  have u4 := measureReal_union_le (μ := gaussLaw) T2 T3
  linarith [measureReal_mono (μ := gaussLaw) hsub]

end OracleCount.SharpCount.Mesh
