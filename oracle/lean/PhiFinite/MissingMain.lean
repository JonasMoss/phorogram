module

public import PhiFinite.MissingSum
public import PhiFinite.Quiet
public import PhiFinite.Ties
public import PhiFinite.Corollary

/-! # Firm windows without a mild knot are rare

Stage 9, part E, in `oracle/notes/phi-law-finite.md`, section 9.9. `firm_missing` is the mean of
`miss_sum`. The four terms are the windows that are not quiet (`quiet_prob`), the dear bins
(`mean_price`), the kinks at knots with a short bin (`short_kinks_rare`) and the tied cells
(`ties_rare`). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

theorem quiet_measurable (δ Y : ℝ) (a : ℕ) : MeasurableSet {g : ℕ → ℝ | ¬ Quiet δ Y a g} := by
  have h : {g : ℕ → ℝ | ¬ Quiet δ Y a g} =
      (⋂ k : ℕ, {g | δ * |(k:ℝ) - a| ≤ 2*Y + 1 → |g k| ≤ δ^(-(1/16) : ℝ)})ᶜ := by
    ext g; simp [Quiet]
  rw [h]
  refine (MeasurableSet.iInter fun k => ?_).compl
  by_cases hk : δ * |(k:ℝ) - a| ≤ 2*Y + 1
  · simp only [hk, true_imp_iff]
    exact measurableSet_le (measurable_pi_apply k).norm measurable_const
  · simp [hk]

theorem lintegral_four {A B C : (ℕ → ℝ) → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) (D : (ℕ → ℝ) → ℝ≥0∞) : ∫⁻ g, A g + B g + C g + D g ∂gaussLaw =
      ∫⁻ g, A g ∂gaussLaw + ∫⁻ g, B g ∂gaussLaw + ∫⁻ g, C g ∂gaussLaw + ∫⁻ g, D g ∂gaussLaw := by
  rw [← lintegral_add_left hA, ← lintegral_add_left (by fun_prop),
    ← lintegral_add_left (by fun_prop)]

/-- The mean of the number of windows that are not quiet. -/
theorem loud_mean {δ Y U y : ℝ} {N m : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hU : 0 < U) (hy : 0 < y)
    (hN : 0 < N) (hδy : δ * U ≤ y)
    (hq : ∀ a : ℕ, gaussLaw.real {g | ¬ Quiet δ Y a g} ≤ δ^4) :
    ∫⁻ g, ∑ c ∈ Finset.range m,
      {g | ¬ Quiet δ Y (c*N) g}.indicator (fun _ => ENNReal.ofReal U) g ∂gaussLaw ≤
        ENNReal.ofReal (y * (δ*(N*m : ℕ))) := by
  rw [lintegral_finsetSum _ fun c _ => measurable_const.indicator (quiet_measurable _ _ _)]
  have h1 : ∀ c ∈ Finset.range m, ∫⁻ g, {g | ¬ Quiet δ Y (c*N) g}.indicator
      (fun _ => ENNReal.ofReal U) g ∂gaussLaw ≤ ENNReal.ofReal (U * δ^4) := fun c _ => by
    rw [lintegral_indicator_const (quiet_measurable _ _ _), ENNReal.ofReal_mul hU.le]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hq _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (m:ℝ) ≤ (N*m : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left m hN
  have h3 : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  calc (m:ℝ) * (U * δ^4) = (δ*U) * (δ * m) * δ^2 := by ring
    _ ≤ y * (δ * (N*m : ℕ)) * 1 := by gcongr
    _ = _ := mul_one _

theorem firm_missing : ∀ e U y : ℝ, 0 < e → e ≤ 1 → 0 < U → 0 < y → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y s : ℝ, Y₀ ≤ Y → 0 < s → s < U →
    ∃ h₀ : ℝ, 1 ≤ h₀ ∧ ∀ (h : ℝ) (N : ℕ), h₀ ≤ h → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ L : ℝ, ∀ (m : ℕ) (S : Set ℕ), L ≤ δ*(N*m : ℕ) →
      (∀ k ∈ S, Odd k) →
        ∫⁻ g, ∑ c ∈ Finset.range m, volume {u | u ∈ Ioo s U ∧
          Firm δ e ρ Y h S (c*N) N (N*m) u g ∧
          ¬ ∃ i p j, Mild δ ρ Y (chain δ e S (N*m) g) (c*N) N g i p j} ∂gaussLaw ≤
            ENNReal.ofReal (y * (δ*(N*m : ℕ))) := by
  intro e U y he he1 hU hy
  obtain ⟨ρ₁, δ₁, hρ₁, hδ₁, short⟩ := short_kinks_rare e (y/4) he he1 (by positivity)
  refine ⟨min ρ₁ 1, lt_min hρ₁ one_pos, fun ρ hρ hρ' => ?_⟩
  have hρ2 := hρ'.trans (min_le_left _ _)
  have hρ3 := hρ'.trans (min_le_right _ _)
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = 32*U/y := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  refine ⟨max 1 (max (96*κ) (κ/ρ)), le_max_left _ _, fun Y s hY hs hsU => ?_⟩
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
  have hY2 : 96*κ ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hY3 : κ/ρ ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hY
  have hY0 : 0 < Y := by linarith
  have hκ1 : κ ≤ Y^3/96 := by
    have : Y ≤ Y^3 := le_self_pow₀ hY1 (by norm_num)
    linarith
  have hκ2 : κ ≤ ρ*Y^2 := by
    have h1 : Y ≤ Y^2 := le_self_pow₀ hY1 (by norm_num)
    rw [div_le_iff₀ hρ, mul_comm] at hY3
    exact hY3.trans (mul_le_mul_of_nonneg_left h1 hρ.le)
  obtain ⟨h₁, hh₁, chain'⟩ := firm_chain e ρ s U Y he he1 hρ hs hY1
  obtain ⟨h₂, hh₂, apart⟩ := firm_apart e ρ s U Y he he1 hρ hρ3 hs hsU hY1
  refine ⟨max h₁ h₂, hh₁.trans (le_max_left _ _), fun h N hh hN hN2 => ?_⟩
  obtain ⟨γ, δ₂, hγ, hδ₂, ties⟩ := ties_rare e (ρ/64) (s/4) (y/(8*U)) he he1 (by positivity)
    (by linarith) (by positivity) (by positivity)
  obtain ⟨δ₃, hδ₃, chain''⟩ := chain' h γ (s/4) N ((le_max_left _ _).trans hh) hγ (by positivity) hN
  obtain ⟨δ₄, hδ₄, apart'⟩ := apart h N ((le_max_right _ _).trans hh) hN hN2
  obtain ⟨δ₅, hδ₅, quiet⟩ := quiet_prob Y hY0
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨δ₆, hδ₆, d6⟩ : ∃ δ₆ : ℝ, 0 < δ₆ ∧ ∀ δ, δ ≤ δ₆ →
      δ ≤ 1/8 ∧ δ ≤ ρ/128 ∧ δ*N ≤ ρ/8 ∧ δ*U ≤ y/4 := by
    refine ⟨min (1/8) (min (ρ/128) (min (ρ/8/N) (y/4/U))), by positivity, fun δ h => ?_⟩
    simp only [le_min_iff] at h
    exact ⟨h.1, h.2.1, (le_div_iff₀ hN').1 h.2.2.1, (le_div_iff₀ hU).1 h.2.2.2⟩
  refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ δ₆)))), by positivity, fun δ hδ hδ' => ?_⟩
  simp only [le_min_iff] at hδ'
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hδ'
  obtain ⟨f1, f2, f3, f4⟩ := d6 δ e6
  obtain ⟨L, hL⟩ := ties δ hδ e2
  refine ⟨max 1 L, fun m S hm hS => ?_⟩
  have hm1 := (le_max_left _ _).trans hm
  have hm2 := (le_max_right _ _).trans hm
  obtain ⟨M, hM⟩ : ∃ M, M = N*m := ⟨_, rfl⟩
  rw [← hM] at hm1 hm2 ⊢
  have hM2 : Even M := hM ▸ hN2.mul_right m
  -- the cells
  obtain ⟨H, hHd⟩ : ∃ H, H = ⌊ρ/64/δ⌋₊ := ⟨_, rfl⟩
  have hH1 : H*δ ≤ ρ/64 := by
    rw [← le_div_iff₀ hδ, hHd]; exact Nat.floor_le (by positivity)
  have hH2 : ρ/64/2 ≤ H*δ := by
    have h1 : ρ/64/δ < H + 1 := by rw [hHd]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hH : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hH2; linarith
    · exact h0
  have hr : δ * (N + 4*H) < ρ/4 := by
    have : δ * (N + 4*H) = δ*N + 4*(H*δ) := by ring
    linarith
  -- one path
  have path (g : ℕ → ℝ) := miss_sum (g := g) (h := h) (γ := γ) (m := m) (M := M) (e := e) (S := S)
    (U := U) (s := s) (κ := κ) (ρ := ρ) (Y := Y) hδ he hs hY0 hN hH hr hS hκ hκ1 hκ2 hM
    (fun c hc hq => chain'' δ M (c*N) S g hδ e3 hM2 (hN2.mul_left c)
      (by rw [hM, ← Nat.succ_mul, mul_comm N m]; exact Nat.mul_le_mul_right N hc) hS hq)
    (fun c c' hcc hc' hq hq' u hu v hv hf hf' => apart' δ M c c' S g u v hδ e4 hM2 hcc
      (by rw [hM, mul_comm N m]; exact Nat.mul_le_mul_right N hc') hS hq hq' hu hv hf hf')
  refine (lintegral_mono path).trans ?_
  -- the means
  have g1 := loud_mean (Y := Y) (N := N) (m := m) hδ (by linarith) hU
    (show 0 < y/4 by positivity) hN f4 (fun a => quiet δ a hδ e5)
  rw [← hM] at g1
  have costm : Measurable fun g => ENNReal.ofReal (2*U/κ * cost δ e S M g) :=
    ((opt_measurable (finCost_measurable δ e
      (wall_measurable δ e S M)) M).const_mul _).ennreal_ofReal
  have shortm : Measurable fun g => ENNReal.ofReal (shortKink δ ρ g (chain δ e S M g)) :=
    (shortKink_measurable δ e ρ S M).ennreal_ofReal
  have loudm : Measurable fun g => ∑ c ∈ Finset.range m,
      {g | ¬ Quiet δ Y (c*N) g}.indicator (fun _ => ENNReal.ofReal U) g :=
    Finset.measurable_fun_sum _ fun c _ => measurable_const.indicator (quiet_measurable _ _ _)
  have g2 : ∫⁻ g, ENNReal.ofReal (2*U/κ * cost δ e S M g) ∂gaussLaw ≤
      ENNReal.ofReal (y/4 * (δ*M)) := by
    have k0 : 0 ≤ 2*U/κ := by positivity
    simp only [ENNReal.ofReal_mul k0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (mean_price hδ f1 he he1 hM2 hm1
      fun g => wall_site hδ he hS M g) _).trans ?_
    rw [← ENNReal.ofReal_mul k0]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hκd]; field_simp; ring
  have g3 : ∫⁻ g, ENNReal.ofReal (shortKink δ ρ g (chain δ e S M g)) ∂gaussLaw ≤
      ENNReal.ofReal (y/4 * (δ*M)) :=
    (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (shortKink_mono hρ2 g _)).trans
      (short δ M S hδ e1 hM2 hm1 hS)
  have g4 : ∫⁻ g, 2 * ENNReal.ofReal U * (∑ k ∈ Finset.range (M/H),
      {g | Tied δ e S M H γ (s/4) g k}.indicator 1 g : ℝ≥0∞) ∂gaussLaw ≤
        ENNReal.ofReal (y/4 * (δ*M)) := by
    rw [lintegral_const_mul' _ _ (by finiteness)]
    refine (mul_le_mul_right (hL M H S hM2 hm2 hH2 hH1 hS) _).trans ?_
    rw [show (2:ℝ≥0∞) * ENNReal.ofReal U = ENNReal.ofReal (2*U) by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring
  rw [lintegral_four loudm costm shortm]
  refine (add_le_add (add_le_add (add_le_add g1 g2) g3) g4).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end OracleCount.PhiFinite
