module

public import PhiFinite.MixWindows
public import PhiFinite.MixGap
public import PhiFinite.LevOutside
public import PhiFinite.LawBeta
public import PhiFinite.LossMean
public import PhiFinite.SlopesKinks
import Mathlib.Tactic

/-! # The local law from two statements

The end of 9.11 of `oracle/notes/phi-law-finite.md`. `WindowSums` is the statement of `window_sums`
and `EndsSmall` is that of `ends_small_all`. They are hypotheses here.

* `slope_law_of`: the derivative in θ. The number of kinks that the level counts in a window does
  not depend on whether the window is coarse. So the factors θ and 1-θ cancel.
* `local_law_small`: the integral over θ, with the two ends of [0,1]. It holds for all small e.
  `local_law_of` keeps one e.
* `phi_law_sums`: together with `kinks_agree` this gives `PhiLaw c` for some c > 0. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The statement of `window_sums`. -/
def WindowSums : Prop := ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ c₀ * x^2 →
    e ≤ 1 → ∃ U ρ s Y : ℝ, 0 < ρ ∧ 0 < s ∧ s < U ∧ 1 ≤ Y ∧ ∃ N : ℕ, 0 < N ∧ Even N ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ m : ℕ in atTop, ∀ T ⊆ Finset.range m,
      let ℓ := δ * (N*m : ℕ)
      let F := fun T => meanCost δ e (odds N T) (N*m)
      let J := fun c => levelKink δ e ρ Y s U N m c T
      |2 * ∑ c ∈ Finset.range m, J c - beta δ e (odds N T) (N*m) * ℓ| ≤ x * ℓ ∧
      ∑ c ∈ Finset.range m \ T, (F (insert c T) - F T) ≤
        √δ * (4 * gammaTwo * ∑ c ∈ Finset.range m \ T, J c + x * ℓ) ∧
      √δ * (4 * gammaTwo * ∑ c ∈ T, J c - x * ℓ) ≤ ∑ c ∈ T, (F T - F (T.erase c))

/-- The statement of `ends_small_all`. -/
def EndsSmall : Prop := ∀ ε : ℝ, 0 < ε → ∃ θ₀ e₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ θ₀ ≤ ε ∧
    0 < e₀ ∧ e₀ ≤ 1 ∧ ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (e δ : ℝ) (N m : ℕ), 0 < e → e ≤ e₀ →
      0 < δ → δ ≤ δ₀ → 0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ₀ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ₀) F ≤ ε * √δ * (δ*(N*m : ℕ))

/-! ### Means of sums over windows -/

theorem winMean_congr {m : ℕ} {θ : ℝ} {F H : Finset ℕ → ℝ} (h : ∀ T ⊆ Finset.range m, F T = H T) :
    winMean m θ F = winMean m θ H :=
  Finset.sum_congr rfl fun T hT => by rw [h T (Finset.mem_powerset.1 hT)]

theorem winMean_swap (m : ℕ) (θ : ℝ) (A : Finset ℕ) (H : ℕ → Finset ℕ → ℝ) :
    winMean m θ (fun T => ∑ c ∈ A, H c T) = ∑ c ∈ A, winMean m θ (H c) := by
  simp only [winMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem winMean_affine (m : ℕ) (θ a b : ℝ) (F : Finset ℕ → ℝ) :
    winMean m θ (fun T => a * F T + b) = a * winMean m θ F + b := by
  conv_rhs => rw [← winMean_const m θ b]
  simp only [winMean, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ => by ring

/-- Sums over the coarse and over the fine windows, if no term depends on its own window. -/
theorem winMean_parts {m : ℕ} {H : ℕ → Finset ℕ → ℝ}
    (h : ∀ c < m, ∀ T, H c (insert c T) = H c (T.erase c)) (θ : ℝ) :
    winMean m θ (fun T => ∑ c ∈ T, H c T) = θ * ∑ c ∈ Finset.range m, winMean m θ (H c) ∧
      winMean m θ (fun T => ∑ c ∈ Finset.range m \ T, H c T) =
        (1 - θ) * ∑ c ∈ Finset.range m, winMean m θ (H c) := by
  constructor
  · rw [Finset.mul_sum, winMean_congr (H := fun T => ∑ c ∈ Finset.range m,
      if c ∈ T then H c T else 0) fun T hT => ?_, winMean_swap]
    · exact Finset.sum_congr rfl fun c hc =>
        (winMean_mem (Finset.mem_range.1 hc) (h c (Finset.mem_range.1 hc)) θ).1
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT]
  · rw [Finset.mul_sum, winMean_congr (H := fun T => ∑ c ∈ Finset.range m,
      if c ∈ T then 0 else H c T) fun T _ => ?_, winMean_swap]
    · exact Finset.sum_congr rfl fun c hc =>
        (winMean_mem (Finset.mem_range.1 hc) (h c (Finset.mem_range.1 hc)) θ).2
    · rw [Finset.sdiff_eq_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all

/-! ### The derivative -/

/-- **The derivative.** θ₀ is chosen before e. -/
theorem slope_law_of (hw : WindowSums) : ∀ θ₀ ε : ℝ, 0 < θ₀ → θ₀ ≤ 1/2 → 0 < ε → ∃ e₀ : ℝ,
    0 < e₀ ∧ e₀ ≤ 1 ∧
    ∀ e : ℝ, 0 < e → e ≤ e₀ → ∃ (δ₀ : ℝ) (N : ℕ), 0 < δ₀ ∧ 0 < N ∧ Even N ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ m : ℕ in atTop, ∀ θ ∈ Icc θ₀ (1-θ₀),
      let F := fun T => meanCost δ e (odds N T) (N*m)
      |∑ c ∈ Finset.range m, winMean m θ (fun T => F (insert c T) - F (T.erase c)) -
        2 * gammaTwo * √δ * (δ*(N*m : ℕ)) * winMean m θ (fun T => beta δ e (odds N T) (N*m))| ≤
          ε * √δ * (δ*(N*m : ℕ)) := by
  intro θ₀ ε hθ₀ hθ₁ hε
  obtain ⟨c₀, hc₀, hw⟩ := hw
  let x := min 1 (ε / (1/θ₀ + 2))
  have hx : 0 < x := lt_min one_pos (by positivity)
  have hx2 : x * (1/θ₀ + 2) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨min 1 (c₀*x^2), by positivity, min_le_left _ _, fun e he he₀ => ?_⟩
  obtain ⟨U, ρ, s, Y, -, -, -, -, N, hN, hN2, δ₀, hδ₀, hw⟩ := hw x hx (min_le_left _ _) e he
    (he₀.trans (min_le_right _ _)) (he₀.trans (min_le_left _ _))
  refine ⟨δ₀, N, hδ₀, hN, hN2, fun δ hδ hδ' => ?_⟩
  filter_upwards [hw δ hδ hδ'] with m hw θ hθ
  dsimp only at hw ⊢
  have h0 : 0 < θ := hθ₀.trans_le hθ.1
  have h1 : 0 < 1 - θ := by linarith [hθ.2]
  have h1' : θ ≤ 1 := by linarith
  have hq : 0 ≤ √δ := Real.sqrt_nonneg δ
  set ℓ := δ * ((N*m : ℕ) : ℝ) with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  let F (T : Finset ℕ) : ℝ := meanCost δ e (odds N T) (N*m)
  let G (c : ℕ) (T : Finset ℕ) : ℝ := F (insert c T) - F (T.erase c)
  let J (c : ℕ) (T : Finset ℕ) : ℝ := levelKink δ e ρ Y s U N m c T
  let b (T : Finset ℕ) : ℝ := beta δ e (odds N T) (N*m)
  obtain ⟨g1, g2⟩ := winMean_parts (m := m) (H := G) (fun c _ T => by simp [G]) θ
  obtain ⟨j1, j2⟩ := winMean_parts (m := m) (H := J)
    (fun c hc T => levelKink_win hδ he ρ Y s U hN hN2 hc T) θ
  let A := ∑ c ∈ Finset.range m, winMean m θ (G c)
  let B := ∑ c ∈ Finset.range m, winMean m θ (J c)
  let β := winMean m θ b
  -- the three claims of `WindowSums` in the mean over T
  have k1 : |2*B - ℓ*β| ≤ x*ℓ := by
    have e1 : 2*B = winMean m θ fun T => 2 * (∑ c ∈ Finset.range m, J c T) + 0 := by
      rw [winMean_affine, winMean_swap, add_zero]
    rw [abs_le]
    constructor
    · have h2 : winMean m θ (fun T => ℓ * b T + -(x*ℓ)) ≤ 2*B := by
        rw [e1]
        refine winMean_mono h0.le h1' fun T hT => ?_
        have := (abs_le.1 (hw T hT).1).1
        linarith
      rw [winMean_affine] at h2
      linarith
    · have h2 : 2*B ≤ winMean m θ (fun T => ℓ * b T + x*ℓ) := by
        rw [e1]
        refine winMean_mono h0.le h1' fun T hT => ?_
        have := (abs_le.1 (hw T hT).1).2
        linarith
      rw [winMean_affine] at h2
      linarith
  have k2 : (1-θ)*A ≤ √δ*(4*gammaTwo*((1-θ)*B) + x*ℓ) := by
    have h2 : (1-θ)*A ≤ winMean m θ fun T =>
        √δ*(4*gammaTwo) * (∑ c ∈ Finset.range m \ T, J c T) + √δ*(x*ℓ) := by
      rw [← g2]
      refine winMean_mono h0.le h1' fun T hT => ?_
      have h3 : ∑ c ∈ Finset.range m \ T, G c T =
          ∑ c ∈ Finset.range m \ T, (F (insert c T) - F T) :=
        Finset.sum_congr rfl fun c hc => by
          simp only [G, Finset.erase_eq_of_notMem (Finset.mem_sdiff.1 hc).2]
      rw [h3]
      have := (hw T hT).2.1
      linarith
    rw [winMean_affine, j2] at h2
    linarith
  have k3 : √δ*(4*gammaTwo*(θ*B) - x*ℓ) ≤ θ*A := by
    have h2 : winMean m θ (fun T =>
        √δ*(4*gammaTwo) * (∑ c ∈ T, J c T) + -(√δ*(x*ℓ))) ≤ θ*A := by
      rw [← g1]
      refine winMean_mono h0.le h1' fun T hT => ?_
      have h3 : ∑ c ∈ T, G c T = ∑ c ∈ T, (F T - F (T.erase c)) :=
        Finset.sum_congr rfl fun c hc => by simp only [G, Finset.insert_eq_of_mem hc]
      rw [h3]
      have := (hw T hT).2.2
      linarith
    rw [winMean_affine, j1] at h2
    linarith
  -- the factors θ and 1-θ cancel
  have hE : 0 ≤ √δ*(x*ℓ) := by positivity
  have inv {t : ℝ} (ht : θ₀ ≤ t) : √δ*(x*ℓ)/t ≤ √δ*(x*ℓ)*(1/θ₀) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_left hE hθ₀ ht
  have k4 : A ≤ √δ*(4*gammaTwo*B) + √δ*(x*ℓ)*(1/θ₀) := by
    have h2 : A - √δ*(4*gammaTwo*B) ≤ √δ*(x*ℓ)/(1-θ) := by
      rw [le_div_iff₀ h1]; linarith
    linarith [inv (show θ₀ ≤ 1-θ by linarith [hθ.2])]
  have k5 : √δ*(4*gammaTwo*B) - √δ*(x*ℓ)*(1/θ₀) ≤ A := by
    have h2 : √δ*(4*gammaTwo*B) - A ≤ √δ*(x*ℓ)/θ := by
      rw [le_div_iff₀ h0]; linarith
    linarith [inv hθ.1]
  have k6 : |2*gammaTwo*√δ*(2*B - ℓ*β)| ≤ 2*(√δ*(x*ℓ)) := by
    have hg := gammaTwo_pos
    have hg1 := gammaTwo_le
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 2*gammaTwo*√δ*|2*B - ℓ*β| ≤ 2*1*√δ*(x*ℓ) := by gcongr
      _ = _ := by ring
  have k7 : √δ*(x*ℓ)*(1/θ₀) + 2*(√δ*(x*ℓ)) ≤ ε*√δ*ℓ := by
    calc _ = x*(1/θ₀ + 2)*(√δ*ℓ) := by ring
      _ ≤ ε*(√δ*ℓ) := by gcongr
      _ = _ := by ring
  change |A - 2*gammaTwo*√δ*ℓ*β| ≤ ε*√δ*ℓ
  rw [abs_le] at k6 ⊢
  constructor <;> linarith [k6.1, k6.2]

/-! ### The integral -/

/-- The end on the left lies below all means. -/
theorem winMean_ends {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) {N : ℕ} (hN2 : Even N) (m : ℕ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    meanCost δ e (odds N ∅) (N*m) ≤ winMean m θ (fun T => meanCost δ e (odds N T) (N*m)) ∧
      winMean m θ (fun T => meanCost δ e (odds N T) (N*m)) ≤
        meanCost δ e (odds N (Finset.range m)) (N*m) := by
  have key {T T' : Finset ℕ} (h : T ⊆ T') :
      meanCost δ e (odds N T) (N*m) ≤ meanCost δ e (odds N T') (N*m) :=
    integral_mono (chain_integrable δ e hδ he _ _) (chain_integrable δ e hδ he _ _) fun g =>
      cost_mono hδ he (S := odds N T) (S' := odds N T') (fun k hk => ⟨hk.1, h hk.2⟩)
        (fun k hk => hk.1) (hN2.mul_right m) g
  constructor
  · conv_lhs => rw [← winMean_const m θ (meanCost δ e (odds N ∅) (N*m))]
    exact winMean_mono h0 h1 fun T _ => key (Finset.empty_subset T)
  · conv_rhs => rw [← winMean_const m θ (meanCost δ e (odds N (Finset.range m)) (N*m))]
    exact winMean_mono h0 h1 fun T hT => key hT

/-- **Proposition 4 for all small e**, from the two statements. -/
theorem local_law_small (hw : WindowSums) (hs : EndsSmall) : ∀ ε : ℝ, 0 < ε → ∃ e₀ : ℝ, 0 < e₀ ∧
    e₀ ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∃ (δ₀ : ℝ) (N : ℕ), 0 < δ₀ ∧ 0 < N ∧ Even N ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ᶠ m : ℕ in atTop,
      |dgap (1 / (2*δ)) - 2 * √(1/2) * gammaTwo *
        ∫ θ in (0:ℝ)..1, winMean m θ fun T => beta δ e (odds N T) (N*m)| ≤ ε := by
  intro ε hε
  let x := min 1 (ε/22)
  have hx : 0 < x := lt_min one_pos (by positivity)
  have hx1 : 22*x ≤ ε := by linarith [min_le_right 1 (ε/22)]
  obtain ⟨θ₀, e₀, hθ₀, hθ₁, hθx, he₀, he₀1, δ₁, L, hδ₁, -, hs⟩ := hs x hx
  obtain ⟨e₁, he₁, -, hw⟩ := slope_law_of hw θ₀ x hθ₀ hθ₁ hx
  refine ⟨min (min e₀ e₁) (x^2), by positivity,
    ((min_le_left _ _).trans (min_le_left _ _)).trans he₀1, fun e he hee => ?_⟩
  have hee₀ : e ≤ e₀ := hee.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he1 : e ≤ 1 := hee₀.trans he₀1
  have hse : √e ≤ x := Real.sqrt_le_iff.2 ⟨hx.le, hee.trans (min_le_right _ _)⟩
  obtain ⟨δ₀, N, hδ₀, hN, hN2, hw⟩ := hw e he
    (hee.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨min δ₀ δ₁, N, lt_min hδ₀ hδ₁, hN, hN2, fun δ hδ hδ' => ?_⟩
  have hNr : (0:ℝ) < N := Nat.cast_pos.2 hN
  have t1 : Tendsto (fun m : ℕ => δ * ((N*m : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hN)).const_mul_atTop hδ
  filter_upwards [hw δ hδ (hδ'.trans (min_le_left _ _)), dgap_cost hδ he he1 hx hN hN2,
    t1.eventually_ge_atTop L, eventually_gt_atTop 0] with m hw hd hL hm
  obtain ⟨s1, s2⟩ := hs e δ N m he hee₀ hδ (hδ'.trans (min_le_right _ _)) hN hN2 hL
  dsimp only at hw s1 s2
  have hmr : (0:ℝ) < m := Nat.cast_pos.2 hm
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have e0 : odds N ∅ = ∅ := by ext k; simp [odds]
  have m1 := (winMean_ends hδ he hN2 m hθ₀.le (by linarith)).1
  have m2 := (winMean_ends hδ he hN2 m (θ := 1-θ₀) (by linarith) (by linarith)).2
  set ℓ := δ * ((N*m : ℕ) : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by rw [hℓ]; push_cast; positivity
  let F (T : Finset ℕ) : ℝ := meanCost δ e (odds N T) (N*m)
  let b (T : Finset ℕ) : ℝ := beta δ e (odds N T) (N*m)
  let f' (θ : ℝ) : ℝ := ∑ c ∈ Finset.range m, winMean m θ fun T => F (insert c T) - F (T.erase c)
  let β (θ : ℝ) : ℝ := winMean m θ b
  have cb : Continuous β := winMean_continuous m b
  have cf : Continuous f' := continuous_finsetSum _ fun c _ => winMean_continuous m _
  have ib (u v : ℝ) : IntervalIntegrable β volume u v := cb.intervalIntegrable u v
  let a := 2*gammaTwo*√δ*ℓ
  have hg := gammaTwo_pos
  have hg1 := gammaTwo_le
  have ha : 0 < a := by positivity
  have haz : a ≤ 2*1*√δ*ℓ := by
    have h1 := mul_le_mul_of_nonneg_right hg1 (mul_nonneg hq.le hℓ0.le)
    simp only [a]; linarith
  -- the inner part
  have i1 : ∫ θ in θ₀..(1-θ₀), f' θ = winMean m (1-θ₀) F - winMean m θ₀ F :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => winMean_deriv m F θ)
      (cf.intervalIntegrable _ _)
  have i2 : |∫ θ in θ₀..(1-θ₀), (f' θ - a * β θ)| ≤ x*√δ*ℓ := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := x*√δ*ℓ)
      fun θ hθ => ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hθ
      exact hw θ ⟨hθ.1.le, hθ.2⟩
    · refine mul_le_of_le_one_right (by positivity) ?_
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) ((ib _ _).const_mul a),
    intervalIntegral.integral_const_mul, i1] at i2
  -- the ends
  have hβ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 0 ≤ β θ ∧ β θ ≤ 3 := by
    have h2 (T : Finset ℕ) : 0 ≤ b T ∧ b T ≤ 3 :=
      beta_bound hδ he he1 (S := odds N T) (fun k hk => hk.1) (N*m)
    have h3 := winMean_mono (m := m) h0 h1 fun T _ => (h2 T).1
    have h4 := winMean_mono (m := m) h0 h1 fun T _ => (h2 T).2
    rw [winMean_const] at h3 h4
    exact ⟨h3, h4⟩
  have i3 {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) :
      0 ≤ ∫ θ in u..v, β θ ∧ ∫ θ in u..v, β θ ≤ 3*(v-u) := by
    constructor
    · exact intervalIntegral.integral_nonneg huv fun θ hθ =>
        (hβ θ (h0.trans hθ.1) (hθ.2.trans h1)).1
    · refine (intervalIntegral.integral_mono_on huv (ib _ _)
        (intervalIntegrable_const (c := (3:ℝ))) fun θ hθ =>
          (hβ θ (h0.trans hθ.1) (hθ.2.trans h1)).2).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  obtain ⟨b1, b2⟩ := i3 le_rfl hθ₀.le (by linarith)
  obtain ⟨b3, b4⟩ := i3 (u := 1-θ₀) (v := 1) (by linarith) (by linarith) le_rfl
  have i4 : ∫ θ in (0:ℝ)..1, β θ = (∫ θ in (0:ℝ)..θ₀, β θ) + (∫ θ in θ₀..(1-θ₀), β θ) +
      ∫ θ in (1-θ₀)..1, β θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ib _ _) (ib _ _),
      intervalIntegral.integral_add_adjacent_intervals (ib _ _) (ib _ _)]
  let I := ∫ θ in (0:ℝ)..1, β θ
  let D := F (Finset.range m) - F ∅
  let z := √δ*ℓ
  have hz : 0 < z := by positivity
  have k1 : |D - a*I| ≤ 15*x*z := by
    have h1 : a*(∫ θ in (0:ℝ)..θ₀, β θ) ≤ 6*x*z := by
      calc a*(∫ θ in (0:ℝ)..θ₀, β θ) ≤ (2*1*√δ*ℓ)*(3*x) := by
            refine mul_le_mul haz (b2.trans (by linarith)) b1 (by positivity)
        _ = _ := by ring
    have h2 : a*(∫ θ in (1-θ₀)..1, β θ) ≤ 6*x*z := by
      calc a*(∫ θ in (1-θ₀)..1, β θ) ≤ (2*1*√δ*ℓ)*(3*x) := by
            refine mul_le_mul haz (b4.trans (by linarith)) b3 (by positivity)
        _ = _ := by ring
    have h3 := mul_nonneg ha.le b1
    have h4 := mul_nonneg ha.le b3
    have h5 : a*I = a*(∫ θ in (0:ℝ)..θ₀, β θ) + a*(∫ θ in θ₀..(1-θ₀), β θ) +
        a*(∫ θ in (1-θ₀)..1, β θ) := by
      change a*(∫ θ in (0:ℝ)..1, β θ) = _
      rw [i4]; ring
    have h6 : x*√δ*ℓ = x*z := by ring
    have h7 : 0 ≤ x*z := by positivity
    rw [h6] at i2 s1 s2
    change F ∅ ≤ winMean m θ₀ F at m1
    change winMean m (1-θ₀) F ≤ F (Finset.range m) at m2
    change winMean m θ₀ F - F ∅ ≤ x*z at s1
    change F (Finset.range m) - winMean m (1-θ₀) F ≤ x*z at s2
    rw [abs_le] at i2 ⊢
    change -(15*x*z) ≤ F (Finset.range m) - F ∅ - a*I ∧ F (Finset.range m) - F ∅ - a*I ≤ 15*x*z
    rw [h5]
    constructor <;> linarith [i2.1, i2.2]
  have k2 : |D/z - 2*gammaTwo*I| ≤ 15*x := by
    have h1 : D/z - 2*gammaTwo*I = (D - a*I)/z := by simp only [a, z]; field_simp
    rw [h1, abs_div, abs_of_pos hz, div_le_iff₀ hz]
    exact k1
  have hr : √(1/2:ℝ) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have k3 : |√(1/2)*(D/z) - 2*√(1/2)*gammaTwo*I| ≤ 15*x := by
    rw [show √(1/2)*(D/z) - 2*√(1/2)*gammaTwo*I = √(1/2)*(D/z - 2*gammaTwo*I) by ring, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans k2
  have k4 : |dgap (1/(2*δ)) - √(1/2)*(D/z)| ≤ 7*x := by
    have h1 : D = meanCost δ e (odds N (Finset.range m)) (N*m) - meanCost δ e ∅ (N*m) := by
      simp only [D, F, e0]
    rw [h1]
    exact hd.trans (by linarith)
  change |dgap (1/(2*δ)) - 2*√(1/2)*gammaTwo*I| ≤ ε
  rw [abs_le] at k3 k4 ⊢
  constructor <;> linarith [k3.1, k3.2, k4.1, k4.2]

/-- **Proposition 4** from the two statements, with one e. -/
theorem local_law_of (hw : WindowSums) (hs : EndsSmall) : LocalLaw := fun ε hε => by
  obtain ⟨e, he, he1, h⟩ := local_law_small hw hs ε hε
  obtain ⟨δ₀, N, h⟩ := h e he le_rfl
  exact ⟨e, δ₀, N, he, he1, h⟩

/-- **The law** from the two statements. -/
theorem phi_law_sums (hw : WindowSums) (hs : EndsSmall) :
    ∃ c : ℝ, 0 < c ∧ ScoreWeight.PhiLaw c :=
  phi_law_of (local_law_of hw hs) kinks_agree

end OracleCount.PhiFinite
