module

public import PhiFinite.SumsBelowMean
public import PhiFinite.SumsDefs
public import PhiFinite.WedgeShape
import Mathlib.Tactic

/-! # From below, refining one window

9.11 of `oracle/notes/phi-law-finite.md`, claim (3) of `window_sums`.

* `below_mean` is the sum of `refine_path` over the windows of T, and its mean.
* `sum_below_of` chooses the constants. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {δ e ρ s U Y h Tr y : ℝ} {S : Set ℕ} {a N M m c : ℕ} {T : Finset ℕ}

theorem firmLen_lenOf (g : ℕ → ℝ) : firmLen δ e ρ s U Y h S a N M g =
    lenOf s U {p | Firm δ e ρ Y h S a N M p.1 p.2} g := rfl

theorem firmLen_measurable (hδ : 0 < δ) (he : 0 < e) :
    Measurable (firmLen δ e ρ s U Y h S a N M) :=
  lenOf_measurable (firm_measurable hδ he ρ Y h S a N M) s U

/-- The mean of the windows that are firm without a mild knot. -/
theorem miss_mean (hδ : 0 < δ) (he : 0 < e) (hs : 0 ≤ s) (hsU : s ≤ U) (hT : T ⊆ Finset.range m)
    (hy : 0 ≤ y)
    (H : ∫⁻ g, ∑ c ∈ Finset.range m, volume {u | u ∈ Ioo s U ∧ Firm δ e ρ Y h S (c*N) N M u g ∧
      ¬ ∃ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j} ∂gaussLaw ≤ ENNReal.ofReal y) :
    (∀ c, Integrable ({g | ¬ HasMild δ e ρ Y S (c*N) N M g}.indicator
      (firmLen δ e ρ s U Y h S (c*N) N M)) gaussLaw) ∧
    ∑ c ∈ T, ∫ g, {g | ¬ HasMild δ e ρ Y S (c*N) N M g}.indicator
      (firmLen δ e ρ s U Y h S (c*N) N M) g ∂gaussLaw ≤ y := by
  have h0 (c : ℕ) (g : ℕ → ℝ) : 0 ≤ {g | ¬ HasMild δ e ρ Y S (c*N) N M g}.indicator
      (firmLen δ e ρ s U Y h S (c*N) N M) g := indicator_nonneg (fun _ _ => firmLen_nonneg) g
  have h1 (c : ℕ) : Integrable ({g | ¬ HasMild δ e ρ Y S (c*N) N M g}.indicator
      (firmLen δ e ρ s U Y h S (c*N) N M)) gaussLaw := by
    refine Integrable.indicator ?_ (hasMild_measurable δ e ρ Y S (c*N) N M).compl
    refine Integrable.of_bound (firmLen_measurable hδ he).aestronglyMeasurable U
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg firmLen_nonneg]; exact firmLen_le hsU hs
  refine ⟨h1, ?_⟩
  rw [← integral_finsetSum _ fun c _ => h1 c]
  refine (ENNReal.ofReal_le_ofReal_iff hy).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun c _ => h1 c)
    (ae_of_all _ fun g => Finset.sum_nonneg fun c _ => h0 c g)]
  refine (lintegral_mono fun g => ?_).trans H
  rw [ENNReal.ofReal_sum_of_nonneg fun c _ => h0 c g]
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) (Finset.sum_le_sum_of_subset hT)
  by_cases hg : g ∈ {g | ¬ HasMild δ e ρ Y S (c*N) N M g}
  · rw [indicator_of_mem hg, firmLen_lenOf, lenOf_ofReal]
    exact measure_mono fun u hu => ⟨hu.1, hu.2, hg⟩
  · rw [indicator_of_notMem hg, ENNReal.ofReal_zero]; exact zero_le

/-- **The means of `refine_path` over the windows of T.** The constants x₁, y, η, z, ε are small. -/
theorem below_mean {x₁ η z ε : ℝ} {J : ℕ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he : 0 < e)
    (he1 : e ≤ 1) (hρ : 0 < ρ) (hε : 0 ≤ ε) (hx : 0 < x₁) (hx1 : x₁ < 1) (hs : 0 < s) (hsU : s ≤ U)
    (hTr : 0 ≤ Tr) (hy : 0 ≤ y) (hη : 0 ≤ η) (hz : 0 ≤ z)
    (hN : 0 < N) (hN2 : Even N) (hNρ : δ*N < ρ) (hT : T ⊆ Finset.range m) (hl : 1 ≤ δ*(N*m : ℕ))
    (hG : ∀ c ∈ T, ∀ g i p j, Quiet δ Y (c*N) g →
      Mild δ ρ Y (chain δ e (odds N T) (N*m) g) (c*N) N g i p j →
      cost δ e (odds N (T.erase c)) (N*m) g + √δ * (2 * kink δ g i p j * gap (c*N) N g -
        √e * (δ * ((j:ℝ) - i)) - ε) ≤ cost δ e (odds N T) (N*m) g)
    (hK : ∀ c ∈ T, ∀ g, Quiet δ Y (c*N) g →
      LevelKnot δ e ρ s U Y h x₁ (odds N T) (c*N) N (N*m) g)
    (h3 : ∀ c ∈ T, ENNReal.ofReal (gammaTwo * J c - y*(N*δ)) ≤ ∫⁻ g, (∫⁻ u in Ioo s U,
      ENNReal.ofReal ({u | Firm δ e ρ Y h (odds N T) (c*N) N (N*m) u g}.indicator
        (fun _ => gap (c*N) N g) u)) ∂gaussLaw)
    (h4 : ∀ c ∈ T, ∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal
      ({u | Firm δ e ρ Y h (odds N T) (c*N) N (N*m) u g ∧ Tr < gap (c*N) N g}.indicator
        (fun _ => gap (c*N) N g) u)) ∂gaussLaw ≤ ENNReal.ofReal (x₁ * J c + y*(N*δ)))
    (hJ : ∀ c ∈ T, 0 ≤ J c)
    (h5 : ∀ c ∈ T, ∫ g, {g | ¬ Quiet δ Y (c*N) g}.indicator (gap (c*N) N) g ∂gaussLaw ≤ η*(N*δ))
    (h6 : ∫⁻ g, ∑ c ∈ Finset.range m, volume {u | u ∈ Ioo s U ∧
      Firm δ e ρ Y h (odds N T) (c*N) N (N*m) u g ∧
      ¬ ∃ i p j, Mild δ ρ Y (chain δ e (odds N T) (N*m) g) (c*N) N g i p j} ∂gaussLaw ≤
        ENNReal.ofReal (z * (δ*(N*m : ℕ)))) :
    4*√δ*(1-x₁)*(gammaTwo * ∑ c ∈ T, J c - y*(δ*(N*m : ℕ))) ≤
      ∑ c ∈ T, (meanCost δ e (odds N T) (N*m) - meanCost δ e (odds N (T.erase c)) (N*m)) +
        4*√δ*(U*η*(δ*(N*m : ℕ)) + Tr*z*(δ*(N*m : ℕ)) + (x₁ * ∑ c ∈ T, J c + y*(δ*(N*m : ℕ)))) +
        √δ*((√e + ε/ρ)*(2*(δ*(N*m : ℕ)))) := by
  have hU : 0 ≤ U := hs.le.trans hsU
  have hM2 : Even (N*m) := hN2.mul_right m
  have odd (T : Finset ℕ) : ∀ k ∈ odds N T, Odd k := fun k hk => hk.1
  -- the number of windows
  have card : ∑ _c ∈ T, (N*δ) ≤ δ*(N*m : ℕ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have k1 : (T.card:ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_card hT).trans (Finset.card_range m).le
    have : (T.card:ℝ)*(N*δ) ≤ m*(N*δ) := mul_le_mul_of_nonneg_right k1 (by positivity)
    push_cast; linarith
  have cards {r : ℝ} (hr : 0 ≤ r) : ∑ _c ∈ T, r*(N*δ) ≤ r*(δ*(N*m : ℕ)) := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left card hr
  -- the three means
  obtain ⟨m1, m2⟩ := miss_mean (δ := δ) (e := e) (ρ := ρ) (s := s) (U := U) (Y := Y) (h := h)
    (S := odds N T) (N := N) (M := N*m) hδ he hs.le hsU hT (by positivity) h6
  have F (c : ℕ) := lenOf_mean hs.le hsU (firm_measurable hδ he ρ Y h (odds N T) (c*N) N (N*m))
    (gap_integrable (c*N) hN) (gap_nonneg (c*N) N)
  have mL (c : ℕ) : MeasurableSet {p : ℝ × (ℕ → ℝ) |
      Firm δ e ρ Y h (odds N T) (c*N) N (N*m) p.1 p.2 ∧ Tr < gap (c*N) N p.2} :=
    (firm_measurable hδ he ρ Y h (odds N T) (c*N) N (N*m)).inter
      (measurableSet_lt measurable_const ((gap_measurable (c*N) N).comp measurable_snd))
  have L (c : ℕ) := lenOf_mean hs.le hsU (mL c) (gap_integrable (c*N) hN) (gap_nonneg (c*N) N)
  have Q (c : ℕ) := (gap_integrable (c*N) hN).indicator (quiet_measurable δ Y (c*N))
  let A (c : ℕ) (g : ℕ → ℝ) : ℝ :=
    firmLen δ e ρ s U Y h (odds N T) (c*N) N (N*m) g * gap (c*N) N g
  let D1 (c : ℕ) : (ℕ → ℝ) → ℝ := {g | ¬ Quiet δ Y (c*N) g}.indicator (gap (c*N) N)
  let D2 (c : ℕ) : (ℕ → ℝ) → ℝ := {g | ¬ HasMild δ e ρ Y (odds N T) (c*N) N (N*m) g}.indicator
    (firmLen δ e ρ s U Y h (odds N T) (c*N) N (N*m))
  let D3 (c : ℕ) (g : ℕ → ℝ) : ℝ := lenOf s U {p | Firm δ e ρ Y h (odds N T) (c*N) N (N*m) p.1 p.2 ∧
    Tr < gap (c*N) N p.2} g * gap (c*N) N g
  let D (c : ℕ) (g : ℕ → ℝ) : ℝ := U * D1 c g + Tr * D2 c g + D3 c g
  let G (c : ℕ) (g : ℕ → ℝ) : ℝ :=
    cost δ e (odds N T) (N*m) g - cost δ e (odds N (T.erase c)) (N*m) g
  have iA (c : ℕ) : Integrable (A c) gaussLaw := (F c).1
  have i12 (c : ℕ) : Integrable (fun g => U * D1 c g + Tr * D2 c g) gaussLaw :=
    ((Q c).const_mul U).add ((m1 c).const_mul Tr)
  have iD (c : ℕ) : Integrable (D c) gaussLaw := (i12 c).add (L c).1
  have iC (T : Finset ℕ) := (cost_integrable hδ hδ1 he he1 (odd T) hM2 hl).1
  have iG (c : ℕ) : Integrable (G c) gaussLaw := (iC T).sub (iC (T.erase c))
  have eD (c : ℕ) : ∫ g, D c g ∂gaussLaw =
      U * ∫ g, D1 c g ∂gaussLaw + Tr * ∫ g, D2 c g ∂gaussLaw + ∫ g, D3 c g ∂gaussLaw := by
    rw [integral_add (i12 c) (L c).1, integral_add ((Q c).const_mul U) ((m1 c).const_mul Tr),
      integral_const_mul, integral_const_mul]
  have eG (c : ℕ) : ∫ g, G c g ∂gaussLaw =
      meanCost δ e (odds N T) (N*m) - meanCost δ e (odds N (T.erase c)) (N*m) :=
    integral_sub (iC T) (iC (T.erase c))
  -- one path
  have path (g : ℕ → ℝ) : 2*√δ*(1-x₁)*(∑ c ∈ T, A c g + ∑ c ∈ T, A c (-g)) ≤
      ∑ c ∈ T, G c g + 2*√δ*(∑ c ∈ T, D c g + ∑ c ∈ T, D c (-g)) +
        √δ*((√e + ε/ρ)*(2*(δ*(N*m : ℕ)))) := by
    have k1 : ∀ c ∈ T, 2*√δ*(1-x₁)*(A c g + A c (-g)) ≤ G c g + 2*√δ*(D c g + D c (-g)) +
        √δ*((√e + ε/ρ)*winSpan δ e (odds N T) N (N*m) c g) := fun c hc => by
      have k2 := refine_path (δ := δ) (e := e) (ρ := ρ) (s := s) (U := U) (Y := Y) (h := h)
        (x := x₁) (ε := ε) (S := odds N T) (N := N) (M := N*m) (c := c) (G := G c)
        hδ hN hρ hε hx hx1 hs hNρ
        (fun g => sub_nonneg.2 (cost_mono hδ he (show odds N (T.erase c) ⊆ odds N T from
          fun k hk => ⟨hk.1, Finset.mem_of_mem_erase hk.2⟩) (odd T) hM2 g))
        (fun g => by simp only [G, cost_neg])
        (fun g i p j h1 h2 => by have := hG c hc g i p j h1 h2; simp only [G]; linarith)
        (hK c hc) g
      have k3 : 0 ≤ 2*√δ := by positivity
      have k4 (g : ℕ → ℝ) := lost_le (δ := δ) (e := e) (ρ := ρ) (s := s) (U := U) (Y := Y) (h := h)
        (S := odds N T) (a := c*N) (N := N) (M := N*m) hs.le hsU hTr g
      have k5 := mul_le_mul_of_nonneg_left (add_le_add (k4 g) (k4 (-g))) k3
      simp only [A, D, D1, D2, D3]
      linarith
    have k6 := Finset.sum_le_sum k1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at k6
    have k7 := winSpan_sum (δ := δ) (e := e) (S := odds N T) (N := N) (M := N*m) (g := g) hδ T
    have k8 : √δ*((√e + ε/ρ)*∑ c ∈ T, winSpan δ e (odds N T) N (N*m) c g) ≤
        √δ*((√e + ε/ρ)*(2*(δ*(N*m : ℕ)))) := by gcongr
    linarith
  have main := mean_of_sym (integrable_finsetSum T fun c _ => iA c)
    (integrable_finsetSum T fun c _ => iD c) (integrable_finsetSum T fun c _ => iG c)
    (p := 2*√δ*(1-x₁)) (q := 2*√δ) (r := √δ*((√e + ε/ρ)*(2*(δ*(N*m : ℕ)))))
    fun g => by simpa only [Finset.sum_apply] using path g
  rw [integral_finsetSum _ fun c _ => iA c, integral_finsetSum _ fun c _ => iD c,
    integral_finsetSum _ fun c _ => iG c] at main
  simp only [eD, eG] at main
  -- the bounds of the means
  have b1 : gammaTwo * ∑ c ∈ T, J c - y*(δ*(N*m : ℕ)) ≤ ∑ c ∈ T, ∫ g, A c g ∂gaussLaw := by
    have k1 : ∀ c ∈ T, gammaTwo * J c - y*(N*δ) ≤ ∫ g, A c g ∂gaussLaw := fun c hc => by
      have k2 := (h3 c hc).trans (F c).2.le
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun g => firmGap_nonneg)).1 k2
    have k2 := Finset.sum_le_sum k1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at k2
    linarith [cards hy]
  have b2 : ∑ c ∈ T, (U * ∫ g, D1 c g ∂gaussLaw + Tr * ∫ g, D2 c g ∂gaussLaw +
      ∫ g, D3 c g ∂gaussLaw) ≤ U*η*(δ*(N*m : ℕ)) + Tr*z*(δ*(N*m : ℕ)) +
        (x₁ * ∑ c ∈ T, J c + y*(δ*(N*m : ℕ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum h5).trans (cards hη)) hU
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left m2 hTr
    · have k1 : ∀ c ∈ T, ∫ g, D3 c g ∂gaussLaw ≤ x₁ * J c + y*(N*δ) := fun c hc => by
        have k2 := (L c).2.ge.trans (h4 c hc)
        exact (ENNReal.ofReal_le_ofReal_iff
          (add_nonneg (mul_nonneg hx.le (hJ c hc)) (by positivity))).1 k2
      have k2 := Finset.sum_le_sum k1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at k2
      linarith [cards hy]
  have hd : 0 ≤ √δ := Real.sqrt_nonneg δ
  have b3 := mul_le_mul_of_nonneg_left b1
    (show 0 ≤ 2*(2*√δ*(1-x₁)) by have : 0 ≤ 1 - x₁ := by linarith
                                 positivity)
  have b4 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2*(2*√δ) by positivity)
  linarith

theorem odds_refill (hc : c ∈ T) : odds N (T.erase c) ∪ win N c = odds N T := by
  ext k
  simp only [odds, win, mem_union, mem_ofPred_eq, Finset.mem_erase]
  constructor
  · rintro (⟨h1, -, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2 ▸ hc⟩
  · rintro ⟨h1, h2⟩
    by_cases h3 : k / N = c
    · exact .inr ⟨h1, h3⟩
    · exact .inl ⟨h1, h3, h2⟩

theorem kinkMean_nonneg (hsU : s ≤ U) : 0 ≤ levelKink δ e ρ Y s U N m c T :=
  intervalIntegral.integral_nonneg hsU fun _ _ => measureReal_nonneg

/-- **Claim (3) of `window_sums`**, from the upper half of claim (1) and `level_means`. The upper
half of (1) is used at x = 1 only, as a bound for the sum of all kinks. -/
theorem sum_below_of (hk : InOrder KinkUpper) (hm : LevelMeans) : InOrder SumBelow := by
  obtain ⟨c₁, hc₁, H1⟩ := hk
  refine ⟨min c₁ (1/64), by positivity, fun x e hx hx1 he hec he1 => ?_⟩
  have hx2 : x^2 ≤ 1 := pow_le_one₀ hx.le hx1
  have hx0 : 0 ≤ x^2 := sq_nonneg x
  have ec : e ≤ c₁*1^2 := by
    have k1 : min c₁ (1/64) * x^2 ≤ c₁ * x^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) hx0
    nlinarith
  have hse : √e ≤ x/8 := by
    have k1 : min c₁ (1/64) * x^2 ≤ 1/64 * x^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) hx0
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  obtain ⟨U₁, hU₁, H1⟩ := H1 1 e one_pos le_rfl he ec he1
  obtain ⟨Tr, hTr, H2⟩ := hm (x/64) (by positivity)
  refine ⟨U₁, hU₁, fun U hU => ?_⟩
  have hU0 : 0 < U := hU₁.trans_le hU
  obtain ⟨ρ₁, hρ₁, H1⟩ := H1 U hU
  obtain ⟨ρ₂, hρ₂, H3⟩ := firm_missing e U (x/(64*Tr)) he he1 hU0 (by positivity)
  refine ⟨min ρ₁ (min ρ₂ 1), by positivity, fun ρ hρ hρ' => ?_⟩
  simp only [le_min_iff] at hρ'
  obtain ⟨s₁, hs₁, H1⟩ := H1 ρ hρ hρ'.1
  obtain ⟨Y₂, hY₂, H3⟩ := H3 ρ hρ hρ'.2.1
  refine ⟨min s₁ (U/2), by positivity, fun s hs hs' => ?_⟩
  simp only [le_min_iff] at hs'
  have hsU : s < U := by linarith
  obtain ⟨Y₁, hY₁, H1⟩ := H1 s hs hs'.1
  refine ⟨max Y₁ Y₂, hY₁.trans (le_max_left _ _), fun Y hY => ?_⟩
  simp only [max_le_iff] at hY
  have hY1 : 1 ≤ Y := hY₁.trans hY.1
  obtain ⟨N₁, H1⟩ := H1 Y hY.1
  -- the height
  obtain ⟨h₁, hh₁, H3⟩ := H3 Y s hY.2 hs hsU
  obtain ⟨h₂, hh₂, H4⟩ := window_shape e ρ s U Y (x/64) he he1 hρ hρ'.2.2 hs hsU hY1
    (by positivity) (by linarith)
  obtain ⟨h, hh1, hh2⟩ : ∃ h, h₁ ≤ h ∧ h₂ ≤ h := ⟨max h₁ h₂, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, w, hK, hw, -, H4⟩ := H4 h hh2
  obtain ⟨N₂, H2⟩ := H2 e ρ s U Y h K w he he1 hs hsU hY1 (hh₁.trans hh1) hK hw (x/128)
    (by positivity)
  refine ⟨max N₁ N₂, fun N hN hN0 hN2 => ?_⟩
  simp only [max_le_iff] at hN
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN0
  obtain ⟨δ₁, d1, H1⟩ := H1 N hN.1 hN0 hN2
  obtain ⟨δ₂, d2, H2⟩ := H2 N hN.2 hN0 hN2
  obtain ⟨δ₃, d3, H3⟩ := H3 h N hh1 hN0 hN2
  obtain ⟨δ₄, d4, H4⟩ := H4 1 1 N one_pos one_pos hN0 hN2
  obtain ⟨δ₅, d5, H5⟩ := move_fine e ρ Y (ρ*x/32) N he he1 hρ (by linarith) (by positivity) hN0 hN2
  obtain ⟨δ₆, d6, H6⟩ := loud_gap Y (x/(64*U)) N (by linarith) (by positivity) hN0
  refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ (min δ₆ (min (1/8) (ρ/(2*N)))))))),
    by positivity, fun δ hδ hδ' => ?_⟩
  simp only [le_min_iff] at hδ'
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hδ'
  rw [le_div_iff₀ (by positivity)] at e8
  obtain ⟨L₁, H1⟩ := H1 δ hδ e1
  obtain ⟨L₃, H3⟩ := H3 δ hδ e3
  refine ⟨max L₁ (max L₃ 1), fun m hm T hT => ?_⟩
  simp only [max_le_iff] at hm
  have hM2 : Even (N*m) := hN2.mul_right m
  have odd : ∀ k ∈ odds N T, Odd k := fun k hk => hk.1
  have fits : ∀ c ∈ T, (c+1)*N ≤ N*m := fun c hc => by
    rw [mul_comm N m]; exact Nat.mul_le_mul_right N (Finset.mem_range.1 (hT hc))
  have M (c : ℕ) (hc : c ∈ T) := H2 δ (N*m) c (odds N T) hδ e2 hM2 (fits c hc) odd
    fun g hg => (H4 δ (N*m) c (odds N T) g hδ e4 hM2 (fits c hc) odd hg).1
  have main := below_mean (J := fun c => levelKink δ e ρ Y s U N m c T) (x₁ := x/64) (y := x/128)
    (η := x/(64*U)) (z := x/(64*Tr)) (ε := ρ*x/32) (Tr := Tr) (h := h) (T := T) (m := m) (Y := Y)
    hδ e7 he he1 hρ (by positivity) (by positivity) (by linarith) hs hsU.le hTr.le (by positivity)
    (by positivity) (by positivity) hN0 hN2 (by linarith) hT hm.2.2
    (fun c hc g i p j h1 h2 => by
      rw [← odds_refill hc] at h2 ⊢
      exact H5 δ (N*m) c (odds N (T.erase c)) g i p j hδ e5 hM2 (fits c hc)
        (fun k hk => ⟨hk.1, Finset.ne_of_mem_erase hk.2⟩) h1 h2)
    (fun c hc g hg => (H4 δ (N*m) c (odds N T) g hδ e4 hM2 (fits c hc) odd hg).2.1)
    (fun c hc => (M c hc).2.2.1) (fun c hc => (M c hc).2.2.2)
    (fun c _ => kinkMean_nonneg hsU.le) (fun c _ => H6 δ (c*N) hδ e6)
    (H3 m (odds N T) hm.2.1 odd)
  -- the sum of all kinks
  have kinks : ∑ c ∈ T, levelKink δ e ρ Y s U N m c T ≤ 2*(δ*(N*m : ℕ)) := by
    have k1 := H1 m hm.1 T hT
    unfold KinkUpper at k1
    have k2 := mul_le_mul_of_nonneg_right (beta_bound hδ he he1 odd (N*m)).2
      (show 0 ≤ δ*(N*m : ℕ) by positivity)
    have k3 := Finset.sum_le_sum_of_subset_of_nonneg hT
      fun c _ _ => kinkMean_nonneg (δ := δ) (e := e) (ρ := ρ) (Y := Y) (N := N) (m := m) (c := c)
        (T := T) hsU.le
    linarith
  have kinks0 : 0 ≤ ∑ c ∈ T, levelKink δ e ρ Y s U N m c T :=
    Finset.sum_nonneg fun c _ => kinkMean_nonneg hsU.le
  unfold SumBelow
  set J := ∑ c ∈ T, levelKink δ e ρ Y s U N m c T
  set ℓ := δ*(N*m : ℕ)
  have hl : 0 ≤ ℓ := by positivity
  have a1 : U*(x/(64*U)) = x/64 := by field_simp
  have a2 : Tr*(x/(64*Tr)) = x/64 := by field_simp
  have a3 : ρ*x/32/ρ = x/32 := by field_simp
  rw [a1, a2, a3] at main
  have a4 : x*(gammaTwo*J) ≤ x*(2*ℓ) := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left kinks0 gammaTwo_le).trans kinks) hx.le
  have a5 : x*J ≤ x*(2*ℓ) := mul_le_mul_of_nonneg_left kinks hx.le
  have a6 : √e*ℓ ≤ x/8*ℓ := mul_le_mul_of_nonneg_right hse hl
  have a7 : 0 ≤ x*x*ℓ := by positivity
  have a8 : 0 ≤ x*ℓ := by positivity
  have a9 : 4*gammaTwo*J - x*ℓ ≤ 4*(1-x/64)*(gammaTwo*J - x/128*ℓ) -
      4*(x/64*ℓ + x/64*ℓ + (x/64*J + x/128*ℓ)) - (√e + x/32)*(2*ℓ) := by linarith
  have := mul_le_mul_of_nonneg_left a9 (Real.sqrt_nonneg δ)
  linarith

end OracleCount.PhiFinite
