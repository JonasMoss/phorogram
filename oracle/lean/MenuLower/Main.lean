module

public import MenuLower.Integral

/-! # The lower bound for every menu

`menu_lower`: a menu is any finite set of allowed knots, chosen before the sample is seen. For large
l and then large n, no menu of at most l n^(1/3) knots has a risk below the free constant plus
c J^(3/2)/√l, up to an error ε/√l. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open SharpRisk GeneralPilot GridGeneral ScoreWeight

variable {f g : ℝ → ℝ}

/-- Mean least loss of a menu, times n^(2/3). -/
def menuRisk (f : ℝ → ℝ) (n : ℕ) (M : Finset ℝ) : ℝ :=
  (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (M ∪ {0,1}) ∂iidLaw (densLaw f) n

theorem menuRisk_nonneg (f : ℝ → ℝ) (n : ℕ) (M : Finset ℝ) : 0 ≤ menuRisk f n M :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => Real.iInf_nonneg fun _ =>
    histLoss_nonneg _ _ _)

/-- The priced block values are below the block values of any menu plus the price of its knots. -/
theorem price_le_menu (f : ℝ → ℝ) (T k n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (M : Finset ℝ) :
    ∑ J ∈ Finset.range (blocks T n), blockPrice f T k μ n J ≤
      ∑ J ∈ Finset.range (blocks T n), ∫ X, barBlock f X (blocks T n) (T*k) J
        (baseCells T k ∪ menuCells M (blocks T n) (T*k) J) ∂iidLaw (densLaw f) n +
        μ * M.card := by
  have h1 : (∑ J ∈ Finset.range (blocks T n), ((menuCells M (blocks T n) (T*k) J).card : ℝ)) ≤
      M.card := by exact_mod_cast menuCells_card M (blocks T n) (T*k)
  have h2 := mul_le_mul_of_nonneg_left h1 hμ
  rw [Finset.mul_sum] at h2
  refine le_trans ?_ (add_le_add le_rfl h2)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun J _ => Finset.inf'_le _
    (Finset.mem_powerset.2 (Finset.filter_subset _ _))

/-- The bound at a fixed price, with a factor close to one. -/
theorem priced_factor {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (H : ModelGain κ c) {f g : ℝ → ℝ}
    (hD : Dens f g) {τ ς ε₀ l : ℝ} (hτ : 0 < τ) (hς : 0 < ς) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1/3) :
    ∀ᶠ n : ℕ in atTop, ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 →
      (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      sharpC * (∫ x, freeF f g x ∂unitVol) + c * (∫ x, gainF κ τ f g x ∂unitVol) - τ^3*l - 23*ς ≤
        (1+3*ε₀) * menuRisk f n M := by
  obtain ⟨M₀, hM₀, hcomp⟩ := bar_compare_mean
  obtain ⟨q, hq0, hq⟩ := price_large hκ hc H hD hτ hς
  obtain ⟨δ, hδ, h⟩ := hcomp f g hD hς
  have hq' : (0:ℝ) < q := by exact_mod_cast hq0
  have hμ : 0 ≤ τ^3 := by positivity
  let ε := min ε₀ (1/q)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hε1 : ε ≤ 1/3 := (min_le_left _ _).trans hε₀1
  have hγ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ', e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2) (M := M₀) hγ hε hς
      (lt_min hδ (by positivity : (0:ℝ) < 3/q))
  have hTδ := hTδ'.trans (min_le_left _ _)
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hqT : q ≤ T := by
    have h1 := hTδ'.trans (min_le_right _ _)
    rw [div_le_div_iff₀ hT' hq'] at h1
    exact_mod_cast (by linarith : (q:ℝ) ≤ T)
  have hqk : q ≤ k := by
    have h1 : ε ≤ 1/q := min_le_right _ _
    rw [le_div_iff₀ hq'] at h1
    have h2 : ε*η*k ≤ ε*k := by
      have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le hη1) hk'.le
      linarith
    have h3 : ε*q ≤ ε*k := by linarith
    exact_mod_cast le_of_mul_le_mul_left h3 hε
  have hprice := hq T k hqT hqk
  have hsum : Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), blockPrice f T k (τ^3) n J) /
      (n:ℝ)^(1/3:ℝ)) atTop
        (𝓝 ((∫ x in (0:ℝ)..1, modelPrice T k (τ^3) |g x| (f x)) / T)) := by
    have h1 := (blocks_ratio T).mul (price_limit hD hT0 hk hμ)
    rw [one_div_mul_eq_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT0 hn).ne'
    field_simp
  have hlim := hsum.sub (errors_tendsto hT0 (8*T/(ε*η^2)) (√(M₀*T*k))
    ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k) (16*√M₀) (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : sharpC * (∫ x, freeF f g x ∂unitVol) + c * (∫ x, gainF κ τ f g x ∂unitVol) - 23*ς <
      (∫ x in (0:ℝ)..1, modelPrice T k (τ^3) |g x| (f x)) / T -
        (8*T/(ε*η^2) * (√(M₀*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T +
        16*√M₀ * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h2 : 8*T/(ε*η^2) * (√(M₀*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M₀*T*k) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, g x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, h T k ε η hT hTδ hk hε hε1 hη1 hkη,
    eventually_gt_atTop 0] with n h1 h2 hn M hM hcard
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT0 hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  have h2 := h2 M hM
  have h4 := price_le_menu f T k n hμ M
  have h5 : τ^3 * M.card ≤ τ^3 * (l * (n:ℝ)^(1/3:ℝ)) := mul_le_mul_of_nonneg_left hcard hμ
  have hR : (1+3*ε) * menuRisk f n M ≤ (1+3*ε₀) * menuRisk f n M := by
    refine mul_le_mul_of_nonneg_right ?_ (menuRisk_nonneg f n M)
    linarith [min_le_left ε₀ (1/(q:ℝ))]
  refine le_trans ?_ hR
  have h6 : sharpC * (∫ x, freeF f g x ∂unitVol) + c * (∫ x, gainF κ τ f g x ∂unitVol) - 23*ς ≤
      (1+3*ε) * menuRisk f n M + τ^3*l := by
    refine h1.le.trans ?_
    have e : (1+3*ε) * menuRisk f n M + τ^3*l = ((1+3*ε) * (n * ∫ X, knotLoss f X (M ∪ {0,1})
        ∂iidLaw (densLaw f) n) + τ^3 * (l * (n:ℝ)^(1/3:ℝ))) / (n:ℝ)^(1/3:ℝ) := by
      rw [menuRisk, scaled_eq hn]; field_simp
    rw [e, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    have h3 : (2*η*(∫ x in (0:ℝ)..1, g x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
          9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
    rw [h3]
    linarith
  linarith

/-- The bound at a fixed price. -/
theorem priced_lower {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (H : ModelGain κ c) {f g : ℝ → ℝ}
    (hD : Dens f g) {τ ς l : ℝ} (hτ : 0 < τ) (hς : 0 < ς) : ∀ᶠ n : ℕ in atTop, ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 →
      (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      sharpC * (∫ x, freeF f g x ∂unitVol) + c * (∫ x, gainF κ τ f g x ∂unitVol) - τ^3*l - ς ≤
        menuRisk f n M := by
  set Λ := sharpC * (∫ x, freeF f g x ∂unitVol) + c * (∫ x, gainF κ τ f g x ∂unitVol) - τ^3*l
  let e := min (1/3) (ς/(6*(|Λ|+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 6*(e*|Λ|) ≤ ς := by
    have h1 : e ≤ ς/(6*(|Λ|+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [priced_factor hκ hc H hD (l := l) hτ (div_pos hς (by norm_num : (0:ℝ) < 46)) he (min_le_left _ _)]
    with n h1 M hM hcard
  have h2 := h1 M hM hcard
  by_contra! h3
  have h4 : menuRisk f n M ≤ |Λ| := by linarith [le_abs_self Λ]
  have h5 := mul_le_mul_of_nonneg_left h4 he.le
  linarith

/-- The best choice of the price: τ = s/√l. -/
theorem exists_slope {c J ε : ℝ} (hc : 0 < c) (hJ : 0 ≤ J) (hε : 0 < ε) : ∃ s > 0, ∃ e > 0,
    2/3*c*√(c/3) * J^(3/2:ℝ) - ε/2 ≤ c*(s*(J-e)) - s^3 := by
  rcases hJ.eq_or_lt with rfl | hJ
  · let s := min 1 (ε/4)
    have hs : 0 < s := lt_min one_pos (by positivity)
    have hs1 : s ≤ 1 := min_le_left _ _
    refine ⟨s, hs, ε/(4*(c*s)), by positivity, ?_⟩
    have h1 : c*(s*(0 - ε/(4*(c*s)))) = -(ε/4) := by field_simp; ring
    have h2 : s^3 ≤ s := by nlinarith [mul_pos hs hs]
    have h3 : s ≤ ε/4 := min_le_right _ _
    rw [h1, Real.zero_rpow (by norm_num), mul_zero]
    linarith
  · have hs : 0 < √(c/3*J) := Real.sqrt_pos.2 (by positivity)
    refine ⟨√(c/3*J), hs, ε/(2*(c*√(c/3*J))), by positivity, le_of_eq ?_⟩
    have h1 : √(c/3*J)^3 = c/3*J*√(c/3*J) := by
      rw [pow_succ, Real.sq_sqrt (by positivity)]
    have h2 : J^(3/2:ℝ) = J*√J := by
      rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hJ, Real.rpow_one, Real.sqrt_eq_rpow]
    have h3 : c*(√(c/3*J)*(J - ε/(2*(c*√(c/3*J))))) = c*J*√(c/3*J) - ε/2 := by field_simp
    rw [h1, h2, h3, Real.sqrt_mul (by positivity)]
    ring

/-- The least loss over a menu is integrable, so its integral is a true mean. -/
theorem menu_integrable {f : ℝ → ℝ} (h : H1Density f) {n : ℕ} (hn : 0 < n) {M : Finset ℝ}
    (hM : (M : Set ℝ) ⊆ Icc 0 1) :
    Integrable (fun X => knotLoss f X (M ∪ {0,1})) (sampleLaw f n) := by
  have h1 := knot_int h.dens hn hM
  simpa only [h.law_ext, knotLoss_ext] using h1

/-- The lower bound for every menu with the best constant that a gain per price allows. -/
theorem ModelGain.menu {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (H : ModelGain κ c) {f : ℝ → ℝ}
    (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 →
      (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      freeConst f + (2/3*c*√(c/3) * (scoreJ f)^(3/2:ℝ) - ε)/√l ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n := by
  have hD := hf.dens
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  have eF : sharpC * (∫ x, freeF (ext f) g x ∂unitVol) = freeConst f := by
    rw [freeConst_eq]
    exact congrArg _ (integral_congr_ae ((GridGeneral.ext_ae f).mono fun x hx => by
      simp only [freeF, freeW, g, hx.1, hx.2]))
  have eJ : ∫ x, scoreWeight (ext f) g x ∂unitVol = scoreJ f := by
    rw [scoreJ_eq]
    exact integral_congr_ae ((GridGeneral.ext_ae f).mono fun x hx => by
      simp only [scoreWeight, scoreW, g, hx.1, hx.2])
  have hJ : 0 ≤ scoreJ f := by rw [← eJ]; exact integral_nonneg (score_nonneg hD)
  obtain ⟨s, hs, e, he, hse⟩ := exists_slope hc hJ hε
  have hlim : Tendsto (fun l : ℝ => s/√l) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with l hl
    exact div_pos hs (Real.sqrt_pos.2 hl)
  filter_upwards [hlim.eventually (gain_small hD hκ he), eventually_gt_atTop 0] with l h1 hl
  have hr : 0 < √l := Real.sqrt_pos.2 hl
  filter_upwards [priced_lower hκ hc H hD (l := l) (div_pos hs hr) (by positivity : 0 < ε/2/√l)] with n h2 M hM hcard
  have h3 := h2 M hM hcard
  rw [menuRisk, hf.law_ext] at h3
  simp only [knotLoss_ext] at h3
  refine le_trans ?_ h3
  rw [eF]
  rw [eJ] at h1
  have h5 := mul_le_mul_of_nonneg_left h1 hc.le
  have h6 : (s/√l)^3*l = s^3/√l := by
    rw [div_pow, pow_succ (√l), Real.sq_sqrt hl.le]; field_simp
  have h7 : (2/3*c*√(c/3) * (scoreJ f)^(3/2:ℝ) - ε)/√l ≤ (c*(s*(scoreJ f-e)) - s^3 - ε/2)/√l :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  have h8 : (c*(s*(scoreJ f-e)) - s^3 - ε/2)/√l =
      c*(s/√l*(scoreJ f-e)) - s^3/√l - ε/2/√l := by field_simp
  rw [h6]
  linarith

/-- **The lower bound for every menu.** A menu M is a finite set of allowed knots in [0,1]. It may
depend on f and n but not on the sample; 0 and 1 are always allowed. The loss is the least loss over
the histograms with knots in the menu. For large l, all large n and all menus of at most l n^(1/3)
knots, the mean loss times n^(2/3) is at least the constant of free knots plus
(c J^(3/2) - ε)/√l, where J = ∫ f^(1/3)|f'|^(2/3). The constant c does not depend on f. -/
theorem menu_lower : ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 →
      (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      freeConst f + (c * (scoreJ f)^(3/2:ℝ) - ε)/√l ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n := by
  obtain ⟨κ, hκ, c, hc, H⟩ := natural_price
  exact ⟨2/3*c*√(c/3), by positivity, fun f hf ε hε => ModelGain.menu hκ hc (H.model hκ) hf hε⟩

end OracleCount.MenuLower
