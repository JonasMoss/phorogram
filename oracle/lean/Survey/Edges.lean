import Survey.Curves

/-! # How many edges, and where

The statements of oracle/entries/oracle-loss.md about limited numbers of bins and about menus, which are
lists of edges fixed before the data. Both kinds of oracle have a curve ψ (`binCurve`, `menuCurve`), and
the loss is n^(-2/3) ∫ θ f ψ(r), where r is the number of edges per natural length. `Survey/Curves.lean`
has the definitions.

* `menu_curve`, `bin_curve`: what the two curves are, as limits for Brownian motion.
* `bins_needed`: about n^(1/3) bins are not enough, and more are.
* `bins_limit`, `menu_limit`, `best_menu`: the limits of the loss.
* `curves`, `bins_tail`, `menus_tail`: the two curves, and their ends r^(-5) and r^(-1/2).
* `best_density`: the best density of edges for a cost r^(-p).
* `few_edges`, `menu_order`: fewer than n^(1/3) edges, and many more. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace Survey
variable {f ρ : ℝ → ℝ}
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.EdgePlaces

/-! ## What the curves are -/

/-- **What φ is.** Let W be a Brownian motion. Cut [0,T) into bins with their edges at multiples of 1/r, where a bin of
length ℓ costs ℓ³/12 + (ΔW)²/ℓ. Choose the bins after seeing W. The least cost per unit of length has mean φ(r) in
the limit T → ∞. Here T = m/r. Without the grid the limit is C, see `constant`. -/
theorem menu_curve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m : ℕ => (∫ ω, ⨅ B : {B : Bins // Cuts 0 (m/r) B ∧ ∀ e ∈ B, ∃ i j : ℕ, e = (i/r, j/r)},
      ∑ e ∈ B.1, ((e.2 - e.1)^3 / 12 + (W e.2.toNNReal ω - W e.1.toNNReal ω)^2 / (e.2 - e.1)) ∂P) / (m/r))
      atTop (𝓝 (menuCurve r).toReal) := by
  rw [menuCurve, ite_eq_left hr, ENNReal.toReal_ofReal (GridGeneral.phi_nonneg hr)]
  refine (BrownianC.phi_tendsto h hr).congr fun m => ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => (iInf_class (fun _ => and_congr_left' cuts_iff) fun B =>
    ∑ e ∈ B, ((e.2 - e.1)^3 / 12 + (W e.2.toNNReal ω - W e.1.toNNReal ω)^2 / (e.2 - e.1))).symm)

/-- **What E is.** Let each bin cost s more in the model of `constant`, and let c(s) be the limit of the least mean
cost per unit of length. Then E(r) is the largest value of c(s) - r s over s ≥ 0. -/
theorem bin_curve : ∃ c : ℝ → ℝ,
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → ∀ s, 0 ≤ s →
      Tendsto (fun T : ℝ => (∫ ω, ⨅ B : {B : Bins // Cuts 0 T B}, ∑ e ∈ B.1,
        ((e.2 - e.1)^3 / 12 + (W e.2.toNNReal ω - W e.1.toNNReal ω)^2 / (e.2 - e.1) + s) ∂P) / T)
        atTop (𝓝 (c s))) ∧
    ∀ r, binCurve r = ⨆ s : {s : ℝ // 0 ≤ s}, ENNReal.ofReal (c s - r * s) := by
  refine ⟨Budget.priceP, fun Ω _ P W h s hs => ?_, fun r => rfl⟩
  refine (BrownianC.priceP_tendsto h hs).congr fun T => ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => (iInf_class (fun _ => cuts_iff) fun B =>
    ∑ e ∈ B, ((e.2 - e.1)^3 / 12 + (W e.2.toNNReal ω - W e.1.toNNReal ω)^2 / (e.2 - e.1) + s)).symm)

/-! ## The number of bins -/

/-- **How many bins are needed** (Theorem 2 of the entry). Histograms with at most K(n) bins come
within every factor 1 + δ of the oracle, with probability tending to one, if and only if
K(n)/n^(1/3) → ∞. -/
theorem bins_needed (hf : Density f) (hu : NotUniform f) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely f fun n X => ∃ B ∈ atMost (K n),
      loss f (hist X B) ≤ (1 + δ) * oracle f X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  rw [← Threshold.threshold_iff hf.h1 hu]
  simp only [likely_iff hf, oracle_eq, loss_hist, atMost, mem_ofPred_eq, isPartition_iff,
    and_assoc]

/-- **A limited number of bins** (Theorem 3). The best histogram with at most l n^(1/3) bins, chosen
after the data, has the mean loss n^(-2/3) `least f binCurve l`, and some sharing of the bins attains this least
value. -/
theorem bins_limit (hf : Density f) (hu : NotUniform f) {l : ℝ} (hl : 0 < l) :
    HasRisk f (fun n => best (atMost ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊) f) (least f binCurve l).toReal ∧
    least f binCurve l ≠ ⊤ ∧
    ∃ ρ, EdgeDensity ρ ∧ total f binCurve (perLength f ρ l) = least f binCurve l := by
  obtain ⟨h1, h2⟩ := least_bins hf hl
  have h3 := (limit_pos hf hu).trans_le (budget_nonneg hf hl)
  refine ⟨?_, h1 ▸ ENNReal.ofReal_ne_top, h2⟩
  rw [h1, ENNReal.toReal_ofReal h3.le]
  refine .of_pos h3 ?_
  simp only [samples_eq, best_atMost]
  exact (Budget.budget_tendsto hf.h1 hl).1

/-! ## Menus -/

/-- **A menu with a given density of edges** (Theorem 5). Let ρ be bounded below by a positive number
and let G(n)/n^(1/3) → l. The best histogram on the menu of G(n) cells with density ρ has the mean loss
n^(-2/3) ∫ θ f φ(l ρ/θ). With ρ = 1 this is the regular grid. -/
theorem menu_limit (hf : Density f) (hu : NotUniform f) (hρ : EdgeDensity ρ) {c l : ℝ} (hc : 0 < c)
    (hlow : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), c ≤ ρ x) (hl : 0 < l) {G : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    HasRisk f (fun n => best (edgesIn (menu ρ (G n))) f)
        (total f menuCurve (perLength f ρ l)).toReal ∧
      total f menuCurve (perLength f ρ l) ≠ ⊤ := by
  have hP := hρ.placement hlow
  have h1 := (limit_pos hf hu).trans_le (placed_risk hf hu hc hl hP).1
  rw [total_placed hf hc hl hP, ENNReal.toReal_ofReal h1.le]
  refine ⟨.of_pos h1 ?_, ENNReal.ofReal_ne_top⟩
  simp only [samples_eq, best_edges]
  exact GridGeneral.placed_critical_risk hf.h1 hc hl hP hG

/-- **The best density of a menu.** For each l > 0 exactly one density of edges has the least total
loss, up to sets of measure zero. -/
theorem best_menu (hf : Density f) (hu : NotUniform f) {l : ℝ} (hl : 0 < l) :
    least f menuCurve l ≠ ⊤ ∧ ∃ ρ, EdgeDensity ρ ∧
      total f menuCurve (perLength f ρ l) = least f menuCurve l ∧
      ∀ σ, EdgeDensity σ → total f menuCurve (perLength f σ l) = least f menuCurve l →
        σ =ᵐ[volume.restrict (Icc (0:ℝ) 1)] ρ := by
  obtain ⟨μ, -, hA, hfin, h⟩ := GridGeneral.exists_best_place hf.h1
    (fun _ hr => GridGeneral.sharpC_lt_phi hr) (notUniform_iff.mp hu) hl
  set ρ := GridGeneral.bestPlace f (deriv f) μ l
  have he : total f menuCurve (perLength f ρ l) = least f menuCurve l := by
    refine le_antisymm (le_iInf fun σ => ?_)
      (iInf_le (fun ρ : {ρ // EdgeDensity ρ} => total f menuCurve (perLength f ρ l))
        ⟨ρ, edgeDensity_iff.mpr hA⟩)
    rw [total_menu hf, total_menu hf]
    exact (h σ.1 (edgeDensity_iff.mp σ.2)).1
  refine ⟨?_, ρ, edgeDensity_iff.mpr hA, he, fun σ hσ h1 => ?_⟩
  · rw [← he, total_menu hf]; exact hfin
  · rw [unit_eq]
    refine (h σ (edgeDensity_iff.mp hσ)).2 ?_
    rw [← total_menu hf, ← total_menu hf, h1, he]

/-- **Where the edges go.** Suppose a natural length with r edges costs r^(-p). Then no density of
l n^(1/3) edges has a smaller total loss than l^(-p) I_p^(1+p). If I_p is finite, exactly one density
attains this, up to sets of measure zero: θ f^(1/(1+p)) / I_p. -/
theorem best_density (hf : Density f) (hu : NotUniform f) {p l : ℝ} (hp : 0 < p) (hl : 0 < l) :
    least f (fun r => ENNReal.ofReal r^(-p)) l = ENNReal.ofReal (l^(-p)) * powerSum f p^(1+p) ∧
    (powerSum f p ≠ ⊤ → ∀ ρ, EdgeDensity ρ →
      (total f (fun r => ENNReal.ofReal r^(-p)) (perLength f ρ l) =
          ENNReal.ofReal (l^(-p)) * powerSum f p^(1+p) ↔
        ρ =ᵐ[volume.restrict (Icc (0:ℝ) 1)]
          fun x => natural f x * f x^(1/(1+p)) / (powerSum f p).toReal)) := by
  have low (ρ : ℝ → ℝ) (hρ : EdgeDensity ρ) := edges_lower hf.h1 hp hl (edgeDensity_iff.mp hρ)
  have he (ρ : ℝ → ℝ) : total f (fun r => ENNReal.ofReal r^(-p)) (perLength f ρ l) =
      powerLoss f p l ρ := by
    rw [total, unit_eq]; simp only [perLength, natural_eq]; rfl
  have hW : (fun x => edgeW f p x / (edgeInt f p).toReal) =ᵐ[unitVol]
      fun x => theta f x * f x^(1/(1+p)) / (edgeInt f p).toReal :=
    (edgeW_eq hf.h1 p).mono fun x hx => by dsimp only; rw [hx]
  simp only [powerSum_eq hf, he, least, unit_eq, natural_eq]
  refine ⟨le_antisymm ?_ (le_iInf fun ρ => low ρ.1 ρ.2), fun hI ρ hρ => ?_⟩
  · by_cases hI : edgeInt f p = ⊤
    · rw [hI, ENNReal.top_rpow_of_pos (by linarith),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hl _)).ne']
      exact le_top
    · obtain ⟨h1, h2, -⟩ := EdgePlaces.best_edges hf.h1 (notUniform_iff.mp hu) hp hl hI
      exact (iInf_le (fun ρ : {ρ // EdgeDensity ρ} => powerLoss f p l ρ)
        ⟨_, edgeDensity_iff.mpr h1⟩).trans h2.le
  · obtain ⟨-, h2, h3⟩ := EdgePlaces.best_edges hf.h1 (notUniform_iff.mp hu) hp hl hI
    refine ⟨fun h => (h3 ρ (edgeDensity_iff.mp hρ) h).trans hW, fun h => ?_⟩
    rw [← h2, powerLoss, powerLoss]
    exact lintegral_congr_ae ((h.trans hW.symm).mono fun x hx => by dsimp only; rw [hx])

/-- **Limited bins, the end of the curve** (Theorem 4). With r freely placed bins per natural length the
excess over the oracle is of order r^(-5). -/
theorem bins_tail : ∃ c : ℝ, 0 < c ∧ Tail binCurve 5 c := by
  obtain ⟨c, hc, hP, h⟩ := SmallClaims.curve_end
  refine ⟨5^5/6^6 * c^6, by positivity, ?_, fun {f} hf hu hQ => ?_⟩
  · exact_mod_cast h
  · rw [powerSum_eq hf, edgeInt_five hf.h1] at hQ ⊢
    have h1 := PriceLimit.few_limit hP hf.h1 hu hQ
    have h2 : (1:ℝ) + 5 = (6:ℕ) := by norm_num
    have h3 : (5:ℝ) = (5:ℕ) := by norm_num
    rw [h2, Real.rpow_natCast]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    rw [(least_bins hf hl).1, ENNReal.toReal_ofReal
      ((limit_pos hf hu).le.trans (budget_nonneg hf hl)), h3, Real.rpow_natCast]
    rfl

/-- **Menus, the end of the curve** (Theorem 7). With r allowed edges per natural length the excess is
of order r^(-1/2) only. The lower bound also holds for every set of allowed edges, however uneven. -/
theorem menus_tail : ∃ c : ℝ, 0 < c ∧ Tail menuCurve (1/2) c ∧
    ∀ {f : ℝ → ℝ}, Density f → ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ K : ℕ, (K:ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → ∀ M ∈ menus K,
        C * J f + (c * (powerSum f (1/2)).toReal^(3/2:ℝ) - ε) / √l ≤
          (n:ℝ)^(2/3:ℝ) * ∫ X, best (edgesIn M) f X ∂samples f n := by
  refine ⟨PhiFinite.lawC, PhiFinite.lawC_pos, ⟨?_, fun {f} hf hu _ => ?_⟩,
    fun {f} hf ε hε => ?_⟩
  · refine PhiFinite.phi_limit.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [menuCurve, ite_eq_left hr, ENNReal.toReal_ofReal
      (sharpC_pos.le.trans (GridGeneral.sharpC_lt_phi hr).le), Real.sqrt_eq_rpow]
    rfl
  · rw [powerSum_half hf, show (1:ℝ) + 1/2 = 3/2 by norm_num]
    simp only [← Real.sqrt_eq_rpow]
    obtain ⟨hP, hA⟩ := PhiFinite.menu_score_attains hf.h1 (notUniform_iff.mp hu)
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [PhiFinite.menu_score_lower hf.h1 (notUniform_iff.mp hu)
        (half_pos (sub_pos.mpr hb)), eventually_gt_atTop 1] with l h1 hl
      have hl0 : 0 < l := one_pos.trans hl
      have h2 : _ ≤ least f menuCurve l := le_iInf fun ρ : {ρ // EdgeDensity ρ} => by
        rw [total_menu hf]; exact h1 ρ.1 (edgeDensity_iff.mp ρ.2)
      have h3 := (ENNReal.ofReal_le_iff_le_toReal (best_menu hf hu hl0).1).mp h2
      have hs := Real.sqrt_pos.mpr hl0
      have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_right h3 (C * J f)) hs.le
      have h5 : √l * (ScoreWeight.freeConst f + (PhiFinite.lawC * ScoreWeight.scoreJ f^(3/2:ℝ) -
          (PhiFinite.lawC * ScoreWeight.scoreJ f^(3/2:ℝ) - b)/2)/√l - C * J f) =
          PhiFinite.lawC * ScoreWeight.scoreJ f^(3/2:ℝ) -
          (PhiFinite.lawC * ScoreWeight.scoreJ f^(3/2:ℝ) - b)/2 := by
        change √l * (C * J f + _ - C * J f) = _
        field_simp
        ring
      linarith
    · filter_upwards [hA.eventually_lt_const hb, eventually_gt_atTop 1] with l h1 hl
      have hl0 : 0 < l := one_pos.trans hl
      have h2 := placed_risk hf hu (one_div_pos.mpr (Real.sqrt_pos.mpr hl0)) hl0 (hP l hl)
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Real.sqrt_nonneg _)) h1
      exact ENNReal.toReal_le_of_le_ofReal ((limit_pos hf hu).le.trans h2.1) h2.2
  · filter_upwards [MenuSharp.menu_sharp hf.h1 hε] with l hl
    filter_upwards [hl] with n hn K hK M ⟨h1, h2, h3, h4⟩
    obtain ⟨h5, h6, h7⟩ := inner_edges ⟨h1, h2, h3, h4⟩
    have h8 := hn _ h6 ((Nat.cast_le.mpr h7).trans hK)
    rw [powerSum_half hf, samples_eq]
    simp only [best_edges]
    rwa [h5] at h8

/-- **The two curves.** Both are at least C and at most r + 1/(12 r²), the cost of r equal bins that are
fixed before the data. The curve of the bins never grows with r, and is at least 1/(12 r²). The curve of
the menus falls when the number of edges is doubled, and never reaches C. -/
theorem curves {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (max C (1/(12*r^2))) ≤ binCurve r ∧
    binCurve r ≤ ENNReal.ofReal (r + 1/(12*r^2)) ∧ (∀ r' ≥ r, binCurve r' ≤ binCurve r) ∧
    ENNReal.ofReal C < menuCurve r ∧ menuCurve r ≤ ENNReal.ofReal (r + 1/(12*r^2)) ∧
    menuCurve (2*r) < menuCurve r := by
  have h2 : (0:ℝ) < 2*r := by positivity
  have h3 := GridGeneral.sharpC_lt_phi hr
  refine ⟨?_, (SmallClaims.curve_bounds hr).2, fun r' h => binCurve_anti h, ?_, ?_, ?_⟩
  · rw [ENNReal.ofReal_max]
    exact max_le (binCurve_ge r) (SmallClaims.curve_bounds hr).1
  · rw [menuCurve, ite_eq_left hr]
    exact (ENNReal.ofReal_lt_ofReal_iff (sharpC_pos.trans h3)).mpr h3
  · rw [menuCurve, ite_eq_left hr]
    exact ENNReal.ofReal_le_ofReal (GridGeneral.phi_le hr)
  · rw [menuCurve, menuCurve, ite_eq_left hr, ite_eq_left h2]
    exact (ENNReal.ofReal_lt_ofReal_iff (sharpC_pos.trans h3)).mpr (GridGeneral.phi_double hr)

/-! ## Few edges, and very many -/

/-- **With few edges hindsight does not help.** Let K → ∞ and K/n^(1/3) → 0. The best histogram with at
most K bins chosen after the data, and the best menu of K cells fixed before the data, have the same
mean loss (∫ |f'|^(2/3))³ / (12 K²), to first order. -/
theorem few_edges (hf : Density f) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (K n:ℝ)^2 * ∫ X, best (atMost (K n)) f X ∂samples f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12)) ∧
    Tendsto (fun n : ℕ => (K n:ℝ)^2 * ⨅ M : menus (K n),
        ∫ X, best (edgesIn (M : Finset ℝ)) f X ∂samples f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12)) := by
  simp only [samples_eq, best_atMost, best_edges]
  obtain ⟨h1, h2⟩ := FewKnots.few_knots hf.h1 hK hs
  refine ⟨h1, h2.congr fun n => ?_⟩
  congr 1
  exact iInf_menus fun S => ∫ X, knotLoss f X S ∂sampleLaw f n

/-- **With many edges the excess has an exact order.** Let G ≥ n^(1/3). No menu of G cells comes closer
to the oracle than c min(1/√(nG), 1/G), and the regular grid comes as close, up to a constant. -/
theorem menu_order (hf : Density f) (hu : NotUniform f) : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (∀ M ∈ menus G, c * min (1/√(n*G)) (1/G) ≤
        ∫ X, best (edgesIn M) f X ∂samples f n - ∫ X, oracle f X ∂samples f n) ∧
      ∫ X, best (edgesIn {x | ∃ i ≤ G, x = (i:ℝ)/G}) f X ∂samples f n -
        ∫ X, oracle f X ∂samples f n ≤ c' * min (1/√(n*G)) (1/G) := by
  obtain ⟨c, hc, h1⟩ := MenuOrder.menu_excess hf.h1 (notUniform_iff.mp hu)
  obtain ⟨_, c', _, hc', h2⟩ := MenuOrder.grid_order hf.h1 (notUniform_iff.mp hu)
  refine ⟨c, c', hc, hc', ?_⟩
  filter_upwards [h1, h2] with n h1 h2 G hG
  simp only [samples_eq, oracle_eq, best_edges]
  constructor
  · intro M hM
    obtain ⟨h3, h4, h5⟩ := inner_edges hM
    have h6 := h1 G hG _ h4 h5
    rwa [h3] at h6
  · have h3 (X : Fin n → ℝ) : knotLoss f X {x | ∃ i ≤ G, x = (i:ℝ)/G} = gridLoss f X G :=
      iInf_class (fun _ => mem_gridPartitions.symm) _
    simp only [h3]
    exact (h2 G hG).2

end Survey
