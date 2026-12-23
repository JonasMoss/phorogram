module

public import FewKnots.Steps
public import FewKnots.Menu
public import FewKnots.Loss
public import FewKnots.Optimum
public import SharpCount.Basic

/-! # Few knots: fixing them in advance costs nothing

Let K → ∞ and K = o(n^{1/3}), and I = ∫ |f'|^(2/3).

* `few_free`: with at most K bins chosen after seeing the sample, K² E min ‖H - f‖² → I³/12.
* `few_menu`: with K cells placed by a density r ≥ c > 0, the limit is ∫ (f'/r)²/12.
* `few_knots`: the best K cells fixed in advance have the same limit I³/12 as the free ones.
* `few_placements`: I³/12 is the infimum of the limits over the densities r.
* `few_whp`: the limit of the loss with free knots holds in probability. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FewKnots
open GeneralPilot SharpRisk GridGeneral Budget
variable {f : ℝ → ℝ} {K : ℕ → ℕ}

/-! ### The count errors are small -/

theorem noise_small (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) (A : ℝ) :
    Tendsto (fun n : ℕ => (K n:ℝ)^2 * (A * K n / n)) atTop (𝓝 0) := by
  have h1 := (hs.pow 3).const_mul A
  rw [zero_pow three_ne_zero, mul_zero] at h1
  refine h1.congr fun n => ?_
  have h2 : ((n:ℝ)^(1/3:ℝ))^3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  rw [div_pow, h2]; ring

/-- The points of the menus placed by r. -/
theorem exists_points {r : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hr : Placement r c) :
    ∃ p : ℕ → ℕ → ℝ, ∀ K, 0 < K → PlacedBy r (p K) K ∧ placed r K = meshSet (p K) K := by
  have h1 (K : ℕ) : ∃ p : ℕ → ℝ, 0 < K → PlacedBy r p K ∧ placed r K = meshSet p K := by
    by_cases hK : 0 < K
    · obtain ⟨p, h2, h3, h4⟩ := hr.exists_mesh hc hK
      exact ⟨p, fun _ => ⟨⟨h2, h3⟩, h4⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hK⟩
  choose p hp using h1
  exact ⟨p, hp⟩

/-! ### Fixed menus -/

/-- **A menu placed by r.** -/
theorem few_menu (h : H1Density f) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    {r : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hr : GridGeneral.Placement r c) :
    Tendsto (fun n : ℕ => (K n:ℝ)^2 *
      ∫ X, SharpRisk.knotLoss f X (GridGeneral.placed r (K n)) ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, (deriv f x)^2 / (r x)^2) / 12)) := by
  obtain ⟨p, hp⟩ := exists_points hc hr
  obtain ⟨A, -, hA⟩ := menu_mean h
  have h1 := (menu_bias_limit h hc hr fun K hK => (hp K hK).1).comp hK
  have h2 := h1.add (noise_small hs A)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
    filter_upwards [hK.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h3 hn
  · rw [(hp _ h3).2]
    exact mul_le_mul_of_nonneg_left (hA n (K n) _ hn (hp _ h3).1.1).1 (sq_nonneg _)
  · rw [(hp _ h3).2]
    simp only [Function.comp]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hA n (K n) _ hn (hp _ h3).1.1).2 (sq_nonneg _)

/-! ### Free knots -/

/-- For every sample the loss with K bins is at least the least squared bias. -/
theorem budget_ge (h : H1Density f) (hK : Tendsto K atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      ((slopeI f)^3/12 - ε) / (K n:ℝ)^2 ≤ budgetLoss f X (K n) := by
  filter_upwards [hK.eventually (best_steps_lower h hε), hK.eventually_gt_atTop 0] with n h1 h2 X
  have := budget_nonempty h2
  exact le_ciInf fun B => (h1 B.1 B.2.1 B.2.2).trans (stepBias_le h X B.2.1)

/-- A quantity between the least bias and the loss of every fixed menu has the limit I³/12. -/
theorem limit_between (h : H1Density f) (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {u : ℕ → ℝ}
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ((slopeI f)^3/12 - ε) / (K n:ℝ)^2 ≤ u n)
    (hup : ∀ᶠ n in atTop, ∀ p, Mesh p (K n) →
      u n ≤ ∫ X, knotLoss f X (meshSet p (K n)) ∂sampleLaw f n) :
    Tendsto (fun n => (K n:ℝ)^2 * u n) atTop (𝓝 ((slopeI f)^3/12)) := by
  have hK0 := hK.eventually_gt_atTop 0
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hlow _ (half_pos (sub_pos.2 ha)), hK0] with n h1 h2
    have h3 : (0:ℝ) < (K n:ℝ)^2 := by have : (0:ℝ) < K n := by exact_mod_cast h2
                                      positivity
    have := (div_le_iff₀' h3).1 h1
    linarith
  · obtain ⟨c, hc, r, hr, h1⟩ := best_density_near h (ε := 6*(a - (slopeI f)^3/12)) (by linarith)
    obtain ⟨p, hp⟩ := exists_points hc hr
    have h2 := (few_menu h hK hs hc hr).eventually (gt_mem_nhds (show _ < a by linarith))
    filter_upwards [h2, hup, hK0] with n h3 h4 h5
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h4 _ (hp _ h5).1.1) (sq_nonneg _)) ?_
    rwa [← (hp _ h5).2]

/-- **Few knots chosen from the sample.** Only the bias of the best step function remains. -/
theorem few_free (h : H1Density f) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (K n:ℝ)^2 * ∫ X, budgetLoss f X (K n) ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12)) := by
  obtain ⟨p, hp⟩ := exists_points one_pos uniform_placement
  refine limit_between h hK hs (fun ε hε => ?_) ?_
  · filter_upwards [budget_ge h hK hε, hK.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with n h1 h2 hn
    have := sampleLaw_prob h n
    have h3 := integral_mono (integrable_const _) (budget_integrable h hn (hp _ h2).1.1) h1
    rwa [integral_const, probReal_univ, one_smul] at h3
  · filter_upwards [eventually_gt_atTop 0] with n hn q hq
    exact integral_mono (budget_integrable h hn hq) (menu_integrable h hn hq) fun X =>
      budget_le_menu f X hq

/-- The best K cells fixed in advance. -/
theorem few_fixed (h : H1Density f) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (K n:ℝ)^2 * menuLoss f n (K n)) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12)) := by
  obtain ⟨p, hp⟩ := exists_points one_pos uniform_placement
  refine limit_between h hK hs (fun ε hε => ?_) ?_
  · filter_upwards [budget_ge h hK hε, hK.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with n h1 h2 hn
    have := sampleLaw_prob h n
    have : Nonempty {q : ℕ → ℝ // Mesh q (K n)} := ⟨⟨_, (hp _ h2).1.1⟩⟩
    refine le_ciInf fun q => ?_
    have h3 := integral_mono (integrable_const _) (menu_integrable h hn q.2) fun X =>
      (h1 X).trans (budget_le_menu f X q.2)
    rwa [integral_const, probReal_univ, one_smul] at h3
  · refine Eventually.of_forall fun n q hq => ?_
    refine ciInf_le (f := fun q : {q : ℕ → ℝ // Mesh q (K n)} =>
      ∫ X, knotLoss f X (meshSet q.1 (K n)) ∂sampleLaw f n) ⟨0, ?_⟩ ⟨q, hq⟩
    rintro _ ⟨q, rfl⟩
    exact integral_nonneg fun X => Real.iInf_nonneg fun C => histLoss_nonneg f X C.1

/-- **With few knots it costs nothing to fix them in advance.** Let K → ∞ and K = o(n^{1/3}). The
least loss with at most K bins chosen from the sample, and the least mean loss over all menus of
K cells fixed before the sample, have the same limit I³/12 after scaling by K². -/
theorem few_knots (h : H1Density f) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (K n:ℝ)^2 * ∫ X, budgetLoss f X (K n) ∂sampleLaw f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12)) ∧
    Tendsto (fun n : ℕ => (K n:ℝ)^2 * ⨅ p : {p : ℕ → ℝ // Mesh p (K n)},
      ∫ X, knotLoss f X (meshSet p.1 (K n)) ∂sampleLaw f n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12)) :=
  ⟨few_free h hK hs, few_fixed h hK hs⟩

/-- **Densities of knots.** The limit for free knots is the infimum of the limits for menus with a
density r ≥ c > 0. -/
theorem few_placements (h : H1Density f) :
    IsGLB {v | ∃ c > 0, ∃ r, Placement r c ∧ v = (∫ x in (0:ℝ)..1, (deriv f x)^2 / (r x)^2) / 12}
      ((∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12) := by
  refine ⟨?_, fun v hv => le_of_forall_pos_le_add fun ε hε => ?_⟩
  · rintro _ ⟨c, hc, r, hr, rfl⟩
    exact div_le_div_of_nonneg_right (best_density_lower h hc hr) (by norm_num)
  · obtain ⟨c, hc, r, hr, h1⟩ := best_density_near h (ε := 12*ε) (by positivity)
    have h2 := hv ⟨c, hc, r, hr, rfl⟩
    change v ≤ (slopeI f)^3/12 + ε
    linarith

/-- **In probability.** The scaled least loss with at most K bins is close to I³/12, outside events
of small probability. The lower bound holds for every sample. -/
theorem few_whp (h : H1Density f) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hs : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    SharpCount.WHP f fun n X => |(K n:ℝ)^2 * budgetLoss f X (K n) -
      (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12| ≤ ε := by
  intro δ hδ
  set L := (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / 12
  obtain ⟨p, hp⟩ := exists_points one_pos uniform_placement
  let η := min ε (δ*ε/2)
  have hη : 0 < η := by positivity
  filter_upwards [budget_ge h hK hη, (few_free h hK hs).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (show 0 < δ*ε/2 by positivity))),
    hK.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 h2 h3 hn
  have := sampleLaw_prob h n
  have hK2 : (0:ℝ) < (K n:ℝ)^2 := by
    have : (0:ℝ) < K n := by exact_mod_cast h3
    positivity
  let Z (X : Fin n → ℝ) : ℝ := (K n:ℝ)^2 * budgetLoss f X (K n) + (η - L)
  have hZ0 (X : Fin n → ℝ) : 0 ≤ Z X := by
    have h4 : L - η ≤ (K n:ℝ)^2 * budgetLoss f X (K n) := (div_le_iff₀' hK2).1 (h1 X)
    simp only [Z]; linarith
  have hi := budget_integrable h hn (hp _ h3).1.1
  have hZi : Integrable Z (sampleLaw f n) :=
    (hi.const_mul _).add (integrable_const _)
  have hZm : Measurable Z :=
    ((measurable_budgetLoss h hn (K n)).const_mul _).add_const _
  have hm : ∫ X, Z X ∂sampleLaw f n ≤ δ*ε := by
    have h5 : ∫ X, Z X ∂sampleLaw f n =
        (K n:ℝ)^2 * ∫ X, budgetLoss f X (K n) ∂sampleLaw f n + (η - L) := by
      rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    replace h2 : (K n:ℝ)^2 * ∫ X, budgetLoss f X (K n) ∂sampleLaw f n < L + δ*ε/2 := h2
    have h6 : η ≤ δ*ε/2 := min_le_right _ _
    rw [h5]; linarith
  refine ⟨{X | Z X < ε}, measurableSet_lt hZm measurable_const, ?_, fun X hX => ?_⟩
  · have h4 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ0) hZi ε
    have e : {X | Z X < ε}ᶜ = {X | ε ≤ Z X} := by ext X; simp
    rw [e]
    have h5 := h4.trans hm
    rw [mul_comm δ] at h5
    exact le_of_mul_le_mul_left h5 hε
  · have h4 : Z X < ε := hX
    have h5 := hZ0 X
    have h6 : η ≤ ε := min_le_left _ _
    simp only [Z] at h4 h5
    rw [abs_le]; constructor <;> linarith

end OracleCount.FewKnots
