import SmallClaims.PathMean
import Budget.LimitDeriv
import PriceLimit.Law
import Mathlib.Tactic

/-! # With a price per bin, the number of bins per unit of length is the slope of the least cost

P(s) = `priceP s` is the least cost per unit of length with free edges and a price s per bin. It is
concave. A nearly best partition for the price s is a candidate for prices just above and below s,
which bounds its number of bins from both sides. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal
noncomputable section
namespace OracleCount.SmallClaims
open AlmostSure SharpRisk PseudoRegular Budget

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {s a b p L : ℝ}

/-- A change of the price. -/
theorem pay_shift (s q : ℝ) (w : ℝ → ℝ) (B : Bins) :
    pathPay false (s+q) w B = pathPay false s w B + q*B.card := by
  simp only [pathPay, thinCount, Bool.false_eq_true, ite_false]; ring

/-- **The number of bins.** Let s > 0 and let a ≤ b be the right and the left derivative of P at s.
On [0,L] take any partition with cost within δ(L) = o(L) of the least cost at price s. Its number of
bins divided by L lies in [a-G, b+G]. The error G is the same for all these partitions, and its mean
is at most ε for large L. -/
theorem price_count (h : IsBrownianReal W P) (hs : 0 < s)
    (ha : HasDerivWithinAt priceP a (Ioi s) s) (hb : HasDerivWithinAt priceP b (Iio s) s)
    {δ : ℝ → ℝ} (hδ : Tendsto (fun L => δ L/L) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ → Ω → ℝ, ∀ᶠ L in atTop, Integrable (G L) P ∧ ∫ ω, G L ω ∂P ≤ ε ∧
      ∀ ω, ∀ B, PartOn 0 L B →
        pathPay false s (fun t => W t.toNNReal ω) B ≤
          pathBest false s (fun t => W t.toNNReal ω) L + δ L →
        a - G L ω ≤ B.card/L ∧ B.card/L ≤ b + G L ω := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨q, ⟨q1, q2⟩, hq0, hqs⟩ : ∃ q : ℝ, ((a - ε/4 < (priceP (s+q) - priceP s)/q) ∧
      (priceP (s-q) - priceP s)/(-q) < b + ε/4) ∧ q ∈ Ioo 0 s := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 ha
    have h2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 hb
    have m1 : Tendsto (fun q : ℝ => s+q) (𝓝[>] 0) (𝓝[>] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.add continuous_id).tendsto' 0 s (by simp)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with q hq using by simpa using hq)
    have m2 : Tendsto (fun q : ℝ => s-q) (𝓝[>] 0) (𝓝[<] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id).tendsto' 0 s (by simp)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with q hq using by simpa using hq)
    have e1 := (h1.comp m1).eventually_const_lt (show a - ε/4 < a by linarith)
    have e2 := (h2.comp m2).eventually_lt_const (show b < b + ε/4 by linarith)
    obtain ⟨q, ⟨g1, g2⟩, g3⟩ := ((e1.and e2).and (Ioo_mem_nhdsGT hs)).exists
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left] at g1 g2
    rw [show s - q - s = -q by ring] at g2
    exact ⟨q, ⟨g1, g2⟩, g3⟩
  let err := fun (r L : ℝ) (ω : Ω) => |pathRate W false r L ω - priceP r|
  have c1 := rate_close h hs.le
  have c2 := rate_close h (add_pos hs hq0).le
  have c3 := rate_close h (sub_pos.2 hqs).le
  have i (r : ℝ) (hr : 0 ≤ r) (L : ℝ) : Integrable (err r L) P :=
    ((pathRate_integrable h false hr L).sub (integrable_const _)).abs
  have hlim := (((c1.add c2).add c3).add hδ.abs).const_mul (1/q)
  simp only [abs_zero, add_zero, mul_zero] at hlim
  refine ⟨fun L ω => ε/4 + (1/q)*(err s L ω + err (s+q) L ω + err (s-q) L ω + |δ L/L|), ?_⟩
  filter_upwards [hlim.eventually_lt_const (show 0 < ε/4 by linarith), eventually_gt_atTop 0]
    with L hL hL0
  have j1 := i s hs.le L
  have j2 := i (s+q) (add_pos hs hq0).le L
  have j3 := i (s-q) (sub_pos.2 hqs).le L
  have j12 : Integrable (fun ω => err s L ω + err (s+q) L ω) P := j1.add j2
  have j123 : Integrable (fun ω => err s L ω + err (s+q) L ω + err (s-q) L ω) P := j12.add j3
  have j : Integrable (fun ω => err s L ω + err (s+q) L ω + err (s-q) L ω + |δ L/L|) P :=
    j123.add (integrable_const _)
  refine ⟨(integrable_const _).add (j.const_mul _), ?_, fun ω B hB hn => ?_⟩
  · rw [integral_add (integrable_const _) (j.const_mul _), integral_const_mul,
      integral_add j123 (integrable_const _), integral_add j12 j3, integral_add j1 j2]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · set w := fun t : ℝ => W t.toNNReal ω
    have g1 := pathBest_le false (add_pos hs hq0).le w hB
    have g2 := pathBest_le false (sub_pos.2 hqs).le w hB
    rw [pay_shift] at g1
    rw [sub_eq_add_neg, pay_shift] at g2
    obtain ⟨r, hr⟩ : ∃ r, r = (B.card:ℝ)/L := ⟨_, rfl⟩
    have k1 : pathRate W false (s+q) L ω ≤ pathRate W false s L ω + δ L/L + q*r := by
      simp only [pathRate, hr]
      rw [← add_div, ← mul_div_assoc, ← add_div]
      gcongr; linarith
    have k2 : pathRate W false (s-q) L ω ≤ pathRate W false s L ω + δ L/L - q*r := by
      simp only [pathRate, hr]
      rw [← add_div, ← mul_div_assoc, ← sub_div, sub_eq_add_neg s q]
      gcongr; linarith
    have e0 := abs_le.1 (le_refl (err s L ω))
    have e1 := abs_le.1 (le_refl (err (s+q) L ω))
    have e2 := abs_le.1 (le_refl (err (s-q) L ω))
    have p1 : 0 ≤ err (s+q) L ω := abs_nonneg _
    have p2 : 0 ≤ err (s-q) L ω := abs_nonneg _
    have hd := le_abs_self (δ L/L)
    rw [lt_div_iff₀ hq0] at q1
    rw [div_lt_iff_of_neg (by linarith)] at q2
    rw [← hr]
    set E := err s L ω + err (s+q) L ω + err (s-q) L ω + |δ L/L|
    have m3 : q*(ε/4 + 1/q*E) = q*(ε/4) + E := by field_simp
    have m1 : q*(a - r) ≤ q*(ε/4 + 1/q*E) := by
      rw [m3]; simp only [E]; linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]
    have m2 : q*(r - b) ≤ q*(ε/4 + 1/q*E) := by
      rw [m3]; simp only [E]; linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]
    exact ⟨by linarith [le_of_mul_le_mul_left m1 hq0], by linarith [le_of_mul_le_mul_left m2 hq0]⟩

/-- **Where P has a derivative p, the number of bins per unit of length is close to p**, for all
nearly best partitions at once. -/
theorem price_count_deriv (h : IsBrownianReal W P) (hs : 0 < s) (hp : HasDerivAt priceP p s)
    {δ : ℝ → ℝ} (hδ : Tendsto (fun L => δ L/L) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ → Ω → ℝ, ∀ᶠ L in atTop, Integrable (G L) P ∧ ∫ ω, G L ω ∂P ≤ ε ∧
      ∀ ω, ∀ B, PartOn 0 L B →
        pathPay false s (fun t => W t.toNNReal ω) B ≤
          pathBest false s (fun t => W t.toNNReal ω) L + δ L →
        |B.card/L - p| ≤ G L ω := by
  obtain ⟨G, hG⟩ := price_count h hs hp.hasDerivWithinAt hp.hasDerivWithinAt hδ hε
  refine ⟨G, hG.mono fun L ⟨h1, h2, h3⟩ => ⟨h1, h2, fun ω B hB hn => ?_⟩⟩
  have := h3 ω B hB hn
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- P has a derivative at all but countably many prices. -/
theorem price_corners : {s ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceP s}.Countable :=
  concave_corners priceP_concave

/-- The number of bins has order s^{-1/6} for a small price: s^{1/6} times the bounds of
`price_count` is close to 5c/6. -/
theorem price_count_small : ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p,
    HasDerivWithinAt priceP p (Ioi s) s ∨ HasDerivWithinAt priceP p (Iio s) s →
      |s^(1/6:ℝ)*p - 5/6*c| ≤ ε := by
  obtain ⟨c, hc, h⟩ := PriceLimit.exists_priceLaw
  exact ⟨c, hc, fun ε hε => (PriceLimit.price_slope h hε).mono fun s hs p hp => hs p (Or.inr hp)⟩

end OracleCount.SmallClaims
