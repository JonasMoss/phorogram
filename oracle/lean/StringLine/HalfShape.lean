module

public import StringLine.Limit
public import HalfRisk.Extend

/-! # Densities on the half line

A density f in H¹[0,∞) is extended by zero to the line (`half`). The extension is in H¹ on [0,∞),
and at 0 it may jump. `couple_left`: two strings that both start at 0 with the value 0 agree up to a
point where both have turned down. So no condition is needed near 0. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts HalfRisk

variable {m m' : ℕ} {ε θ l a u u' x : ℝ} {L U S s H L' U' S' s' H' F f : ℝ → ℝ}
  {t w t' w' : ℕ → ℝ}

/-- **Strings with the same start agree.** -/
theorem couple_left (hD : Drawn L U ε l u s H S m t w) (hD' : Drawn L' U' ε l u' s' H' S' m' t' w')
    (hL : ∀ x ∈ Ioo l a, L x = L' x) (hU : ∀ x ∈ Ioo l a, U x = U' x) (h0 : S l = S' l)
    {g₀ g₁ g₂ r₃ r₄ : ℝ} (ha : g₂ < a) (hg : l ≤ g₀) (hu : g₂ ≤ u) (hu' : g₂ ≤ u')
    (hS : ∀ x ∈ Icc g₀ g₂, |S x - F x| ≤ θ) (hS' : ∀ x ∈ Icc g₀ g₂, |S' x - F x| ≤ θ)
    (h3 : Bent F θ g₀ r₃ g₁) (h4 : Bent F θ g₁ r₄ g₂) (hx : x ∈ Icc l g₀) :
    s x = s' x ∧ H x = H' x := by
  have o3 := h3.1.trans h3.2.1
  have o4 := h4.1.trans h4.2.1
  have down {L U S : ℝ → ℝ} {l u : ℝ} {m : ℕ} {t w : ℕ → ℝ} (h : LTaut L U S ε l u m t w)
      (hS : ∀ x ∈ Icc g₀ g₂, |S x - F x| ≤ θ) {p r q : ℝ} (hb : Bent F θ p r q)
      (hp : g₀ ≤ p) (hq : q ≤ g₂) (hl : l ≤ p) (hu : q ≤ u) :
      ∃ i, 0 < i ∧ i < m ∧ t i ∈ Ioo p q ∧ S (t i) = L (t i) - ε := by
    have g1 := hb.close fun x hx => hS x ⟨hp.trans hx.1, hx.2.trans hq⟩
    obtain ⟨i, g2, g3, g4, -, g5⟩ := h.exists_down hl hb.1 hb.2.1 hu g1
    exact ⟨i, g2, g3, g4, g5⟩
  obtain ⟨k, -, -, k1, k2⟩ := down hD.taut hS h4 o3.le le_rfl (by linarith) hu
  obtain ⟨k', -, -, k1', k2'⟩ := down hD'.taut hS' h4 o3.le le_rfl (by linarith) hu'
  obtain ⟨z, hz, hSz⟩ := hD.taut.meet_down hD'.taut (by linarith : l ≤ g₁) (by linarith) hu hu'
    (fun x hx => hL x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (Ioo_subset_Icc_self k1)
    (Ioo_subset_Icc_self k1') k2 k2'
  obtain ⟨b, -, b1, b2, -⟩ := down hD.taut hS h3 le_rfl o4.le hg (by linarith)
  have hzu : z ≤ u := hz.2.trans hu
  have hzu' : z ≤ u' := hz.2.trans hu'
  refine hD.same hD' le_rfl le_rfl hzu hzu' (hD.taut.agree hD'.taut le_rfl le_rfl hzu hzu'
    (fun x hx => hL x ⟨hx.1, by linarith [hx.2, hz.2]⟩)
    (fun x hx => hU x ⟨hx.1, by linarith [hx.2, hz.2]⟩) h0 hSz)
    (j := 0) (k := b) (Nat.zero_le _) b1 ?_ ?_ ?_ (.inr ⟨rfl, rfl⟩)
  · rw [hD.taut.zero]; exact hx.1
  · linarith [b2.1, hx.2]
  · linarith [b2.2, hz.1]

/-! ### The extension by zero -/

/-- f on [0,∞), zero on the left. -/
def half (f : ℝ → ℝ) : ℝ → ℝ := (Ici (0:ℝ)).indicator f

theorem half_eq (hx : 0 ≤ x) : half f x = f x := indicator_of_mem (show x ∈ Ici 0 from hx) _
theorem half_neg (hx : x < 0) : half f x = 0 := indicator_of_notMem (fun h : 0 ≤ x => h.not_gt hx) _

theorem half_deriv (hx : 0 < x) : deriv (half f) x = deriv f x :=
  Filter.EventuallyEq.deriv_eq (by
    filter_upwards [Ioi_mem_nhds hx] with y hy using half_eq (le_of_lt hy))

theorem half_right (h : HalfH1 f) : RightH1 (half f) 0 := by
  have hint : IntegrableOn f (Ici 0) := by
    by_contra h1
    have := h.total
    rw [integral_undef h1] at this
    exact zero_ne_one this
  have e : half f = (Ici (0:ℝ)).indicator (HalfRisk.ext f) := by
    funext x
    rcases le_or_gt 0 x with hx | hx
    · rw [half_eq hx, indicator_of_mem (show x ∈ Ici 0 from hx), HalfRisk.ext_eq hx]
    · rw [half_neg hx, indicator_of_notMem (fun h : 0 ≤ x => h.not_gt hx)]
  have hsl (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      ∀ᵐ t, t ∈ uIoc x y → HalfRisk.slope f t = deriv (half f) t := ae_of_all _ fun t ht => by
    rw [uIoc_of_le hxy] at ht
    have h0 : 0 < t := hx.trans_lt ht.1
    rw [HalfRisk.slope, indicator_of_mem (show t ∈ Ioi 0 from h0), half_deriv h0]
  refine ⟨⟨fun x => ?_, hint.integrable_indicator measurableSet_Ici, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact indicator_nonneg (fun x hx => h.nonneg x hx) x
  · rw [half, integral_indicator measurableSet_Ici, h.total]
  · have e2 : (fun x => half f x^2) = (Ici (0:ℝ)).indicator fun x => f x^2 := by
      funext x
      rcases le_or_gt 0 x with hx | hx
      · rw [half_eq hx, indicator_of_mem (show x ∈ Ici 0 from hx)]
      · rw [half_neg hx, indicator_of_notMem (fun h : 0 ≤ x => h.not_gt hx)]; norm_num
    rw [e2]; exact h.sq.integrable_indicator measurableSet_Ici
  · rw [e]; exact (HalfRisk.ext_cont h).measurable.indicator measurableSet_Ici
  · exact (HalfRisk.ext_cont h).continuousOn.congr fun x hx => by
      rw [half_eq hx, HalfRisk.ext_eq hx]
  · intro x y hx hxy
    exact (HalfRisk.slope_int h x y).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (hsl x y hx hxy))
  · intro x y hx hxy
    have h1 := HalfRisk.ext_ftc h x
    have h2 := HalfRisk.ext_ftc h y
    rw [HalfRisk.ext_eq hx] at h1
    rw [HalfRisk.ext_eq (hx.trans hxy)] at h2
    rw [half_eq hx, half_eq (hx.trans hxy), ← intervalIntegral.integral_congr_ae (hsl x y hx hxy),
      ← h1, ← h2, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (HalfRisk.slope_int h _ _) (HalfRisk.slope_int h _ _)]
  · exact (h.deriv_sq.mono_set Ioi_subset_Ici_self).congr_fun
      (fun x hx => by beta_reduce; rw [half_deriv hx]) measurableSet_Ioi

/-- If f(0) = 0, the extension is in H¹(ℝ). -/
theorem half_line (h : HalfH1 f) (h0 : f 0 = 0) : LineH1 (half f) := by
  have e : half f = HalfRisk.ext f := by
    funext x
    rcases le_or_gt 0 x with hx | hx
    · rw [half_eq hx, HalfRisk.ext_eq hx]
    · rw [half_neg hx, HalfRisk.ext, max_eq_left hx.le, h0]
  refine ⟨(half_right h).density, fun a b => e ▸ HalfRisk.ext_ac h a b, ?_⟩
  refine (HalfRisk.slope_sq h).congr ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff, measure_singleton]] with x hx
  rw [e, HalfRisk.ext_deriv hx]

/-- The law on the half line. -/
theorem half_law (f : ℝ → ℝ) : tailLaw (half f) = halfLaw f := by
  rw [tailLaw, halfLaw, ← withDensity_indicator measurableSet_Ici]
  congr 1; funext x
  rcases le_or_gt 0 x with hx | hx
  · rw [half_eq hx, indicator_of_mem (show x ∈ Ici 0 from hx)]
  · rw [half_neg hx, indicator_of_notMem (fun h : 0 ≤ x => h.not_gt hx), ENNReal.ofReal_zero]

/-- A density in H¹ on [a,∞) is bounded there. -/
theorem RightH1.bdd (hf : RightH1 f a) : ∃ B : ℝ, 0 < B ∧ ∀ x, a ≤ x → f x ≤ B := by
  set η := ∫ x in Ioi a, deriv f x^2 with hη
  have hη0 : 0 ≤ η := integral_nonneg fun x => sq_nonneg _
  refine ⟨2+η, by linarith, fun x hx => ?_⟩
  have hc : ContinuousOn f (Icc x (x+1)) := hf.cont.mono fun y hy => hx.trans hy.1
  obtain ⟨y, hy, h1⟩ : ∃ y ∈ Icc x (x+1), f y ≤ 1 := by
    by_contra! h
    have h2 : ∫ t in x..x+1, f t ≤ 1 := by
      rw [← lineCDF_sub hf.density]
      linarith [(lineCDF_mem hf.density (x+1)).2, (lineCDF_mem hf.density x).1]
    have h3 : ∫ t in x..x+1, (1:ℝ) < ∫ t in x..x+1, f t :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
        continuousOn_const hc (fun t ht => (h t (Ioc_subset_Icc_self ht)).le)
        ⟨x, ⟨le_rfl, by linarith⟩, h x ⟨le_rfl, by linarith⟩⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    linarith
  have h2 := hf.ftc x y hx hy.1
  have h3 : ∫ t in x..y, -deriv f t ≤ ∫ t in x..y, (1 + deriv f t^2) := by
    refine intervalIntegral.integral_mono_on hy.1 (hf.int x y hx hy.1).neg
      (intervalIntegrable_const.add (hf.sq_int hx hy.1)) fun t _ => ?_
    nlinarith [sq_nonneg (deriv f t + 1)]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const
    (hf.sq_int hx hy.1), intervalIntegral.integral_const, smul_eq_mul] at h3
  have h4 : ∫ t in x..y, deriv f t^2 ≤ η := by
    rw [intervalIntegral.integral_of_le hy.1]
    exact setIntegral_mono_set hf.deriv_sq (ae_of_all _ fun t => sq_nonneg _)
      (ae_of_all _ fun t (ht : t ∈ Ioc x y) => (hx.trans_lt ht.1 : t ∈ Ioi a))
  linarith [hy.2]

/-- **f has finitely many monotone pieces on [0,∞).** -/
def HalfPieces (f : ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = 0 ∧ AntitoneOn f (Ici (t k)) ∧
    ∀ i < k, MonotoneOn f (Icc (t i) (t (i+1))) ∨ AntitoneOn f (Icc (t i) (t (i+1)))

theorem HalfPieces.line (h : HalfPieces f) (hf : HalfH1 f) : Pieces (half f) := by
  obtain ⟨k, t, h1, h2, h3, h4⟩ := h
  have h0 (i : ℕ) : 0 ≤ t i := h2 ▸ h1 (Nat.zero_le i)
  refine ⟨k, t, h1, ?_, h3.congr fun x hx => (half_eq ((h0 k).trans hx)).symm, fun i hi => ?_⟩
  · rw [h2]
    intro x hx y hy hxy
    rcases (show x ≤ 0 from hx).lt_or_eq with h5 | rfl
    · rw [half_neg h5]; exact indicator_nonneg (fun x hx => hf.nonneg x hx) y
    · rw [le_antisymm (show y ≤ 0 from hy) hxy]
  · have e : EqOn f (half f) (Icc (t i) (t (i+1))) := fun x hx => (half_eq ((h0 i).trans hx.1)).symm
    exact (h4 i hi).imp (fun h => h.congr e) fun h => h.congr e

end OracleCount.StringLine
