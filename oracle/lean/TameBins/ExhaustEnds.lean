module

public import TameBins.ExhaustShells
import Mathlib.Tactic

/-!
# Every end is small

For a density in the class whose rate is integrable, a neighbourhood of each end of a curved piece
is covered by short monotone pieces with a small sum, and the integral of the rate there is small.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Exhaust

variable {f g : ℝ → ℝ} {T N : Set ℝ} {η b c R z σ : ℝ} {L : EReal}

/-- The set is covered by a small sequence, and the integral of the rate is small. -/
def EndOK (f : ℝ → ℝ) (η : ℝ) (N : Set ℝ) : Prop := Small f η N ∧ ∫ x in N, rate f x ≤ η

theorem tail_zero {φ : ℝ → ℝ} (hi : Integrable φ) :
    Tendsto (fun c => ∫ x in Ioo 0 c, φ x) (𝓝[>] 0) (𝓝 0) := by
  refine hi.tendsto_setIntegral_nhds_zero ?_
  have h1 : Tendsto (fun c : ℝ => ENNReal.ofReal c) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  simpa only [Real.volume_Ioo, sub_zero, Function.comp_def] using h1

theorem tail_top {φ : ℝ → ℝ} (hi : Integrable φ) :
    Tendsto (fun c => ∫ x in Ioi c, φ x) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (s := fun c : ℝ => Ioi c) (f := φ)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h) ⟨0, hi.integrableOn⟩
  have e : ⋂ c : ℝ, Ioi c = ∅ := by
    ext x; simpa using ⟨x, le_rfl⟩
  simpa [e] using h

/-- The end at a point. -/
theorem zero_end (h : Nice g (Ioo 0 b)) (hb : 0 < b) (hi : Integrable (rate g))
    (hL : Tendsto (fun x => ((x * |deriv g x| / g x : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)) (hη : 0 < η) :
    ∃ c ∈ Ioo 0 b, EndOK g η (Ioo 0 c) := by
  have hq : 0 < η / 4 := by positivity
  suffices hs : ∃ c ∈ Ioo 0 b, Small g η (Ioo 0 c) by
    obtain ⟨c, hc, hs⟩ := hs
    obtain ⟨d, hd1, hd2⟩ := (((tail_zero hi).eventually_le_const hη).and
      (Ioo_mem_nhdsGT hc.1)).exists
    exact ⟨d, ⟨hd2.1, hd2.2.trans hc.2⟩, hs.mono (Ioo_subset_Ioo_right hd2.2.le) le_rfl, hd1⟩
  rcases h.monotone isOpen_Ioo ordConnected_Ioo with hm | hm
  · have ha : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
    have hlim : Tendsto (fun c : ℝ => cost (0, c) (g (b / 2))) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun c : ℝ => (c * g (b / 2)) ^ (2 / 3 : ℝ)) 0 :=
        (continuousAt_id.mul continuousAt_const).rpow_const (.inr (by norm_num))
      have h3 := h2.tendsto
      rw [zero_mul, Real.zero_rpow (by norm_num)] at h3
      simpa [cost] using h3.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨c, hc1, hc2⟩ := ((hlim.eventually_le_const hη).and (Ioo_mem_nhdsGT ha.1)).exists
    have hcb := hc2.2.trans ha.2
    refine ⟨c, ⟨hc2.1, hcb⟩, (small_one (p := (0, c)) (M := g (b / 2)) (h.piece
      (Ioo_subset_Ioo_right hcb.le) hc2.1.le (fun x hx => ?_) (h.pos _ ha).le)).mono
        (subset_refl _) hc1⟩
    exact hm ⟨hx.1, hx.2.trans hcb⟩ ha (hx.2.trans hc2.2).le
  rcases lt_or_ge ((1 / 2 : ℝ) : EReal) L with h1 | h1
  · obtain ⟨d, hd, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hL.eventually_const_lt h1).and
      (Ioo_mem_nhdsGT hb))
    obtain ⟨e, he1, he2⟩ := (((tail_zero hi).eventually_le_const hq).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < d from hd))).exists
    have hsub : Ioo 0 e ⊆ Ioo 0 b := fun x hx => (h2 ⟨hx.1, hx.2.trans he2.2⟩).2
    have he : e / 2 ∈ Ioo 0 e := ⟨by linarith [he2.1], by linarith [he2.1]⟩
    refine ⟨e / 2, hsub he, ?_⟩
    have hp (k : ℕ) : 0 < (1 / 2 : ℝ) ^ k ∧ (1 / 2 : ℝ) ^ k ≤ 1 :=
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    refine (critical (u := fun k => e / 2 / 2 * (1 / 2) ^ k) ordConnected_Ioo (h.mono hsub)
      (fun x hx => hx.1) (hm.mono hsub) (fun x hx => ?_) hi.integrableOn measurableSet_Ioo
      (fun k => ?_) (.inr fun k => ?_) (shells_zero he.1)).mono (subset_refl _) (by linarith)
    · exact (EReal.coe_lt_coe_iff.1 (h2 ⟨hx.1, hx.2.trans he2.2⟩).1).le
    · have h3 := mul_pos he2.1 (hp k).1
      have h4 := mul_le_mul_of_nonneg_left (hp k).2 he2.1.le
      exact ⟨⟨by linarith, by linarith [he2.1]⟩, ⟨by linarith, by linarith [he2.1]⟩⟩
    · rw [pow_succ]; linarith
  · obtain ⟨d, hd, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hL.eventually_lt_const
      (h1.trans_lt (EReal.coe_lt_coe_iff.2 (show (1 / 2 : ℝ) < 3 / 4 by norm_num)))).and
        (Ioo_mem_nhdsGT hb))
    have hsub : Ioo 0 d ⊆ Ioo 0 b := fun x hx => (h2 hx).2
    obtain ⟨c, hc, hs⟩ := slow_zero (h.mono hsub) hd
      (fun x hx => (EReal.coe_lt_coe_iff.1 (h2 hx).1).le) hη
    exact ⟨c, hsub hc, hs⟩

/-- The end at infinity. -/
theorem top_end (h : Nice g (Ioi R)) (hR : 0 ≤ R) (hg : IntegrableOn g (Ioi R))
    (hi : Integrable (rate g))
    (hL : Tendsto (fun x => ((x * |deriv g x| / g x : ℝ) : EReal)) atTop (𝓝 L)) (hη : 0 < η) :
    ∃ c ∈ Ioi R, EndOK g η (Ioi c) := by
  have hq : 0 < η / 4 := by positivity
  suffices hs : ∃ c ∈ Ioi R, Small g η (Ioi c) by
    obtain ⟨c, hc, hs⟩ := hs
    obtain ⟨d, hd1, hd2⟩ := (((tail_top hi).eventually_le_const hη).and
      (Ioi_mem_atTop c)).exists
    exact ⟨d, (mem_Ioi.1 hc).trans hd2, hs.mono (Ioi_subset_Ioi (le_of_lt hd2)) le_rfl, hd1⟩
  rcases h.monotone isOpen_Ioi ordConnected_Ioi with hm | hm
  · have ha : R + 1 ∈ Ioi R := by simp
    exfalso
    have h1 : IntegrableOn (fun _ => g (R + 1)) (Ioi (R + 1)) := by
      refine (hg.mono_set (Ioi_subset_Ioi (by linarith))).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (h.pos _ ha).le]
      exact hm ha ((lt_add_one R).trans hx) (mem_Ioi.1 hx).le
    rw [integrableOn_const_iff] at h1
    simp [(h.pos _ ha).ne'] at h1
  rcases lt_or_ge ((1 / 2 : ℝ) : EReal) L with h1 | h1
  · obtain ⟨d, h2⟩ := eventually_atTop.1 (hL.eventually_const_lt h1)
    obtain ⟨e, he1, he2⟩ := (((tail_top hi).eventually_le_const hq).and
      (Ioi_mem_atTop (max d R))).exists
    have hed : d < e := (le_max_left _ _).trans_lt he2
    have heR : R < e := (le_max_right _ _).trans_lt he2
    have he0 : 0 < e := hR.trans_lt heR
    have hsub : Ioi e ⊆ Ioi R := Ioi_subset_Ioi heR.le
    refine ⟨3 * e, by rw [mem_Ioi]; linarith, ?_⟩
    have hp (k : ℕ) : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    refine (critical (u := fun k => 3 * e * 2 ^ k) ordConnected_Ioi (h.mono hsub)
      (fun x hx => he0.trans hx) (hm.mono hsub) (fun x hx => ?_) hi.integrableOn measurableSet_Ioi
      (fun k => ?_) (.inl fun k => ?_) (shells_top (by positivity))).mono (subset_refl _)
        (by linarith)
    · exact (EReal.coe_lt_coe_iff.1 (h2 x (hed.trans hx).le)).le
    · have h4 := mul_le_mul_of_nonneg_left (hp k) he0.le
      simp only [mem_Ioi]
      constructor <;> linarith
    · rw [pow_succ]; linarith
  · obtain ⟨d, h2⟩ := eventually_atTop.1 (hL.eventually_lt_const
      (h1.trans_lt (EReal.coe_lt_coe_iff.2 (show (1 / 2 : ℝ) < 3 / 4 by norm_num))))
    have hsub : Ioi (max d R) ⊆ Ioi R := Ioi_subset_Ioi (le_max_right _ _)
    exact (slow_top (h.mono hsub) (hR.trans (le_max_right _ _))
      (fun x hx => (EReal.coe_lt_coe_iff.1 (h2 x ((le_max_left _ _).trans (le_of_lt hx)))).le)
      (hg.mono_set hsub)).elim

/-! ## Back to the density -/

theorem EndOK.view (h : EndOK (Exhaust.view f z σ) η N) (hσ : |σ| = 1) :
    EndOK f η {x | σ * (x - z) ∈ N} := by
  refine ⟨h.1.view hσ, ?_⟩
  have hm : MeasurePreserving (fun x => σ * (x - z)) volume volume := by
    have h4 := measurePreserving_sub_right (volume : Measure ℝ) z
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · simpa using h4
    · have h5 := (Measure.measurePreserving_neg (volume : Measure ℝ)).comp h4
      have e : (fun x : ℝ => -1 * (x - z)) = Neg.neg ∘ fun x => x - z := by
        funext x; simp
      rwa [e]
  have hs : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  have he : MeasurableEmbedding fun x => σ * (x - z) :=
    (measurableEmbedding_mulLeft₀ hs).comp (measurableEmbedding_subRight z)
  have h1 := hm.setIntegral_preimage_emb he (rate (Exhaust.view f z σ)) N
  refine le_trans (le_of_eq ?_) h.2
  rw [← h1]
  simp only [rate_view _ _ _ hσ, back hσ]
  rfl

theorem integrable_view {φ : ℝ → ℝ} (h : Integrable φ) (hσ : |σ| = 1) :
    Integrable fun t => φ (z + σ * t) := by
  have hs : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  exact (h.comp_add_left z).comp_mul_left' hs

theorem order_view {l l' : Filter ℝ} (hl : Tendsto (fun t => z + σ * t) l l')
    (h0 : ∀ᶠ t in l, 0 < t) (hσ : |σ| = 1)
    (hL : Tendsto (fun x => (order f (fun x => |x - z|) x : EReal)) l' (𝓝 L)) :
    Tendsto (fun x => ((x * |deriv (view f z σ) x| / view f z σ x : ℝ) : EReal)) l (𝓝 L) := by
  refine (hL.comp hl).congr' ?_
  filter_upwards [h0] with t ht
  simp only [Function.comp, order, deriv_view, abs_mul, hσ, one_mul, add_sub_cancel_left,
    abs_of_pos ht, Exhaust.view]

theorem near_point (hf : Shape f) (hi : Integrable (rate f)) (h : Nice f T) (z : ℝ)
    (hσ : |σ| = 1) (hb : 0 < b) (hT : ∀ t ∈ Ioo 0 b, z + σ * t ∈ T) (hη : 0 < η) :
    ∃ c ∈ Ioo 0 b, EndOK f η {x | σ * (x - z) ∈ Ioo 0 c} := by
  obtain ⟨l, hl, h1⟩ : ∃ l, (l = 𝓝[>] z ∨ l = 𝓝[<] z) ∧
      Tendsto (fun t => z + σ * t) (𝓝[>] 0) l := by
    have hc : Tendsto (fun t => z + σ * t) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun t => z + σ * t := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · refine ⟨_, .inl rfl, tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    · refine ⟨_, .inr rfl, tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  obtain ⟨L, hL⟩ := hf.order_lim l _ (.inr ⟨z, hl, rfl⟩)
  obtain ⟨c, hc, h2⟩ := zero_end ((h.view (z := z) hσ).mono hT) hb
    ((integrable_view hi hσ).congr (.of_forall fun t => (rate_view f z t hσ).symm))
    (order_view h1 self_mem_nhdsWithin hσ hL) hη
  exact ⟨c, hc, h2.view hσ⟩

theorem near_infty (hf : Shape f) (hi : Integrable (rate f)) (h : Nice f T)
    (hσ : |σ| = 1) (hR : 0 ≤ R) (hT : ∀ t ∈ Ioi R, 0 + σ * t ∈ T) (hη : 0 < η) :
    ∃ c ∈ Ioi R, EndOK f η {x | σ * (x - 0) ∈ Ioi c} := by
  obtain ⟨l, hl, h1⟩ : ∃ l, (l = atTop ∨ l = atBot) ∧
      Tendsto (fun t => 0 + σ * t) atTop l := by
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · exact ⟨_, .inl rfl, tendsto_id.congr fun t => by simp⟩
    · exact ⟨_, .inr rfl, by simpa using tendsto_neg_atTop_atBot⟩
  obtain ⟨L, hL⟩ := hf.order_lim l _ (.inl ⟨hl, rfl⟩)
  obtain ⟨c, hc, h2⟩ := top_end ((h.view (z := 0) hσ).mono hT) hR
    (integrable_view hf.density.integrable hσ).integrableOn
    ((integrable_view hi hσ).congr (.of_forall fun t => (rate_view f 0 t hσ).symm))
    (order_view h1 (eventually_gt_atTop 0) hσ (by simpa using hL)) hη
  exact ⟨c, hc, h2.view hσ⟩

end TameBins.Exhaust
