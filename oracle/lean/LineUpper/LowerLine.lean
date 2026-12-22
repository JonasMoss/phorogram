module

public import LineUpper.Mean
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LineUpper.Cheap
import LineUpper.Place
import LineUpper.Embed

/-! The lower bound of order n^{2/3} on the line, for every density in H¹(ℝ). The imports of the
proof are private, see `LineUpper.Interval`. -/

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f φ γ : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {C : Bins} {u v o W l r x : ℝ}

theorem LineFit.segment (h : LineFit X C) (hf : Continuous f) (hf2 : Integrable fun x => f x ^ 2)
    {e : ℝ × ℝ} (he : e ∈ C) (hl : e.1 ≤ l) (hlr : l ≤ r) (hr : r ≤ e.2) :
    (∫ x in l..r, (f x - sampleHeight X e.1 e.2)^2) ≤ lineLoss f X C := by
  have hint : Integrable fun x => (histogram X C x - f x)^2 := by
    have h1 : MemLp (histogram X C) 2 volume := by
      unfold histogram
      refine memLp_finsetSum _ fun e _ => ?_
      have hm : MeasurableSet (Ico e.1 e.2) := measurableSet_Ico
      have hv : volume (Ico e.1 e.2) ≠ ⊤ := by simp
      exact memLp_indicator_const 2 hm.nullMeasurableSet (sampleHeight X e.1 e.2) (Or.inr hv)
    exact (h1.sub ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2)).integrable_sq
  rw [intervalIntegral.integral_of_le hlr, ← integral_Ico_eq_integral_Ioc]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := Ico l r) hint
    (ae_of_all _ fun x => sq_nonneg _))
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  rw [h.histogram_eq he ⟨hl.trans hx.1, hx.2.trans_le hr⟩]; ring

/-- An interval on which f is positive and not constant. -/
theorem exists_window (hf : SquareDensity f) (hc : Continuous f) :
    ∃ u v, u < v ∧ (∀ x ∈ Icc u v, 0 < f x) ∧ f v ≠ f u := by
  obtain ⟨p, hp⟩ : ∃ p, 0 < f p := by
    by_contra! h
    have h1 : f = fun _ => 0 := funext fun x => le_antisymm (h x) (hf.nonneg x)
    have h2 := hf.total
    rw [h1] at h2; simp at h2
  obtain ⟨z, hz⟩ : ∃ z, f z < f p := by
    by_contra! h
    have h1 : Integrable (fun _ : ℝ => f p) := hf.integrable.mono' aestronglyMeasurable_const
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg hp.le]; exact h x)
    rcases integrable_const_iff.mp h1 with h2 | h2
    · exact hp.ne' h2
    · have := h2.measure_univ_lt_top
      simp at this
  let k := (f p + max (f z) (f p/2))/2
  have k1 : k < f p := by
    have : max (f z) (f p/2) < f p := max_lt hz (by linarith)
    unfold k; linarith
  have k2 : f z < k := by have := le_max_left (f z) (f p/2); unfold k; linarith
  have k3 : 0 < k := by have := le_max_right (f z) (f p/2); unfold k; linarith
  have hzp : z ≠ p := fun h => by rw [h] at hz; exact lt_irrefl _ hz
  have hcl (a b : ℝ) : IsCompact {t | t ∈ Icc a b ∧ f t ≤ k} :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  rcases lt_or_gt_of_ne hzp with h | h
  · obtain ⟨y, ⟨hy, hy1⟩, hy2⟩ := (hcl z p).exists_isGreatest ⟨z, ⟨le_rfl, h.le⟩, k2.le⟩
    have hyp : y < p := hy.2.lt_of_ne fun e => by rw [e] at hy1; linarith
    obtain ⟨t, ht, hkt⟩ := intermediate_value_Icc hyp.le hc.continuousOn (show k ∈ Icc _ _ from ⟨hy1, k1.le⟩)
    have hyt : t = y := le_antisymm (hy2 ⟨⟨hy.1.trans ht.1, ht.2⟩, hkt.le⟩) ht.1
    rw [hyt] at hkt
    refine ⟨y, p, hyp, fun x hx => ?_, by rw [hkt]; exact k1.ne'⟩
    by_contra! h0
    have := hy2 ⟨⟨hy.1.trans hx.1, hx.2⟩, h0.trans k3.le⟩
    rw [le_antisymm this hx.1, hkt] at h0; linarith
  · obtain ⟨y, ⟨hy, hy1⟩, hy2⟩ := (hcl p z).exists_isLeast ⟨z, ⟨h.le, le_rfl⟩, k2.le⟩
    have hyp : p < y := hy.1.lt_of_ne fun e => by rw [← e] at hy1; linarith
    obtain ⟨t, ht, hkt⟩ := intermediate_value_Icc' hyp.le hc.continuousOn (show k ∈ Icc _ _ from ⟨hy1, k1.le⟩)
    have hyt : t = y := le_antisymm ht.2 (hy2 ⟨⟨ht.1, ht.2.trans hy.2⟩, hkt.le⟩)
    rw [hyt] at hkt
    refine ⟨p, y, hyp, fun x hx => ?_, by rw [hkt]; exact k1.ne⟩
    by_contra! h0
    have := hy2 ⟨⟨hx.1, hx.2.trans hy.2⟩, h0.trans k3.le⟩
    rw [le_antisymm hx.2 this, hkt] at h0; linarith

/-- **Lower bound of order n^{2/3} on the line**, with unrestricted partitions, for every density
that is absolutely continuous on bounded intervals with f' square integrable. -/
theorem line_lower (hf : SquareDensity f) (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hsq : Integrable fun x => deriv f x ^ 2) :
    ∃ c > 0, Tendsto (fun n : ℕ => sampleLaw n (tailLaw f)
      {X | (leastCount f X:ℝ) < c*(n:ℝ)^(2/3:ℝ)}) atTop (𝓝 0) := by
  have := hf.prob
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => by
    have h1 := (hac (x-1) (x+1)).continuousOn
    rw [uIcc_of_le (by linarith)] at h1
    exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨u, v, huv, hpos, hne⟩ := exists_window hf hc
  have hL : 0 < ∫ x in Iic u, f x :=
    (lineCDF_mem hf (u-1)).1.trans_lt (lineCDF_lt hf hc (by linarith) (.inr (hpos u ⟨le_rfl, huv.le⟩)))
  have hR : 0 < ∫ x in Ioi v, f x := by
    have h1 := (lineCDF_lt hf hc (show v < v+1 by linarith) (.inl (hpos v ⟨huv.le, le_rfl⟩))).trans_le
      (lineCDF_mem hf (v+1)).2
    have h2 := intervalIntegral.integral_Iic_add_Ioi (b := v) (μ := volume)
      hf.integrable.integrableOn hf.integrable.integrableOn
    rw [hf.total] at h2
    change (∫ x in Iic v, f x) < 1 at h1
    linarith
  obtain ⟨φ, γ, W, hD, hW, ht, hφ, hp, hm⟩ := exists_embedding hf hac hsq huv hpos hL hR
  have := hD.prob
  obtain ⟨M, hMm, hMI, hMe, hMmap⟩ := exists_transport hf hD hp
  set t := 1/2+(v-u)/W
  have hvu : 0 < (v-u)/W := div_pos (by linarith) hW
  have ht2 : 1/2 < t := by change 1/2 < 1/2+(v-u)/W; linarith
  obtain ⟨A, B, hA, hAB, hB, ⟨c₁, hc₁, hv₁⟩, ⟨c₂, hc₂, hv₂⟩, c, hc0, hE⟩ := hD.lower_on
    (u := 1/2) (v := t) (by norm_num) ht2 ht.le ⟨t, ⟨ht2.le, le_rfl⟩, by
      have h1 := hφ v ⟨huv.le, le_rfl⟩
      have h2 := hφ u ⟨le_rfl, huv.le⟩
      rw [sub_self, zero_div, add_zero] at h2
      rw [h1, h2]
      exact fun h => hne (mul_left_cancel₀ hW.ne' h)⟩
  let c₀ := min c₁ c₂/W
  have hc₀ : 0 < c₀ := div_pos (lt_min hc₁ hc₂) hW
  obtain ⟨K, hK, hcheap⟩ := exists_cheap hf hc (half_pos hc₀)
  set o := u-W/2
  -- one sample
  have key (n : ℕ) (X : Fin n → ℝ) (hlow : ∃ ε > 0, ∀ P, NearOn φ (fun i => M (X i)) P A B ε →
      InsideMid P A B → c*(n:ℝ)^(2/3:ℝ) ≤ occupied (fun i => M (X i)) P)
      (hch : ∃ C, LineFit X C ∧ lineLoss f X C ≤ c₀/2) : c*(n:ℝ)^(2/3:ℝ) ≤ leastCount f X + 2 := by
    obtain ⟨ε, hε, hlow⟩ := hlow
    obtain ⟨D, hDf, hDl⟩ := hch
    let τ := min (ε/W) (c₀/4)
    have hτ : 0 < τ := lt_min (by positivity) (by positivity)
    obtain ⟨B₀, hB₀, ho⟩ := leastCount_mem f X τ hτ
    obtain ⟨C, hC, hCo, hCl, hcov⟩ := hB₀.cover hf.integrable hf.sq (o+W*A) (o+W*B)
    have hloss : lineLoss f X C < c₀ := by
      have h1 := hC.2 D hDf
      have h2 : τ ≤ c₀/4 := min_le_right _ _
      linarith
    have hcopy := transport_copy hf hc hD hW huv hpos ht hφ hp hm hMI hMe X
    have hseg {e : ℝ × ℝ} (he : e ∈ C) {l r : ℝ} (hl : A ≤ l) (hlr : l ≤ r) (hr : r ≤ B)
        (h1 : e.1 ≤ o+W*l) (h2 : o+W*r ≤ e.2) :
        (∫ y in l..r, (φ y - W*sampleHeight X e.1 e.2)^2) < min c₁ c₂ := by
      have h3 := hC.1.segment hc hf.sq he h1 (by gcongr) h2
      have h4 := intervalIntegral.smul_integral_comp_add_mul (a := l) (b := r)
        (fun x => (f x - sampleHeight X e.1 e.2)^2) W o
      rw [smul_eq_mul] at h4
      have h5 : (∫ y in l..r, (φ y - W*sampleHeight X e.1 e.2)^2) =
          W*(W*∫ y in l..r, (f (o+W*y) - sampleHeight X e.1 e.2)^2) := by
        rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hlr] at hy
        rw [hcopy.dens y ⟨hA.trans (hl.trans hy.1), hy.2.trans (hr.trans hB)⟩]; ring
      rw [h5, h4]
      calc _ ≤ W*lineLoss f X C := by gcongr
        _ < W*c₀ := by gcongr
        _ = _ := by unfold c₀; field_simp
    have hin : ∀ e ∈ C, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), o+W*x ∈ Ico e.1 e.2 →
        o+W*A ≤ e.1 ∧ e.2 ≤ o+W*B := by
      intro e he x hx hxe
      have g1 : o+W*(A+(B-A)/4) ≤ o+W*x := by gcongr; exact hx.1
      have g2 : o+W*x ≤ o+W*(B-(B-A)/4) := by gcongr; exact hx.2
      constructor
      · by_contra! h1
        have h2 := hseg he le_rfl (show A ≤ A+(B-A)/4 by linarith) (by linarith) h1.le
          (g1.trans hxe.2.le)
        exact (h2.trans_le (min_le_left _ _)).not_ge (hv₁ _)
      · by_contra! h1
        have h2 := hseg he (show A ≤ B-(B-A)/4 by linarith) (by linarith) le_rfl
          (hxe.1.trans g2) h1.le
        exact (h2.trans_le (min_le_right _ _)).not_ge (hv₂ _)
    obtain ⟨P, hP, hPi, hPo⟩ := hcopy.exists_near hf.integrable hf.sq hA hAB hB hC hcov hin
    have hWτ : W*τ ≤ ε := by
      calc _ ≤ W*(ε/W) := by gcongr; exact min_le_left _ _
        _ = ε := by field_simp
    have h1 := hlow P ⟨hP.valid, fun he hl hr hlx hxr => (hP.split he hl hr hlx hxr).trans hWτ,
      fun hl hlr hr kl kr hC => (hP.replace hl hlr hr kl kr hC).trans (by linarith)⟩ hPi
    refine h1.trans ?_
    rw [hCo, ho] at hPo
    exact_mod_cast hPo
  refine ⟨c/2, by positivity, ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_⟩
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η := by
    rcases eq_or_ne η ⊤ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' h, (ENNReal.ofReal_toReal h).le⟩
  have hn1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hE (δ/2) (half_pos hδ), hn1.eventually_ge_atTop (4/c), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*K/δ)] with n hn hbig hn0 hKn
  obtain ⟨E, hEm, hEp, hEl⟩ := hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hsub : {X : Fin n → ℝ | (leastCount f X:ℝ) < c/2*(n:ℝ)^(2/3:ℝ)} ⊆
      (fun X i => M (X i)) ⁻¹' Eᶜ ∪ {X | ¬ ∃ C, LineFit X C ∧ lineLoss f X C ≤ c₀/2} := by
    intro X hX
    by_contra h
    rw [mem_union, not_or] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := key n X (hEl _ (not_not.mp h1)) (not_not.mp h2)
    have h4 : 4 ≤ (n:ℝ)^(2/3:ℝ)*c := (div_le_iff₀ hc0).mp hbig
    have hX : (leastCount f X:ℝ) < c/2*(n:ℝ)^(2/3:ℝ) := hX
    linarith
  have hMpi : Measurable fun (X : Fin n → ℝ) i => M (X i) :=
    Measurable.of_eval fun i => hMm.comp (measurable_pi_apply i)
  have p1 : sampleLaw n (tailLaw f) ((fun X i => M (X i)) ⁻¹' Eᶜ) ≤ ENNReal.ofReal (δ/2) := by
    rw [← Measure.map_apply hMpi hEm.compl, transport_sample hf hMm hMmap hD n]
    have : IsProbabilityMeasure (iidLaw (densLaw φ) n) := by unfold iidLaw; infer_instance
    rw [← ENNReal.ofReal_toReal (measure_ne_top (iidLaw (densLaw φ) n) Eᶜ)]
    exact ENNReal.ofReal_le_ofReal hEp
  have p2 : ENNReal.ofReal (K/n) ≤ ENNReal.ofReal (δ/2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hδ] at hKn
    rw [div_le_iff₀ hn']; linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := add_le_add p1 ((hcheap n hn0).trans p2)
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ ≤ η := hδη

end OracleCount
