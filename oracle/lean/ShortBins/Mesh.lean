import FewKnots.Optimum
import FewKnots.Menu
import FewKnots.Main
import Mathlib.Tactic

/-! # A near-optimal mesh with cells of comparable width

`good_mesh`: for large K there are K cells of width between m/K and M/K whose squared bias is at
most (I³/12 + ε)/K². The placement of the best few knots is cut off at a large height. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot GridGeneral FewKnots

variable {f r : ℝ → ℝ} {c : ℝ}

theorem bounded_density (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ c > 0, ∃ C, 0 < C ∧ ∃ r,
    Placement r c ∧ (∀ᵐ x ∂unitVol, r x ≤ C) ∧
      ∫ x in (0:ℝ)..1, (deriv f x)^2 / (r x)^2 ≤ (slopeI f)^3 + ε := by
  obtain ⟨c, hc, r, hr, h1⟩ := best_density_near h (half_pos hε)
  have hs := slope_sq_int h
  set E := ∫ x, deriv f x^2 ∂unitVol
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℝ, max c 1 ≤ M ∧ 2*E/ε ≤ M := ⟨max (max c 1) (2*E/ε), le_max_left _ _, le_max_right _ _⟩
  have hM : 1 ≤ M := (le_max_right _ _).trans hM1
  have hcM : c ≤ M := (le_max_left _ _).trans hM1
  have hM0 : 0 < M := by linarith
  let s : ℝ → ℝ := fun x => min (r x) M
  have hs_low : ∀ᵐ x ∂unitVol, c ≤ s x := hr.low.mono fun x hx => le_min hx hcM
  have hri : Integrable r unitVol := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hr.int
  have hs_int : Integrable s unitVol := hri.inf (integrable_const M)
  let N := ∫ x, s x ∂unitVol
  have hr1 : ∫ x, r x ∂unitVol = 1 := (hr.alloc hc.le).mass
  have hN1 : N ≤ 1 := by rw [← hr1]; exact integral_mono hs_int hri fun x => min_le_left _ _
  have hNc : c ≤ N := by
    have := integral_mono_ae (integrable_const c) hs_int hs_low
    have e : ∫ _, c ∂unitVol = c := by simp [unitVol]
    rwa [e] at this
  have hN : 0 < N := hc.trans_le hNc
  let q : ℝ → ℝ := fun x => s x / N
  have hsq : ∀ᵐ x ∂unitVol, s x ≤ q x := hs_low.mono fun x hx => by
    rw [le_div_iff₀ hN]; exact mul_le_of_le_one_right (hc.le.trans hx) hN1
  have hqi : Integrable q unitVol := hs_int.div_const N
  have hP : Placement q c := by
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hqi, ?_, ?_⟩
    · filter_upwards [hs_low, hsq] with x h1 h2 using h1.trans h2
    · rw [intervalIntegral.integral_of_le zero_le_one]
      change ∫ x, s x / N ∂unitVol = 1
      rw [integral_div]; exact div_self hN.ne'
  refine ⟨c, hc, M/N, by positivity, q, hP, ae_of_all _ fun x => ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (min_le_right _ _) hN.le
  · rw [intervalIntegral.integral_of_le zero_le_one] at h1 ⊢
    change ∫ x, deriv f x^2/q x^2 ∂unitVol ≤ _
    change ∫ x, deriv f x^2/r x^2 ∂unitVol ≤ _ at h1
    have h2 := integral_mono_ae (ratio_int h hc hP) ((ratio_int h hc hr).add (hs.div_const (M^2))) (by
      filter_upwards [hs_low, hsq, hr.low] with x a1 a2 a3
      have a0 := hc.trans_le a1
      have h3 : deriv f x^2/q x^2 ≤ deriv f x^2/s x^2 := by gcongr
      refine h3.trans ?_
      simp only [Pi.add_apply]
      rcases min_choice (r x) M with e | e <;> (simp only [s, e])
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity))
    simp only [Pi.add_apply] at h2
    rw [integral_add (ratio_int h hc hr) (hs.div_const _), integral_div] at h2
    have h4 : E/M^2 ≤ ε/2 := by
      rw [div_le_iff₀ (by positivity)] at hM2 ⊢
      nlinarith
    linarith

/-- A mesh with cells of width between m/K and M/K. -/
structure Even (p : ℕ → ℝ) (K : ℕ) (m M : ℝ) : Prop where
  first : p 0 = 0
  last : p K = 1
  low : ∀ i < K, m/K ≤ p (i+1) - p i
  high : ∀ i < K, p (i+1) - p i ≤ M/K

theorem good_mesh (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀ᶠ K : ℕ in atTop, ∃ p, Even p K m M ∧ cellBias (ext f) p K ≤ ((slopeI f)^3/12 + ε)/K^2 := by
  obtain ⟨c, hc, C, hC, r, hr, hrC, h1⟩ := bounded_density h (show 0 < 6*ε by positivity)
  obtain ⟨p, hp⟩ := exists_points hc hr
  have h2 := menu_bias_limit h hc hr fun K hK => (hp K hK).1
  refine ⟨1/C, 1/c, by positivity, by positivity, ?_⟩
  filter_upwards [h2.eventually (gt_mem_nhds (show _ < (slopeI f)^3/12+ε by linarith)),
    eventually_gt_atTop 0] with K h3 hK
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  obtain ⟨⟨hm, hpl⟩, -⟩ := hp K hK
  have hmem (i) (hi : i ≤ K) : p K i ∈ Icc (0:ℝ) 1 := hm.win_all.mem hi
  have step (i) (hi : i < K) : prim r (p K (i+1)) - prim r (p K i) = 1/K := by
    rw [hpl _ hi, hpl _ hi.le]; push_cast; ring
  refine ⟨p K, ⟨hm.first, hm.last, fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · have hl := (hm.lt i (i+1) (by omega) hi).le
    have h4 := step i hi
    rw [hr.sub (hmem _ hi.le) (hmem _ hi)] at h4
    have h5 := intervalIntegral.integral_mono_ae_restrict (μ := volume) (g := fun _ => C) hl
      (hr.intOn (hmem _ hi.le) (hmem _ hi)) intervalIntegrable_const (by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (hmem _ hi.le).1 (hmem _ hi).2) hrC)
    rw [h4, intervalIntegral.integral_const, smul_eq_mul] at h5
    rw [div_div, mul_comm, ← div_div, div_le_iff₀ hC]; exact h5
  · have h4 := hr.sub_ge (hmem _ hi.le).1 (hm.lt i (i+1) (by omega) hi).le (hmem _ hi).2
    rw [step i hi] at h4
    rw [div_div, mul_comm, ← div_div, le_div_iff₀ hc]; linarith
  · rw [cellBias_ext f hm, le_div_iff₀ (by positivity), mul_comm]; exact h3.le

end OracleCount.ShortBins
