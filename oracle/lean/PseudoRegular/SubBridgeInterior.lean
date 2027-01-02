module

public import PseudoRegular.BridgeLowerHit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

open Real
local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

private theorem interior_band {m D r c : ℝ} (hm : 0 < m) (hr : 0 < r)
    {v : ℝ≥0} (hv : m ≤ (v:ℝ)) (hv' : (v:ℝ) ≤ 1) (hc : |c| ≤ D) :
    r * (exp (-((D + r/2)^2) / (2*m)) / 3) ≤ (gaussianReal 0 v).real (bridgeBand c (r/2)) := by
  have h1 : 0 < (v:ℝ) := hm.trans_le hv
  have hn : v ≠ 0 := by exact_mod_cast h1.ne'
  let p := exp (-((D + r/2)^2) / (2*m)) / 3
  have he : bridgeBand c (r/2) = Icc (-c-r/2) (-c+r/2) := by
    ext x
    simp only [bridgeBand,mem_ofPred_eq,abs_le,mem_Icc]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hlow : (∫ _ in Icc (-c-r/2) (-c+r/2), p) ≤
      ∫ x in Icc (-c-r/2) (-c+r/2), gaussianPDFReal 0 v x := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Icc ?_
    intro x hx
    have hx' : |x| ≤ D+r/2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,le_abs_self c, neg_le_abs c]
    have hs : √(2 * π * (v:ℝ)) ≤ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right pi_le_four h1.le,
        sq_sqrt (by positivity : 0 ≤ 2 * π * (v:ℝ))]
    have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    rw [sq_abs] at hx2
    rw [gaussianPDFReal,inv_mul_eq_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) hs
    rw [exp_le_exp,sub_zero,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div₀ (by positivity) hx2 (by positivity) (by linarith)
  rw [he,measureReal_def,gaussianReal_apply_eq_integral _ hn,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,
    show -c+r/2-(-c-r/2) = r by ring] at hlow
  exact hlow

private theorem interior_rect (a b r : ℝ) {u v : I} (huv : u < v)
    (hcoeff : 0 ≤ bridgeCoeff u v) (hc : bridgeCoeff u v ≤ 1) :
    bridgePair u v ⁻¹' (bridgeBand ((1-u.val)*a+u.val*b) (r/2) ×ˢ
        bridgeBand ((1-bridgeCoeff u v)*b) (r/2)) ⊆ bridgeHit a b u v r := by
  rintro x ⟨hx,hy⟩
  have he : (bridgePair u v x).2 + (1-bridgeCoeff u v)*b =
      bridgeLevel a b x v - bridgeCoeff u v * bridgeLevel a b x u := by
    have h0 : 0 < 1-u.val := sub_pos.mpr (lt_of_lt_of_le huv v.property.2)
    simp only [bridgePair,bridgeLevel,bridgeCoeff]
    field_simp
    ring
  change |unitBridge x u + ((1-u.val)*a+u.val*b)| ≤ r/2 at hx
  rw [← add_assoc] at hx
  change |bridgeLevel a b x u| ≤ r/2 at hx
  change |(bridgePair u v x).2 + (1-bridgeCoeff u v)*b| ≤ r/2 at hy
  rw [he] at hy
  refine ⟨by linarith [abs_nonneg (bridgeLevel a b x u)],?_⟩
  rw [← sub_zero (bridgeLevel a b x v)]
  refine (abs_sub_le _ (bridgeCoeff u v * bridgeLevel a b x u) 0).trans ?_
  rw [sub_zero,abs_mul,abs_of_nonneg hcoeff]
  linarith [mul_le_of_le_one_left (abs_nonneg (bridgeLevel a b x u)) hc]

/-- Uniform mass for endpoints of a fixed width interior subwindow,
with arbitrary bounds on the two parent endpoints and the target band. -/
theorem bridgeHit_interior (h : IsBrownianReal W P) {D η d r : ℝ}
    (_hD : 0 < D) (hη : 0 < η) (hd : 0 < d) (hr : 0 < r) :
    ∃ p : ℝ, 0 < p ∧ ∀ a b : ℝ, |a| ≤ D → |b| ≤ D →
      ∀ u v : I, η ≤ u.val → v.val ≤ 1-η → v.val-u.val = d →
        p ≤ (P.map (windowMk h 0 1)).real (bridgeHit a b u v r) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let m := min (η*η) (d*η)
  have hm : 0 < m := by unfold m; positivity
  let q := r * (exp (-((D + r/2)^2) / (2*m)) / 3)
  refine ⟨q*q,by unfold q; positivity,fun a b ha hb u v hu hv hd' => ?_⟩
  have huv : u < v := show u.val < v.val by linarith
  have hs : 0 < 1-u.val := by linarith
  have h1 : η ≤ bridgeCoeff u v := by
    rw [bridgeCoeff,le_div_iff₀ hs]
    nlinarith
  have h2 : bridgeCoeff u v ≤ 1 := by
    rw [bridgeCoeff,div_le_iff₀ hs]
    linarith
  have hp := hη.trans_le h1
  have hi : 0 ≤ 1-u.val := hs.le
  have hi' : 0 ≤ v.val-u.val := by linarith
  refine le_trans ?_ (measureReal_mono (interior_rect a b r huv hp.le h2))
  rw [bridgeRect_prob h huv]
  refine mul_le_mul (interior_band hm hr ?_ ?_ ?_) (interior_band hm hr ?_ ?_ ?_)
    (by unfold q; positivity) measureReal_nonneg
  · rw [Real.coe_toNNReal _ (mul_nonneg u.property.1 hi)]
    exact (min_le_left _ _).trans (mul_le_mul hu (by linarith) hη.le u.property.1)
  · rw [Real.coe_toNNReal _ (mul_nonneg u.property.1 hi)]
    nlinarith
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hi,abs_of_nonneg u.property.1]
    linarith [mul_le_mul_of_nonneg_left ha hi,mul_le_mul_of_nonneg_left hb u.property.1]
  · rw [Real.coe_toNNReal _ (mul_nonneg hi' hp.le),hd']
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left h1 hd.le)
  · rw [Real.coe_toNNReal _ (mul_nonneg hi' hp.le)]
    nlinarith [mul_le_of_le_one_right hi' h2]
  · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hb

/-- All rows have a uniform chance of placing both endpoints in the
required band, with arbitrary interior locations of the subwindows. -/
theorem interior_rows (ι : Type*) [Fintype ι] (h : IsBrownianReal W P) {D η d r : ℝ}
    (hD : 0 < D) (hη : 0 < η) (hd : 0 < d) (hr : 0 < r) :
    ∃ p : ℝ, 0 < p ∧ ∀ a b : ι → ℝ, (∀ i, |a i| ≤ D) → (∀ i, |b i| ≤ D) →
      ∀ l w : ι → I, (∀ i, η ≤ (l i).val) → (∀ i, (w i).val ≤ 1-η) →
      (∀ i, (w i).val = (l i).val + d) →
      p ≤ (Measure.pi fun _ : ι => P.map (windowMk h 0 1)).real
        (univ.pi fun i => bridgeHit (a i) (b i) (l i) (w i) r) := by
  obtain ⟨p,hp,hp'⟩ := bridgeHit_interior h hD hη hd hr
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨p^Fintype.card ι,by positivity,fun a b ha hb l w hl hw he => ?_⟩
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  refine le_trans (le_of_eq (show p^Fintype.card ι = ∏ _i : ι, p by simp))
    (Finset.prod_le_prod₀ (fun _ _ => hp.le) ?_)
  intro i _
  exact hp' _ _ (ha i) (hb i) _ _ (hl i) (hw i) (by linarith [he i])

end OracleCount.PseudoRegular
