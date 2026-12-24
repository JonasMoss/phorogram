module
public import HaarRisk.DictBound
public import HaarRisk.Fractions
public import HaarRisk.DictOracle
import Mathlib.Tactic

/-! The finite split-dictionary obstruction. Both split selection and
pruning can be optimized after the entire sample is observed. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk AlmostSure

private theorem dict_parameters {K A d : ℝ} (hK : 0 < K) (hA : 0 < A) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 1 ≤ z → ∃ k s : ℝ,
      K*z^2 ≤ k ∧ 0 < k ∧ 0 < s ∧ s ≤ d ∧ k*s = c/z^10 ∧
      k*s ≤ 1/2 ∧ A*s^(5/6:ℝ) = 4*k*s := by
  let H := K+A+A/d+A^2
  have hH : 0 < H := by unfold H; positivity
  refine ⟨(A/4)^6/H^5,by positivity,fun z hz => ?_⟩
  have hz0 : 0 < z := by linarith
  let k := H*z^2
  have hkH : H ≤ k := le_mul_of_one_le_right hH.le (one_le_pow₀ hz)
  have hk := hH.trans_le hkH
  have hd' : 0 < A/d := by positivity
  have hAk : A ≤ k := by unfold H at hkH; nlinarith
  have hdk : A/d ≤ k := by unfold H at hkH; nlinarith
  have h2k : A^2 ≤ k := by unfold H at hkH; linarith
  let x := A/(4*k)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*k)).mpr (by linarith)
  have hxd : x ≤ d := (div_le_iff₀ (by positivity : 0 < 4*k)).mpr
    (by nlinarith [(div_le_iff₀ hd).mp hdk])
  refine ⟨k,x^6,mul_le_mul_of_nonneg_right (show K ≤ H by unfold H; nlinarith)
    (sq_nonneg _),hk,by positivity,(pow_le_of_le_one hx.le hx1 (by decide)).trans hxd,?_,?_,?_⟩
  · unfold x k; field_simp
  · have h6 : x^6 ≤ x^2 := pow_le_pow_of_le_one hx.le hx1 (by decide)
    have he : k*x^2 = A^2/(16*k) := by unfold x; field_simp; norm_num
    refine (mul_le_mul_of_nonneg_left h6 hk.le).trans (he.le.trans ?_)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · rw [← Real.rpow_natCast_mul hx.le,show (↑(6:ℕ):ℝ)*(5/6) = ↑(5:ℕ) by norm_num,
      Real.rpow_natCast]
    unfold x
    field_simp

variable {f : ℝ → ℝ}

/-- A simultaneous inequality on a common event of failure probability O(n⁻²).
The coefficient depends only on the density. Sample size thresholds may
depend on q and the balance bound. -/
theorem dictionary_sure (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) (η : ℝ), 0 < η →
    ∀ D : ℕ → ℝ → ℝ → Finset ℝ, (∀ n l r, (D n l r).card ≤ q) →
    Sure f fun n X => ∀ T : Tree, T.Valid η 0 1 → T.Allowed (D n) 0 1 →
      sharpC*J f + c/((q:ℝ)+1)^10 ≤ widthScale n^2 * lossOf f X (T.bins 0 1) := by
  obtain ⟨u,v,d,A,hu,huv,hv,hd,hA,hfd,hp⟩ := localized_price hf hne
  have hC : 0 ≤ sharpC*J f := mul_nonneg sharpC_nonneg (J_pos hf hne).le
  obtain ⟨K,hK,hb⟩ := dict_budget hf hC hu huv hv hd hfd
  obtain ⟨c,hc,par⟩ := dict_parameters hK hA hd
  refine ⟨c,hc,fun q η hη D hD => ?_⟩
  obtain ⟨k,s,hk',hk,hs,hsd,he,hsmall,hgain⟩ := par ((q:ℝ)+1) (by simp)
  rw [← he]
  obtain ⟨τ,hτ,htr⟩ := dict_truncate hf hη (mul_pos hk hs)
  have hprice := hp s hs hsd (k*s/2) (by positivity)
  apply (hprice.and (hb q η τ hη hτ D hD)).mono
  filter_upwards [htr,scale_top.eventually_gt_atTop 0] with n hn hm X hx T ht ha
  obtain ⟨U,hU,hw,hl⟩ := hn T ht
  have hu' := hU.dict_valid ht
  by_contra! hbad
  have hr := hl X
  have hcnt := (hx.2 U hu' (hU.allowed ha) hw (by linarith)).trans
    (mul_le_mul_of_nonneg_right hk' hm.le)
  have h := hx.1 _ hu'.bins_free
  rw [← scale_cube,hgain] at h
  unfold pricedList at hcnt
  linarith only [h,mul_le_mul_of_nonneg_left hcnt hs.le,
    mul_le_mul_of_nonneg_right hr hm.le,mul_lt_mul_of_pos_right hbad hm,
    show 0 < k*s*widthScale n by positivity]

/-- Even the oracle taking the infimum over all legal finite trees
has an eventual gap almost surely and in expected scaled loss. -/
theorem dictionary_obstruction (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) (η : ℝ), 0 < η →
    ∀ D : ℕ → ℝ → ℝ → Finset ℝ, (∀ n l r, (D n l r).card ≤ q) →
    let δ := c/((q:ℝ)+1)^10
    (∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, sharpC*J f + δ ≤ dictLoss f (first n ω) (D n) η) ∧
    ∀ᶠ n in atTop, sharpC*J f + δ/2 ≤ ∫ X, dictLoss f X (D n) η ∂sampleLaw f n := by
  obtain ⟨c,hc,h⟩ := dictionary_sure hf hne
  refine ⟨c,hc,fun q η hη D hD => ?_⟩
  exact dict_transfer hf D (mul_nonneg sharpC_nonneg (J_pos hf hne).le)
    (by positivity) (h q η hη D hD)

/-- Exact fractions. No externally imposed balance or depth restriction.
The zero balance argument in dictLoss only requires strictly interior cuts. -/
theorem finite_dictionary_gap (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Ioo (0:ℝ) 1) →
    let δ := c/((S.card:ℝ)+1)^10
    (∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop,
      sharpC*J f + δ ≤ dictLoss f (first n ω) (fractionCuts S) 0) ∧
    ∀ᶠ n in atTop, sharpC*J f + δ/2 ≤ ∫ X, dictLoss f X (fractionCuts S) 0 ∂sampleLaw f n := by
  obtain ⟨c,hc,h⟩ := dictionary_sure hf hne
  refine ⟨c,hc,fun S hs => ?_⟩
  obtain ⟨η,hη,hv⟩ := fraction_balance S hs
  have hS := h S.card η hη (fun _ => fractionCuts S) (fun _ _ _ => Finset.card_image_le)
  refine dict_transfer hf (fun _ => fractionCuts S) (η := 0)
    (mul_nonneg sharpC_nonneg (J_pos hf hne).le) (by positivity) ?_
  exact hS.mono (Eventually.of_forall fun n X hn T _ ht => hn T (hv T 0 1 zero_lt_one ht) ht)

/-- Nearest-site rounding, with one grid step left on either side.
For a G-cell grid take h = 1/G. Resolution may grow arbitrarily fast. -/
theorem rounded_dictionary_gap (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Ioo (0:ℝ) 1) →
    ∀ h : ℕ → ℝ, (∀ n, 0 < h n) →
    let δ := c/((S.card:ℝ)+1)^10
    (∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop,
      sharpC*J f + δ ≤ dictLoss f (first n ω) (roundedCuts S (h n)) 0) ∧
    ∀ᶠ n in atTop, sharpC*J f + δ/2 ≤ ∫ X, dictLoss f X (roundedCuts S (h n)) 0 ∂sampleLaw f n := by
  obtain ⟨c,hc,H⟩ := dictionary_sure hf hne
  refine ⟨c,hc,fun S hs h hh => ?_⟩
  obtain ⟨η,hη,hv⟩ := rounded_balance S hs
  have hS := H S.card η hη (fun n => roundedCuts S (h n)) (fun n => rounded_card S (h n))
  refine dict_transfer hf (fun n => roundedCuts S (h n)) (η := 0)
    (mul_nonneg sharpC_nonneg (J_pos hf hne).le) (by positivity) ?_
  exact hS.mono (Eventually.of_forall fun n X hn T _ ht =>
    hn T (hv _ (hh n) T 0 1 zero_lt_one ht) ht)

end OracleCount.HaarRisk
