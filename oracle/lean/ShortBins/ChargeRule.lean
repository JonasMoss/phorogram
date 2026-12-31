import ShortBins.Lose
import ShortBins.Main
import Mathlib.Tactic

/-! # The charge on the short bins on one sample, and in mean -/

open MeasureTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open ClosePair GeneralPilot SharpRisk BinNumber CountCurve FrequencyRule Penalised

variable {n : ℕ} {f : ℝ → ℝ} {w F M s τ u a η : ℝ} {X : Fin n → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : (Fin n → ℝ) → Numbers w}

/-- The number of bins K minimises the training score plus twice the part of the bins of width at
most 1/n. This uses the sample only. -/
structure ChargedChoice (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : (Fin n → ℝ) → Numbers w) : Prop where
  meas : ∀ k, MeasurableSet {X | K X = k}
  best : ∀ X k, score X (cutBins (c (K X) X)) + 2*shortPart X (c (K X) X) ≤
    score X (cutBins (c k X)) + 2*shortPart X (c k X)

/-- **Most samples are tame.** -/
theorem tame_prob (hn : 0 < n) (h : H1Density f) (hF0 : 0 ≤ F) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F)
    {t : ℕ} (ht : 0 < t) (hη : 0 ≤ η) : ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (∀ X, X ∉ E → Tame f t (2*η) X) ∧
      (sampleLaw f n).real E ≤ n*(2*Real.exp 1*F/t)^t + 2*Real.exp (-2*n*η^2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : NeZero n := ⟨hn.ne'⟩
  have hD := h.dens
  have := hD.prob
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx => by rw [ext_eq hx]; exact hF x hx
  let U : Set (Fin n → ℝ) := (⋃ i ∈ range n, {X | t ≤ pts X ((i:ℝ)/n) (((i:ℝ)+2)/n)}) ∪
    {X | η < discrepancy (densLaw (ext f)) X}
  have := sampleLaw_prob h n
  refine ⟨toMeasurable (sampleLaw f n) U, measurableSet_toMeasurable _ _, fun X hX => ⟨?_, ?_⟩, ?_⟩
  · intro a b h0 h1 h2 h3
    rcases h1.eq_or_lt with rfl | hab
    · rw [pts_empty]; positivity
    by_contra hc
    push Not at hc
    refine hX (subset_toMeasurable _ _ (.inl ?_))
    have hna : 0 ≤ a*n := by positivity
    have g1 := Nat.floor_le hna
    have g2 := Nat.lt_floor_add_one (a*n)
    refine mem_biUnion (x := ⌊a*n⌋₊) (Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)) ?_
    · rw [Nat.floor_lt hna]; exact mul_lt_of_lt_one_left hn' (by linarith)
    · have g3 : (t:ℕ) ≤ pts X a b := by exact_mod_cast hc.le
      refine g3.trans (pts_mono ?_ ?_)
      · rw [div_le_iff₀ hn']; exact g1
      · have : b*n ≤ a*n + 1 := by
          have := mul_le_mul_of_nonneg_right h3 hn'.le
          rw [one_div_mul_cancel hn'.ne'] at this; linarith
        rw [le_div_iff₀ hn']; linarith
  · intro a b h0 h1 h2
    have hd : discrepancy (densLaw (ext f)) X ≤ η := by
      by_contra hc
      exact hX (subset_toMeasurable _ _ (.inr (not_le.mp hc)))
    have e : massErr f X a b = massErr (ext f) X a b := by
      rw [massErr, massErr, CountCurve.prim_ext ⟨h0.trans h1, h2⟩, CountCurve.prim_ext ⟨h0, h1.trans h2⟩]
    have g1 := abs_le.mp (gap_le hD (X := X) h0 (h1.trans h2))
    have g2 := abs_le.mp (gap_le hD (X := X) (h0.trans h1) h2)
    rw [e, err_eq h1, abs_le]; constructor <;> linarith
  · rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · have h1 (i : ℕ) : (sampleLaw f n).real {X | t ≤ pts X ((i:ℝ)/n) (((i:ℝ)+2)/n)} ≤
          (2*Real.exp 1*F/t)^t := by
        rw [← law_eq h n]
        refine (many (densLaw (ext f)) (law_bin_le hF0 hF' ((i:ℝ)/n) (((i:ℝ)+2)/n) (by gcongr; linarith)) ht).trans
          (le_of_eq ?_)
        congr 1; field_simp; ring
      refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans_eq ?_)
      rw [card_range, nsmul_eq_mul]
    · rw [← law_eq h n]; exact dkw (densLaw (ext f)) hη

/-- What the charge leaves out. -/
def left (f : ℝ → ℝ) (X : Fin n → ℝ) {k : ℕ} (d : Fin (k+1) → ℝ) : ℝ :=
  gapOf f X (cutBins d)/2 - shortPart X d

theorem ChargedChoice.compare (hK : ChargedChoice c K) (X : Fin n → ℝ) (o : Numbers w) :
    listLoss f c (K X) X ≤ listLoss f c o X + 2*(left f X (c (K X) X) - left f X (c o X)) := by
  have := hK.best X o
  unfold left gapOf listLoss
  linarith

/-- **The regret on a tame sample.** -/
theorem ChargedChoice.regret (hK : ChargedChoice c K) {δ : ℝ} (hn : 0 < n) (h : H1Density f) (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hw : 0 < w) (hwn : w ≤ 1/n) (hu1 : 1 ≤ u) (hu : (n:ℝ)^2*w ≤ u)
    (hX : Tame f M s X) (hM : 1 ≤ M) (hMn : 4*M ≤ n) (hs : 4*s ≤ 1) (hτ : τ ≤ 1) (hc : Fits w τ c)
    (hδ : 2*(2*M*s + F*M/n)*((16+8*F)*(u*M)) ≤ δ) (hδ1 : δ ≤ 1/2) (o : Numbers w) :
    listLoss f c (K X) X ≤ listLoss f c o X + 4*δ*(1 + listLoss f c o X) := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hX.close 0 0 le_rfl le_rfl zero_le_one)
  have key (k : Numbers w) : 2*|left f X (c k X)| ≤ δ*(1 + listLoss f c k X) := by
    have h1 := charge_err hn h hF0 hF hX ((hc.near k X).wide.cuts hw)
    have h2 := many_lose hn h hF0 hF hw hwn hu1 hu hX hM hMn hs hτ (hc.near k X) k.2.2
    have h0 : 0 ≤ listLoss f c k X := histLoss_nonneg _ _ _
    calc _ ≤ 2*((2*M*s + F*M/n)*((16+8*F)*(u*M)*(1 + listLoss f c k X))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) zero_le_two
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2*(2*M*s + F*M/n)*((16+8*F)*(u*M))*(1 + listLoss f c k X) := by ring
      _ ≤ _ := by gcongr
  have h1 := hK.compare (f := f) X o
  have h2 := key (K X)
  have h3 := key o
  have h4 := le_abs_self (left f X (c (K X) X))
  have h5 := neg_abs_le (left f X (c o X))
  have h0 : 0 ≤ listLoss f c o X := histLoss_nonneg _ _ _
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  set A := listLoss f c (K X) X
  set B := listLoss f c o X
  have h6 : A*(1-δ) ≤ B + δ*(2+B) := by nlinarith
  have h7 : B + δ*(2+B) ≤ (B + 4*δ*(1+B))*(1-δ) := by nlinarith [mul_nonneg hδ0 h0, mul_nonneg hδ0 (sub_nonneg.mpr hδ1), mul_nonneg (mul_nonneg hδ0 h0) (sub_nonneg.mpr hδ1)]
  exact le_of_mul_le_mul_right (h6.trans h7) (by linarith)

/-- **The rule with the charge in mean, at one n.** -/
theorem ChargedChoice.mean (hK : ChargedChoice c K) {δ p l : ℝ} (hn : 0 < n) (h : H1Density f) (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hw : 0 < w) (hwn : w ≤ 1/n) (hw1 : w ≤ 1) (hu1 : 1 ≤ u)
    (hu : (n:ℝ)^2*w ≤ u) (hM : 1 ≤ M) (hMn : 4*M ≤ n) (hs : 4*s ≤ 1) (hτ : τ ≤ 1) (hc : Fits w τ c)
    (hδ : 2*(2*M*s + F*M/n)*((16+8*F)*(u*M)) ≤ δ) (hδ1 : δ ≤ 1/2) (hδ0 : 0 ≤ δ)
    (ha : ∀ {k : ℕ} (X : Fin n → ℝ) (d : Fin (k+1) → ℝ), 0 < k → WideCuts w d → a/k^2 ≤ histLoss f X (cutBins d))
    (hbig : 2*((16+8*F)*(u*M)) < n) (hl1 : l ≤ 1) (hl : l*(2*((16+8*F)*(u*M)))^2 ≤ a) (hl0 : 0 ≤ l)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hT : ∀ X, X ∉ E → Tame f M s X)
    (hp : (sampleLaw f n).real E ≤ p) :
    ∫ X, listLoss f c (K X) X ∂sampleLaw f n ≤ (1+4*δ)*(∫ X, hindsight f c X ∂sampleLaw f n) + 4*δ +
      4*(n+F)*p ∧ l*(1-p) ≤ ∫ X, hindsight f c X ∂sampleLaw f n := by
  have := sampleLaw_prob h n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let o : Numbers w := ⟨1, le_rfl, by simpa using hw1⟩
  have i1 := hind_int h hw hw1 hc
  have i2 : Integrable (fun X => listLoss f c (K X) X) (sampleLaw f n) := by
    obtain ⟨M', hM'⟩ := los_bound h hw one_pos hc
    refine Integrable.of_bound (choice_meas hK.meas h hw hc).aestronglyMeasurable M' (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ listLoss f c (K X) X from histLoss_nonneg _ _ _)]
    have := hM' (K X) X
    rwa [los, div_one] at this
  have iE : Integrable (E.indicator fun _ => (1:ℝ)) (sampleLaw f n) := (integrable_const 1).indicator hE
  have eE : ∫ X, E.indicator (fun _ => (1:ℝ)) X ∂sampleLaw f n = (sampleLaw f n).real E := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  have h0 (X : Fin n → ℝ) : 0 ≤ hindsight f c X := by
    obtain ⟨j, hj⟩ := hindsight_attained (f := f) (c := c) hw X o
    rw [← hj]; exact histLoss_nonneg _ _ _
  constructor
  · have h1 := integral_mono i2 (((i1.const_mul (1+4*δ)).add (integrable_const (4*δ))).add
      (iE.const_mul (4*(n+F)))) fun X => by
        obtain ⟨j, hj⟩ := hindsight_attained (f := f) (c := c) hw X o
        simp only [Pi.add_apply]
        by_cases hX : X ∈ E
        · rw [Set.indicator_of_mem hX, mul_one]
          have g1 := hK.compare (f := f) X j
          have g2 := (abs_le.mp (charge_crude (X := X) hn h hF0 hF ((hc.near (K X) X).wide.cuts hw))).2
          have g3 := (abs_le.mp (charge_crude (X := X) hn h hF0 hF ((hc.near j X).wide.cuts hw))).1
          have g4 := h0 X
          rw [← hj] at g4 ⊢
          unfold left at g1
          nlinarith [mul_nonneg hδ0 g4]
        · rw [Set.indicator_of_notMem hX, mul_zero, add_zero, ← hj]
          have := hK.regret hn h hF0 hF hw hwn hu1 hu (hT X hX) hM hMn hs hτ hc hδ hδ1 j
          linarith
    simp only [Pi.add_apply] at h1
    rw [integral_add (f := fun X => (1+4*δ)*hindsight f c X + 4*δ)
        (g := fun X => 4*(n+F)*E.indicator (fun _ => (1:ℝ)) X)
        ((i1.const_mul _).add (integrable_const _)) (iE.const_mul _),
      integral_add (i1.const_mul _) (integrable_const _), integral_const_mul (1+4*δ),
      integral_const_mul (4*(n+F)), eE] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans ?_
    gcongr
  · have h1 := integral_mono ((integrable_const l).sub (iE.const_mul l)) i1 fun X => by
      simp only [Pi.sub_apply]
      by_cases hX : X ∈ E
      · rw [Set.indicator_of_mem hX]; linarith [h0 X]
      · rw [Set.indicator_of_notMem hX, mul_zero, sub_zero]
        obtain ⟨j, hj⟩ := hindsight_attained (f := f) (c := c) hw X o
        rw [← hj]
        rcases le_or_gt 1 (listLoss f c j X) with g | g
        · linarith
        have g2 := many_lose hn h hF0 hF hw hwn hu1 hu (hT X hX) hM hMn hs hτ (hc.near j X) j.2.2
        have hB : 0 < (16+8*F)*(u*M) := by positivity
        have g3 : min ((j:ℕ):ℝ) n ≤ 2*((16+8*F)*(u*M)) := by
          refine g2.trans ?_
          change (16+8*F)*(u*M)*(1+listLoss f c j X) ≤ _
          nlinarith
        have g4 : ((j:ℕ):ℝ) ≤ 2*((16+8*F)*(u*M)) := by
          rcases min_le_iff.mp g3 with g | g
          · exact g
          · linarith
        have hj1 : (0:ℝ) < (j:ℕ) := by exact_mod_cast j.2.1
        refine le_trans ?_ (ha X (c j X) j.2.1 (hc.near j X).wide)
        rw [le_div_iff₀ (by positivity)]
        exact le_trans (by gcongr) hl
    simp only [Pi.sub_apply] at h1
    rw [integral_sub (integrable_const _) (iE.const_mul _), integral_const_mul, eE] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    refine le_trans ?_ h1
    nlinarith

end OracleCount.ShortBins
