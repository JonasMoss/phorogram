module

public import LineThreshold.Enough

/-! # The threshold for the number of bins on ℝ and on [0,∞)

`line_not_enough`, `half_not_enough`: for every density in H¹ and every l, histograms with at most
l n^{1/3} bins have loss at least (1+η) times the least loss, with probability tending to one.
`line_enough`, `half_enough`: if the density is monotone for large |x|, and K_n/n^{1/3} → ∞, some
histogram with at most K_n bins has loss at most (1+δ) times the least loss. `line_threshold_iff`,
`half_threshold_iff`: the two parts as an equivalence. No moment of the density has to be finite. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
open LineRisk HalfRisk SharpRisk
variable {f p : ℝ → ℝ} {D : Set ℝ}

/-- A density that decreases far out satisfies the conditions for the tail. -/
theorem exists_tailOK (hp : SquareDensity p) {R : ℝ} (ha : AntitoneOn p (Ici R))
    (hc : ContinuousOn p (Ici 0)) : ∃ r, 0 ≤ r ∧ TailOK p r := by
  have h1 := le_max_left (2:ℝ) (2*R)
  have h2 := le_max_right (2:ℝ) (2*R)
  refine ⟨max 2 (2*R), by linarith, by linarith, ha.mono (Ici_subset_Ici.mpr (by linarith)),
    hc.mono (Ici_subset_Ici.mpr (by linarith)), fun x hx => ?_⟩
  have h3 : max 2 (2*R) ≤ x := hx
  exact tail_le hp ha (by linarith) (by linarith)

/-! ### The line -/

theorem line_splits (h : LineH1 f) (ht : MonoTails univ f) : Splits univ f := by
  obtain ⟨⟨R, hR⟩, ⟨R', hR'⟩⟩ := ht
  rw [univ_inter] at hR hR'
  have hc := lineH1_cont h
  obtain ⟨r, -, hr⟩ := exists_tailOK h.density hR hc.continuousOn
  obtain ⟨r', -, hr'⟩ := exists_tailOK (reflect_density h.density) (R := -R')
    (fun x hx y hy hxy => hR' (neg_le.mp (mem_Ici.mp hy)) (neg_le.mp (mem_Ici.mp hx))
      (neg_le_neg hxy)) (hc.comp continuous_neg).continuousOn
  intro δ hδ
  obtain ⟨b, h1, h2, hb⟩ := ((right_end h.density hr (subset_univ _) hδ).and
    ((left_end h.density hr' (subset_univ _) hδ).and (eventually_gt_atTop 0))).exists
  exact ⟨-b, b, by linarith, line_mid h (by linarith), h2, h1⟩

/-- **A fixed multiple of n^{1/3} bins is not enough on ℝ.** -/
theorem line_not_enough (h : LineH1 f) (l : ℝ) : ∃ η : ℝ, 0 < η ∧
    Likely (tailLaw f) fun n X => ∀ B : Bins, LineFit X B →
      (B.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * lineOracle f X ≤ lineLoss f X B := by
  simpa only [lineOracle_univ] using (line_setting h).not_enough l

theorem line_fit_iff (K : ℕ → ℕ) (δ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    (∃ B, LineFit X B ∧ KnotsIn univ B ∧ B.card ≤ K n ∧
      lineLoss f X B ≤ (1+δ) * lineKnotLoss f X univ) ↔
    ∃ B, LineFit X B ∧ B.card ≤ K n ∧ lineLoss f X B ≤ (1+δ) * lineOracle f X := by
  simp only [lineOracle_univ, KnotsIn, mem_univ, and_self, implies_true, true_and]

/-- **More than any multiple of n^{1/3} bins is enough on ℝ**, for monotone tails. -/
theorem line_enough (h : LineH1 f) (ht : MonoTails univ f) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Likely (tailLaw f) fun n X => ∃ B : Bins, LineFit X B ∧ B.card ≤ K n ∧
      lineLoss f X B ≤ (1 + δ) * lineOracle f X := by
  simpa only [line_fit_iff] using (line_setting h).enough (line_splits h ht) hK hδ

/-- **The threshold on ℝ.** -/
theorem line_threshold_iff (h : LineH1 f) (ht : MonoTails univ f) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely (tailLaw f) fun n X => ∃ B : Bins, LineFit X B ∧ B.card ≤ K n ∧
      lineLoss f X B ≤ (1 + δ) * lineOracle f X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  simpa only [line_fit_iff] using (line_setting h).threshold (line_splits h ht) K

/-! ### The half-line -/

theorem half_splits (h : HalfH1 f) (ht : MonoTails (Ici 0) f) : Splits (Ici 0) (cut f) := by
  obtain ⟨⟨R, hR⟩, -⟩ := ht
  have hc : ContinuousOn (cut f) (Ici 0) := (ext_cont h).continuousOn.congr fun x hx => by
    rw [cut_eq hx, HalfRisk.ext_eq hx]
  obtain ⟨r, hr0, hr⟩ := exists_tailOK h.density (R := max 0 R) (fun x hx y hy hxy => by
    have hx' := max_le_iff.mp (mem_Ici.mp hx)
    have hy' := max_le_iff.mp (mem_Ici.mp hy)
    rw [cut_eq hx'.1, cut_eq hy'.1]
    exact hR ⟨hx'.1, hx'.2⟩ ⟨hy'.1, hy'.2⟩ hxy) hc
  intro δ hδ
  obtain ⟨a, ha, h1⟩ := front_end (half_setting h) hδ
  obtain ⟨b, h2, hb⟩ := ((right_end h.density hr (Ici_subset_Ici.mpr hr0) hδ).and
    (eventually_gt_atTop a)).exists
  exact ⟨a, b, hb, half_mid h ha hb, h1 a ha le_rfl, h2⟩

/-- **A fixed multiple of n^{1/3} bins is not enough on [0,∞).** -/
theorem half_not_enough (h : HalfH1 f) (l : ℝ) : ∃ η : ℝ, 0 < η ∧
    Likely (halfLaw f) fun n X => ∀ B : Bins, HalfFit X B →
      (B.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * halfOracle f X ≤ halfLoss f X B := by
  obtain ⟨η, hη, h1⟩ := (half_setting h).not_enough l
  refine ⟨η, hη, ?_⟩
  rw [halfLaw_eq]
  refine h1.mono (Eventually.of_forall fun n X hX B hB hl => ?_)
  rw [halfOracle_eq, halfLoss_eq f hB]
  exact hX B hB.1 hl

theorem half_fit_iff (K : ℕ → ℕ) (δ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    (∃ B, LineFit X B ∧ KnotsIn (Ici 0) B ∧ B.card ≤ K n ∧
      lineLoss (cut f) X B ≤ (1+δ) * lineKnotLoss (cut f) X (Ici 0)) ↔
    ∃ B, HalfFit X B ∧ B.card ≤ K n ∧ halfLoss f X B ≤ (1+δ) * halfOracle f X := by
  refine exists_congr fun B => ?_
  rw [← and_assoc, ← halfFit_iff, halfOracle_eq]
  exact and_congr_right fun hB => by rw [halfLoss_eq f hB]

/-- **More than any multiple of n^{1/3} bins is enough on [0,∞)**, for a monotone tail. -/
theorem half_enough (h : HalfH1 f) (ht : MonoTails (Ici 0) f) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Likely (halfLaw f) fun n X => ∃ B : Bins, HalfFit X B ∧ B.card ≤ K n ∧
      halfLoss f X B ≤ (1 + δ) * halfOracle f X := by
  rw [halfLaw_eq]
  simpa only [half_fit_iff] using (half_setting h).enough (half_splits h ht) hK hδ

/-- **The threshold on [0,∞).** -/
theorem half_threshold_iff (h : HalfH1 f) (ht : MonoTails (Ici 0) f) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely (halfLaw f) fun n X => ∃ B : Bins, HalfFit X B ∧ B.card ≤ K n ∧
      halfLoss f X B ≤ (1 + δ) * halfOracle f X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  rw [halfLaw_eq]
  simpa only [half_fit_iff] using (half_setting h).threshold (half_splits h ht) K

end OracleCount.LineThreshold
