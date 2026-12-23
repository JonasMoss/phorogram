module

public import PhiFinite.RunClusters
public import PhiFinite.CorollaryCases

/-! # The two sides in the proof of Corollary 10

Part D of stage 5 in `oracle/notes/phi-law-finite.md`: the mean number of the knots with a short bin
on one side, a long bin on the other side and a large kink. The statements of the parts A, B and C
are hypotheses here. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- Lemma 8(c), `clusters_rare`. -/
def ClustersRare : Prop := ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (pairCount δ ρ d (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M))

/-- **Left.** The mean number of the points of `leftKnots` is small, with a measurable bound. -/
theorem left_mean (hT : TwinRare) (hC : CalmRare) (hR : TwinOfRunLeft) (hB : BinGeLeft)
    (hS : StartRare) (hCl : ClustersRare) {e Y τ ρ₁ ε : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hY : 0 < Y) (hτ : 0 < τ) (hρ₁ : 0 < ρ₁) (hρ₁1 : ρ₁ ≤ 1) (hε : 0 < ε) :
    ∃ ρ₀ δ₀ : ℝ, 0 < ρ₀ ∧ 0 < δ₀ ∧ ∀ (δ ρ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → ρ ≤ ρ₀ →
      Even M → 1 ≤ δ * M → (∀ k ∈ S, Odd k) → ∃ G : (ℕ → ℝ) → ℝ≥0∞, Measurable G ∧
        ∫⁻ g, G g ∂gaussLaw ≤ ENNReal.ofReal (3 * ε * (δ * M)) ∧
        ∀ g, ((leftKnots δ ρ ρ₁ τ Y g (pts (finCost δ e (wall δ e S M g) g) M)).card : ℝ≥0∞) ≤
          G g := by
  obtain ⟨ρ', hρ', hrun⟩ := hR e Y τ ρ₁ he he1 hY hτ hρ₁
  obtain ⟨ρ₂, hρ₂, hρl⟩ := small_all [ρ₁, ρ'] (by simp [hρ₁, hρ'])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hρl
  obtain ⟨d', δ₁, hd', hδ₁, hcl⟩ := hCl e ρ₂ ε he he1 hρ₂ (hρl.1.trans hρ₁1) hε
  obtain ⟨dₛ, δ₂, hdₛ, hδ₂, hst⟩ := hS e ρ₁ Y ε he he1 hρ₁ hY hε
  obtain ⟨d, hd, hdl⟩ := small_all [d', dₛ] (by simp [hd', hdₛ])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hdl
  obtain ⟨K, w, s, δ₃, hK, hw, hs, hδ₃, htw⟩ := hrun d hd
  have hc : 0 < √e/(2*Y) := by have := Real.sqrt_pos.2 he; positivity
  obtain ⟨d₂, δ₄, hd₂, hδ₄, hmark⟩ := mark_count hT hC hK hw hc hs (η := ε*ρ₁/12) (by positivity)
  obtain ⟨ρ₀, hρ₀, hρ₀l⟩ := small_all [ρ₂, w, d₂, 1] (by simp [hρ₂, hw, hd₂])
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, δ₄] (by simp [hδ₁, hδ₂, hδ₃, hδ₄])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hρ₀l hδl
  refine ⟨ρ₀, δ₀, hρ₀, hδ₀, fun δ ρ M S hδ hδ' hρ hM hl hSo => ?_⟩
  obtain ⟨G, hG, hG1, hG2⟩ := hmark δ ρ₁ M hδ (hδ'.trans hδl.2.2.2) hρ₁ hρ₁1 hl
  have hsite (g : ℕ → ℝ) : Site (wall δ e S M g) := wall_site hδ he hSo M g
  let E : Set (ℕ → ℝ) := {g | ∃ b, Site b ∧ ∃ p j : ℕ, Next (pts (finCost δ e b g) M) p j ∧
    δ * p ≤ dₛ ∧ ρ₁ ≤ δ * ((j:ℝ) - p) ∧ |MeshExcess.slope g p j| ≤ Y * √δ}
  let T := toMeasurable gaussLaw E
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTp : gaussLaw T ≤ ENNReal.ofReal ε := by
    rw [measure_toMeasurable]; exact hst δ M hδ (hδ'.trans hδl.2.1)
  have hPm : Measurable fun g =>
      (pairCount δ ρ₂ d' (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) :=
    (measurable_of_countable _).comp (pairCount_measurable δ e ρ₂ d' S M)
  refine ⟨fun g => T.indicator 1 g +
    (pairCount δ ρ₂ d' (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) + G g,
    ((measurable_one.indicator hTm).add hPm).add hG, ?_, fun g => ?_⟩
  · rw [lintegral_add_right _ hG, lintegral_add_right _ hPm, lintegral_indicator_one hTm]
    calc _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (ε*(δ*M)) +
          ENNReal.ofReal (12*(ε*ρ₁/12)/ρ₁*(δ*M)) :=
          add_le_add (add_le_add hTp (hcl δ M S hδ (hδ'.trans hδl.1) hM hl hSo)) hG1
      _ = ENNReal.ofReal (ε + ε*(δ*M) + ε*(δ*M)) := by
          rw [← ENNReal.ofReal_add hε.le (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hl hε.le])
  · set c := finCost δ e (wall δ e S M g) g with hcdef
    set A := leftKnots δ ρ ρ₁ τ Y g (pts c M) with hA
    have hA' : ∀ p ∈ A, ∃ i j, LeftCase δ ρ ρ₁ τ Y g (pts c M) i p j :=
      fun p hp => mem_leftKnots hp
    obtain ⟨B, D, hBA, hDA, h1, h2, h3, h4⟩ := left_split (c := c) (M := M) (A := A) (δ := δ)
      (ρ := ρ₂) (d := d) fun p hp => by
        obtain ⟨i, j, k1, k2, k3, k4, -⟩ := hA' p hp
        exact ⟨i, j, k1, k2, k3.trans_le (hρ.trans hρ₀l.1), hρl.1.trans k4⟩
    have h5 : (B.card : ℝ≥0∞) ≤ T.indicator 1 g := by
      rcases B.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
      · rw [h0]; simp
      obtain ⟨i, j, k1, k2, k3, k4, k5, k6, k7, -⟩ := hA' p (hBA hp)
      have hgT : g ∈ T := subset_toMeasurable _ _
        ⟨_, hsite g, p, j, k2, (h3 p hp).trans hdl.2, k4, k7⟩
      rw [indicator_of_mem hgT, Pi.one_apply]
      exact_mod_cast h2
    have h6 : (D.card : ℝ≥0∞) ≤ G g := by
      refine hG2 g D (fun p hp => ?_) (fun p hp q hq hpq => ?_) fun p hp => ?_
      · obtain ⟨i, j, k1, -⟩ := hA' p (hDA hp)
        exact pts_le k1.2.1
      · obtain ⟨i, j, k1, k2, -, k4, -⟩ := hA' p (hDA hp)
        obtain ⟨i', j', k1', -⟩ := hA' q (hDA hq)
        exact spaced_right hδ k1'.2.1 k2 k4 hpq
      · obtain ⟨i, j, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hA' p (hDA hp)
        obtain ⟨a, ha, h7, h8⟩ := h4 p hp
        have k9 : δ * ((j:ℝ) - p) ≤ Y := by
          have : (i:ℝ) ≤ p := by exact_mod_cast k1.2.2.1.le
          exact le_trans (by gcongr) k5
        have k10 := k3.le.trans hρ
        refine or_iff_not_imp_left.2 fun hcalm => ⟨i, p, k1.2.2.1.le, k10.trans hρ₀l.2.2.2, ?_,
          k10.trans hρ₀l.2.2.1, ?_⟩
        · exact hB hδ he he1 (hsite g) g k1 k2 k9
        · exact htw δ M _ g a i p j hδ (hδ'.trans hδl.2.2.1) (hsite g) k1 k2 k4 k9 k6 k7 k8 ha
            h7 (k10.trans hρ₀l.2.1) (fun x y k l m => (h8 x y k l m).trans_le hρl.2)
            (not_not.1 hcalm)
    have h7 := pairCount_mono hdl.1 δ ρ₂ (pts c M)
    calc (A.card : ℝ≥0∞) ≤ ((B.card + pairCount δ ρ₂ d' (pts c M) + D.card : ℕ) : ℝ≥0∞) := by
          exact_mod_cast h1.trans (by omega)
      _ = (B.card : ℝ≥0∞) + (pairCount δ ρ₂ d' (pts c M) : ℝ≥0∞) + D.card := by push_cast; rfl
      _ ≤ _ := add_le_add (add_le_add h5 le_rfl) h6

/-- **Right.** The mean number of the points of `rightKnots` is small, with a measurable bound. -/
theorem right_mean (hT : TwinRare) (hC : CalmRare) (hR : TwinOfRunRight) (hB : BinGeRight)
    (hS : FinishRare) (hCl : ClustersRare) {e Y τ ρ₁ ε : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hY : 0 < Y) (hτ : 0 < τ) (hρ₁ : 0 < ρ₁) (hρ₁1 : ρ₁ ≤ 1) (hε : 0 < ε) :
    ∃ ρ₀ δ₀ : ℝ, 0 < ρ₀ ∧ 0 < δ₀ ∧ ∀ (δ ρ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → ρ ≤ ρ₀ →
      Even M → 1 ≤ δ * M → (∀ k ∈ S, Odd k) → ∃ G : (ℕ → ℝ) → ℝ≥0∞, Measurable G ∧
        ∫⁻ g, G g ∂gaussLaw ≤ ENNReal.ofReal (3 * ε * (δ * M)) ∧
        ∀ g, ((rightKnots δ ρ ρ₁ τ Y g (pts (finCost δ e (wall δ e S M g) g) M)).card : ℝ≥0∞) ≤
          G g := by
  obtain ⟨ρ', hρ', hrun⟩ := hR e Y τ ρ₁ he he1 hY hτ hρ₁
  obtain ⟨ρ₂, hρ₂, hρl⟩ := small_all [ρ₁, ρ'] (by simp [hρ₁, hρ'])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hρl
  obtain ⟨d', δ₁, hd', hδ₁, hcl⟩ := hCl e ρ₂ ε he he1 hρ₂ (hρl.1.trans hρ₁1) hε
  obtain ⟨dₛ, δ₂, hdₛ, hδ₂, hst⟩ := hS e ρ₁ Y ε he he1 hρ₁ hY hε
  obtain ⟨d, hd, hdl⟩ := small_all [d', dₛ] (by simp [hd', hdₛ])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hdl
  obtain ⟨K, w, s, δ₃, hK, hw, hs, hδ₃, htw⟩ := hrun d hd
  have hc : 0 < √e/(2*Y) := by have := Real.sqrt_pos.2 he; positivity
  obtain ⟨d₂, δ₄, hd₂, hδ₄, hmark⟩ := mark_count hT hC hK hw hc hs (η := ε*ρ₁/12) (by positivity)
  obtain ⟨ρ₀, hρ₀, hρ₀l⟩ := small_all [ρ₂, w, d₂, 1] (by simp [hρ₂, hw, hd₂])
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, δ₄] (by simp [hδ₁, hδ₂, hδ₃, hδ₄])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hρ₀l hδl
  refine ⟨ρ₀, δ₀, hρ₀, hδ₀, fun δ ρ M S hδ hδ' hρ hM hl hSo => ?_⟩
  obtain ⟨G, hG, hG1, hG2⟩ := hmark δ ρ₁ M hδ (hδ'.trans hδl.2.2.2) hρ₁ hρ₁1 hl
  have hsite (g : ℕ → ℝ) : Site (wall δ e S M g) := wall_site hδ he hSo M g
  let E : Set (ℕ → ℝ) := {g | ∃ b, Site b ∧ ∃ i p : ℕ, Next (pts (finCost δ e b g) M) i p ∧
    δ * ((M:ℝ) - p) ≤ dₛ ∧ ρ₁ ≤ δ * ((p:ℝ) - i) ∧ |MeshExcess.slope g i p| ≤ Y * √δ}
  let T := toMeasurable gaussLaw E
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTp : gaussLaw T ≤ ENNReal.ofReal ε := by
    rw [measure_toMeasurable]; exact hst δ M hδ (hδ'.trans hδl.2.1)
  have hPm : Measurable fun g =>
      (pairCount δ ρ₂ d' (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) :=
    (measurable_of_countable _).comp (pairCount_measurable δ e ρ₂ d' S M)
  refine ⟨fun g => T.indicator 1 g +
    (pairCount δ ρ₂ d' (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) + G g,
    ((measurable_one.indicator hTm).add hPm).add hG, ?_, fun g => ?_⟩
  · rw [lintegral_add_right _ hG, lintegral_add_right _ hPm, lintegral_indicator_one hTm]
    calc _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (ε*(δ*M)) +
          ENNReal.ofReal (12*(ε*ρ₁/12)/ρ₁*(δ*M)) :=
          add_le_add (add_le_add hTp (hcl δ M S hδ (hδ'.trans hδl.1) hM hl hSo)) hG1
      _ = ENNReal.ofReal (ε + ε*(δ*M) + ε*(δ*M)) := by
          rw [← ENNReal.ofReal_add hε.le (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hl hε.le])
  · set c := finCost δ e (wall δ e S M g) g with hcdef
    set A := rightKnots δ ρ ρ₁ τ Y g (pts c M) with hA
    have hA' : ∀ p ∈ A, ∃ i j, RightCase δ ρ ρ₁ τ Y g (pts c M) i p j :=
      fun p hp => mem_rightKnots hp
    obtain ⟨B, D, hBA, hDA, h1, h2, h3, h4⟩ := right_split (c := c) (M := M) (A := A) (δ := δ)
      (ρ := ρ₂) (d := d) fun p hp => by
        obtain ⟨i, j, k1, k2, k3, k4, -⟩ := hA' p hp
        exact ⟨i, j, k1, k2, k3.trans_le (hρ.trans hρ₀l.1), hρl.1.trans k4⟩
    have h5 : (B.card : ℝ≥0∞) ≤ T.indicator 1 g := by
      rcases B.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
      · rw [h0]; simp
      obtain ⟨i, j, k1, k2, k3, k4, k5, k6, k7, -⟩ := hA' p (hBA hp)
      have hgT : g ∈ T := subset_toMeasurable _ _
        ⟨_, hsite g, i, p, k1, (h3 p hp).trans hdl.2, k4, k6⟩
      rw [indicator_of_mem hgT, Pi.one_apply]
      exact_mod_cast h2
    have h6 : (D.card : ℝ≥0∞) ≤ G g := by
      refine hG2 g D (fun p hp => ?_) (fun p hp q hq hpq => ?_) fun p hp => ?_
      · obtain ⟨i, j, k1, -⟩ := hA' p (hDA hp)
        exact pts_le k1.2.1
      · obtain ⟨i, j, k1, k2, -, k4, -⟩ := hA' q (hDA hq)
        obtain ⟨i', j', k1', -⟩ := hA' p (hDA hp)
        exact spaced_left hδ k1'.2.1 k1 k4 hpq
      · obtain ⟨i, j, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hA' p (hDA hp)
        obtain ⟨a, ha, h7, h8⟩ := h4 p hp
        have k9 : δ * ((p:ℝ) - i) ≤ Y := by
          have : (p:ℝ) ≤ j := by exact_mod_cast k2.2.2.1.le
          exact le_trans (by gcongr) k5
        have k10 := k3.le.trans hρ
        refine or_iff_not_imp_left.2 fun hcalm => ⟨p, j, le_rfl, by simp, ?_,
          k10.trans hρ₀l.2.2.1, ?_⟩
        · exact hB hδ he he1 (hsite g) g k1 k2 k9
        · exact htw δ M _ g i p j a hδ (hδ'.trans hδl.2.2.1) (hsite g) k1 k2 k4 k9 k6 k7 k8 ha
            h7 (k10.trans hρ₀l.2.1) (fun x y k l m => (h8 x y k l m).trans_le hρl.2)
            (not_not.1 hcalm)
    have h7 := pairCount_mono hdl.1 δ ρ₂ (pts c M)
    calc (A.card : ℝ≥0∞) ≤ ((B.card + pairCount δ ρ₂ d' (pts c M) + D.card : ℕ) : ℝ≥0∞) := by
          exact_mod_cast h1.trans (by omega)
      _ = (B.card : ℝ≥0∞) + (pairCount δ ρ₂ d' (pts c M) : ℝ≥0∞) + D.card := by push_cast; rfl
      _ ≤ _ := add_le_add (add_le_add h5 le_rfl) h6

end OracleCount.PhiFinite
