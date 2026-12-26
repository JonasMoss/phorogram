module

public import RegularSecond.LineFormula.FarVar

/-! # The Gaussian maximum over the nodes, by that over a list -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineH1
open LineFormula Upper Noise Maxima Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- The near form is the whole form minus the far one. -/
theorem form_near {n : ℕ} {l : ℝ} {R : ℕ} {P : Finset ℝ} {G : ℝ × ℝ} (hC : Cut f n l P G)
    (w : Finset P → ℝ) : gForm ((nearFam f n l R G).gA (dlaw f) P n) 0 w =
      gForm (matG f n l P G) 0 w - gForm ((farFam f n l R G).gA (dlaw f) P n) 0 w := by
  have hp : IsProbabilityMeasure (dlaw f) := (weak hΩ hf).isProbability
  rw [Fam.gForm_gA (dlaw f) n hC.near w, Fam.gForm_gA (dlaw f) n hC.far w, matG,
    Fam.gForm_gA (dlaw f) n hC.good w]
  have := Finset.sum_sdiff (Finset.filter_subset _ _ : nearJ f n l R G ⊆ heavyF f n l G.1 G.2)
    (f := fun j => 1 / (n ^ 2 * G.1) * ((gridFam f n l G.1 G.2).inc (gcd' (dlaw f) P n w) j ^ 2 -
      n * (dlaw f).real (cell G.1 G.2 j) * (1 - (dlaw f).real (cell G.1 G.2 j))))
  exact eq_sub_of_add_eq' this

/-- **The maximum over the nodes.** -/
theorem node_gauss {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) : ∃ ω > (0:ℝ), ω ≤ 1 / 4 ∧ ∃ T > (0:ℝ),
    ∃ K > (0:ℕ), ∃ η > (0:ℝ), ∃ R₂ > (0:ℝ), ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R →
    ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 0 < l → l ≤ lineCount f' n * √(lineCount f' n) →
    ∀ P : Finset ℝ, (∀ k < K, Cut f n l P (refG f' T n k)) → ∀ 𝒩 S : Finset (ℝ × ℝ),
    (∀ G ∈ 𝒩, Win f' n ω G.1 ∧ Cut f n l P G) → (∀ G ∈ S, Win f' n ω G.1 ∧ Cut f n l P G) →
    (S.card:ℝ) ≤ lineCount f' n ^ 2 → (𝒩.card:ℝ) ≤ lineCount f' n ^ A →
    (∀ G ∈ 𝒩, ∃ G' ∈ S, ∀ x ∈ Icc (-R₂) R₂, |LineFormula.phase G.1 G.2 G'.1 G'.2 x| ≤ η ∧
      |LineFormula.phase G'.1 G'.2 G.1 G.2 x| ≤ η) →
    (normalLaw (Finset P)).real {w | ∃ G ∈ 𝒩, (lev (lineCount f' n) S.card + ε) *
      lineScale f f' n < -gForm ((nearFam f n l R G).gA (dlaw f) P n) 0 w} ≤ ε := by
  have hp : IsProbabilityMeasure (dlaw f) := (weak hΩ hf).isProbability
  set q := 1 + √(∫ t, f' t ^ 2)
  have hq : 0 < q := by positivity
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨ω₁, hω₁, hω₁', T, hT, K, hK, H1⟩ := gauss_upper hΩ hf hε3
  obtain ⟨δ, hδ, H2⟩ := small_forms hΩ hf (q := 2 * q) hε3 hA (by positivity)
  obtain ⟨ω₂, hω₂, hω₂', _, _, η, hη, R₂, hR₂, H3⟩ := gauss_covs hΩ hf
    (show 0 < min 1 (δ / 4) by positivity) (min_le_left _ _)
  obtain ⟨R₁, H4⟩ := far_form hΩ hf hδ
  refine ⟨min ω₁ ω₂, by positivity, (min_le_left _ _).trans hω₁', T, hT, K, hK, η, hη, R₂, hR₂, R₁,
    fun R hR => ?_⟩
  filter_upwards [H1, H2, H3, H4 R hR, scale_facts hΩ hf 1]
    with n h1 h2 h3 h4 ⟨hn, hb1, _, _, hγ⟩ l hl hl2 P hP 𝒩 S hN hS hSc hNc hNS
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hV := varV_pos hΩ hf hn
  set b := lineCount f' n
  set γ := lineScale f f' n
  have hb0 : 0 < b := by linarith
  have win {ω' : ℝ} (hω' : min ω₁ ω₂ ≤ ω') {G : ℝ × ℝ} (h : Win f' n (min ω₁ ω₂) G.1) :
      Win f' n ω' G.1 := ⟨h.1, h.2.trans (by gcongr)⟩
  have op {G : ℝ × ℝ} (hG : Cut f n l P G) : OpBound (matG f n l P G) (q / n) :=
    Fam.gA_op (dlaw f) n hG.good (by positivity) (fam_load hΩ hf hG.1 hn)
  have sy (G : ℝ × ℝ) : (matG f n l P G).IsSymm := Fam.gA_symm _ _ _ _
  choose! ρ hρ1 hρ2 using hNS
  have g1 := h1 l hl hl2 P hP S (fun G hG => ⟨win (min_le_left _ _) (hS G hG).1, (hS G hG).2⟩) hSc
  have g2 := h2 (Finset P) inferInstance {G // G ∈ 𝒩} inferInstance
    (fun G => matG f n l P (ρ G) - matG f n l P G) (by rwa [Fintype.card_coe]) (fun G => by
      have c1 := (hS _ (hρ1 G G.2)); have c2 := hN G G.2
      refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_sub, sy, sy], ?_, ?_⟩
      · have := opBound_smul_add (op c1.2) (Maxima.opBound_smul (op c2.2) (-1))
        rw [neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul, ← two_mul, ← mul_div_assoc] at this
        exact this
      · have w1 := win (min_le_right _ _) c1.1; have w2 := win (min_le_right _ _) c2.1
        have k1 := (h3 l hl hl2 P _ _ _ _ w1 w1 c1.2.good c1.2.good).up
        have k2 := (h3 l hl hl2 P _ _ _ _ w2 w2 c2.2.good c2.2.good).up
        have k3 := (h3 l hl hl2 P _ _ _ _ w1 w2 c1.2.good c2.2.good).near
          fun x hx => (hρ2 G G.2 x hx).2
        have k4 := (h3 l hl hl2 P _ _ _ _ w2 w1 c2.2.good c1.2.good).near
          fun x hx => (hρ2 G G.2 x hx).1
        rw [gVar, cov_sub]
        change gCov (matG f n l P (ρ G)) 0 (matG f n l P (ρ G)) 0 -
          gCov (matG f n l P G) 0 (matG f n l P (ρ G)) 0 -
          (gCov (matG f n l P G) 0 (matG f n l P (ρ G)) 0 - gCov (matG f n l P G) 0 (matG f n l P G) 0) ≤ _
        have k5 : min 1 (δ / 4) * varV f f' n ≤ δ / 4 * varV f f' n := by
          gcongr; exact min_le_right _ _
        change gCov (matG f n l P (ρ G)) 0 (matG f n l P (ρ G)) 0 ≤ _ at k1
        change gCov (matG f n l P G) 0 (matG f n l P G) 0 ≤ _ at k2
        change _ ≤ gCov (matG f n l P G) 0 (matG f n l P (ρ G)) 0 at k4
        linarith)
  have g3 := h2 (Finset P) inferInstance {G // G ∈ 𝒩} inferInstance
    (fun G => (farFam f n l R G).gA (dlaw f) P n) (by rwa [Fintype.card_coe]) (fun G => by
      obtain ⟨⟨w1, w2⟩, c⟩ := hN G G.2
      have w3 : min ω₁ ω₂ * b ≤ 1 / 4 * b := by
        gcongr; exact (min_le_left _ _).trans hω₁'
      have w4 := abs_le.mp (w2.trans w3)
      obtain ⟨a1, a2, a3⟩ := h4 l hl P G (by linarith [w4.2]) (by linarith [w4.1]) c
      refine ⟨a1, ?_, a3⟩
      rw [opBound_iff] at a2 ⊢
      refine ⟨by positivity, fun w => (a2.2 w).trans ?_⟩
      have : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      gcongr; linarith)
  refine (measureReal_mono (s₂ := {w | ∃ G ∈ S, (lev b S.card + ε / 3) * γ < -gForm (matG f n l P G) 0 w} ∪
    ({w | ∃ G : {G // G ∈ 𝒩}, ε / 3 * γ ≤ gForm (matG f n l P (ρ G) - matG f n l P G) 0 w} ∪
      {w | ∃ G : {G // G ∈ 𝒩}, ε / 3 * γ ≤ gForm ((farFam f n l R G).gA (dlaw f) P n) 0 w}))
      fun w hw => ?_).trans ((measureReal_union_le _ _).trans ((add_le_add g1
        ((measureReal_union_le _ _).trans (add_le_add g2 g3))).trans (by linarith)))
  obtain ⟨G, hG, h⟩ := hw
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_le] at hc
  obtain ⟨u1, u2, u3⟩ := hc
  have v1 := u1 _ (hρ1 G hG); have v2 := u2 ⟨G, hG⟩; have v3 := u3 ⟨G, hG⟩
  have v4 := gForm_sub (matG f n l P (ρ G)) (matG f n l P G) 0 0 w
  rw [sub_zero] at v4
  rw [form_near hΩ hf (hN G hG).2 w] at h
  simp only at v2 v3
  have : (lev b S.card + ε) * γ = (lev b S.card + ε / 3) * γ + ε / 3 * γ + ε / 3 * γ := by ring
  linarith

end OracleCount.RegularSecond.LineH1
