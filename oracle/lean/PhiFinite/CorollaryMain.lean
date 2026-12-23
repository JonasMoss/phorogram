module

public import PhiFinite.CorollarySides

/-! # Corollary 10: short bins carry little of the kinks

Part D of stage 5 in `oracle/notes/phi-law-finite.md`. `short_kinks_rare_of` has the statements of
the parts A, B and C as hypotheses. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- **Corollary 10**, from the parts A, B and C. -/
theorem short_kinks_rare_of (hT : TwinRare) (hC : CalmRare) (hTC : TwinOfCluster)
    (hRl : TwinOfRunLeft) (hRr : TwinOfRunRight) (hBl : BinGeLeft) (hBr : BinGeRight)
    (hKs : KinkSteep) (hKk : KinkShort) (hSl : ShortLenRare) (hSt : StartRare) (hFi : FinishRare) :
    ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ ρ₀ δ₀ : ℝ, 0 < ρ₀ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (shortKink δ ρ₀ g (pts (finCost δ e (wall δ e S M g) g) M))
          ∂gaussLaw ≤ ENNReal.ofReal (ε * (δ * M)) := by
  intro e ε he he1 hε
  have hCl : ClustersRare := clusters_rare_of hT hC hTC hBr
  -- the constants
  obtain ⟨Y, hYe⟩ : ∃ Y, Y = 1 + 44800/ε := ⟨_, rfl⟩
  have hq : 0 < 44800/ε := by positivity
  have hY1 : 1 ≤ Y := by linarith
  have hY : 0 < Y := by linarith
  have hYs : 5600/Y^2 ≤ ε/8 := by
    have h1 : 44800/ε ≤ Y^2 := by nlinarith
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨ρ', δ₁, hρ', hδ₁, hlen⟩ := hSl e (ε/24) he he1 (by positivity)
  obtain ⟨ρ₁, hρ₁, hρ₁l⟩ := small_all [ρ', 1] (by simp [hρ'])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hρ₁l
  obtain ⟨τ, hτe⟩ : ∃ τ, τ = ε*ρ₁/32 := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτe]; positivity
  have hη : 0 < ε/(48*Y) := by positivity
  obtain ⟨ρl, δ₂, hρl, hδ₂, hleft⟩ := left_mean hT hC hRl hBl hSt hCl he he1 hY hτ hρ₁ hρ₁l.2 hη
  obtain ⟨ρr, δ₃, hρr, hδ₃, hright⟩ := right_mean hT hC hRr hBr hFi hCl he he1 hY hτ hρ₁ hρ₁l.2 hη
  obtain ⟨ρ₀, hρ₀, hρ₀l⟩ := small_all [ρ₁, ρl, ρr] (by simp [hρ₁, hρl, hρr])
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, 1/8] (by simp [hδ₁, hδ₂, hδ₃])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hρ₀l hδl
  refine ⟨ρ₀, δ₀, hρ₀, hδ₀, fun δ M S hδ hδ' hM hl hS => ?_⟩
  have hsite (g : ℕ → ℝ) : Site (wall δ e S M g) := wall_site hδ he hS M g
  obtain ⟨G, hG, hG1, hG2⟩ := hleft δ ρ₀ M S hδ (hδ'.trans hδl.2.1) hρ₀l.2.1 hM hl hS
  obtain ⟨H, hH, hH1, hH2⟩ := hright δ ρ₀ M S hδ (hδ'.trans hδl.2.2.1) hρ₀l.2.2 hM hl hS
  have h0 : 0 < δ*(M:ℝ) := by linarith
  -- one path
  have h1 (g : ℕ → ℝ) :
      ENNReal.ofReal (shortKink δ ρ₀ g (pts (finCost δ e (wall δ e S M g) g) M)) ≤
        ENNReal.ofReal (1400/Y^2) *
          ENNReal.ofReal (opt (finCost δ e (wall δ e S M g) g) M) +
        ENNReal.ofReal 3 *
          ENNReal.ofReal (shortLen δ ρ' (pts (finCost δ e (wall δ e S M g) g) M)) +
        ENNReal.ofReal (4*τ/ρ₁*(δ*M)) + ENNReal.ofReal (2*Y) * (G g + H g) := by
    have k1 := hKs hδ he he1 hY (hsite g) g M
    have k2 := hKk (ρ := ρ') hδ he he1 (hsite g) g M
    set c := finCost δ e (wall δ e S M g) g
    have k3 : kinkSum δ g (pts c M)
          (fun i p j => δ * ((p:ℝ) - i) < ρ₁ ∧ δ * ((j:ℝ) - p) < ρ₁) ≤
        kinkSum δ g (pts c M) (fun i p j => δ * ((p:ℝ) - i) < ρ' ∧ δ * ((j:ℝ) - p) < ρ') :=
      kinkSum_mono fun _ _ _ h => ⟨h.1.trans_le hρ₁l.1, h.2.trans_le hρ₁l.1⟩
    have k4 := kink_split (g := g) (P := pts c M) hδ hρ₁ hρ₁l.2 hτ hY hl (fun p hp => pts_le hp)
      hρ₀l.1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal (1400/Y^2 * opt c M + 3 * shortLen δ ρ' (pts c M) +
          4*τ/ρ₁*(δ*M) + 2*Y*((leftKnots δ ρ₀ ρ₁ τ Y g (pts c M)).card +
            (rightKnots δ ρ₀ ρ₁ τ Y g (pts c M)).card)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (1400/Y^2 * opt c M) + ENNReal.ofReal (3 * shortLen δ ρ' (pts c M)) +
          ENNReal.ofReal (4*τ/ρ₁*(δ*M)) +
          ENNReal.ofReal (2*Y*((leftKnots δ ρ₀ ρ₁ τ Y g (pts c M)).card +
            (rightKnots δ ρ₀ ρ₁ τ Y g (pts c M)).card)) :=
          ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_add_le.trans
            (add_le_add_left ENNReal.ofReal_add_le _)) _)
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _)
            (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          exact mul_le_mul_right (add_le_add (hG2 g) (hH2 g)) _
  -- the mean
  have h2 := mean_price hδ (hδ'.trans hδl.2.2.2) he he1 hM hl (b := fun g => wall δ e S M g) hsite
  have h3 := hlen δ M S hδ (hδ'.trans hδl.1) hM hl hS
  have hGH : Measurable fun g => G g + H g := hG.add hH
  calc _ ≤ _ := lintegral_mono h1
    _ = ENNReal.ofReal (1400/Y^2) *
          ∫⁻ g, ENNReal.ofReal (opt (finCost δ e (wall δ e S M g) g) M) ∂gaussLaw +
        ENNReal.ofReal 3 * ∫⁻ g, ENNReal.ofReal
          (shortLen δ ρ' (pts (finCost δ e (wall δ e S M g) g) M)) ∂gaussLaw +
        ENNReal.ofReal (4*τ/ρ₁*(δ*M)) +
        ENNReal.ofReal (2*Y) * (∫⁻ g, G g ∂gaussLaw + ∫⁻ g, H g ∂gaussLaw) := by
        rw [lintegral_add_right _ (hGH.const_mul _), lintegral_add_right _ measurable_const,
          lintegral_add_right _ ((shortLen_measurable δ e ρ' S M).ennreal_ofReal.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hH,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (1400/Y^2) * ENNReal.ofReal (4*(δ*M)) +
        ENNReal.ofReal 3 * ENNReal.ofReal (ε/24*(δ*M)) + ENNReal.ofReal (4*τ/ρ₁*(δ*M)) +
        ENNReal.ofReal (2*Y) * (ENNReal.ofReal (3*(ε/(48*Y))*(δ*M)) +
          ENNReal.ofReal (3*(ε/(48*Y))*(δ*M))) := by gcongr
    _ = ENNReal.ofReal (1400/Y^2*(4*(δ*M)) + 3*(ε/24*(δ*M)) + 4*τ/ρ₁*(δ*M) +
        2*Y*(3*(ε/(48*Y))*(δ*M) + 3*(ε/(48*Y))*(δ*M))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : 1400/Y^2*(4*(δ*M)) = 5600/Y^2*(δ*M) := by ring
        have e2 : 4*τ/ρ₁*(δ*M) = ε/8*(δ*M) := by rw [hτe]; field_simp; ring
        have e3 : 2*Y*(3*(ε/(48*Y))*(δ*M) + 3*(ε/(48*Y))*(δ*M)) = ε/4*(δ*M) := by
          field_simp; ring
        rw [e1, e2, e3]
        nlinarith [mul_le_mul_of_nonneg_right hYs h0.le, mul_pos hε h0]

end OracleCount.PhiFinite
