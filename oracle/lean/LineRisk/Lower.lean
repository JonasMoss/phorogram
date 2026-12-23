module

public import LineRisk.BlockLine
public import LineRisk.MidLimit
public import SharpRisk.LowerBound

/-! # The lower bound for the oracle risk on the line

The block comparison is summed over the blocks inside [-K,K]. The loss outside is dropped. The lower
bound is the constant times the integral over [-K,K], for every K. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f φ γ : ℝ → ℝ} {o W : ℝ}

/-- The oracle loss on the line is integrable. -/
theorem lineOracle_integrable (h : LineH1 f) (n : ℕ) :
    Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f)) := by
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  refine Integrable.of_bound (measurable_lineOracle h.density.integrable
    h.density.sq).aestronglyMeasurable (∫ x, f x ^ 2) (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (lineOracle_nonneg f X)]
  exact lineOracle_le_sq h.density.integrable h.density.sq h.density.nonneg X

theorem err_integrable (h : LineH1 f) {n : ℕ} {X : Fin n → ℝ} {B : Bins} (hB : LineFit X B) :
    Integrable fun x => (histogram X B x - f x)^2 :=
  (hB.memLp.sub h.density.memLp).integrable_sq

/-- The losses of the blocks add up to at most the loss on the line. -/
theorem mid_loss_le (h : LineH1 f) (hW : 0 < W) {n : ℕ} {X : Fin n → ℝ} {B : Bins}
    (hB : LineFit X B) {N : ℕ} (hN : 0 < N) :
    ∑ J ∈ mid N, W * sqErr f X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)) ≤ W * lineLoss f X B := by
  have hi := err_integrable h hB
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h0 (J : ℕ) : W * sqErr f X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)) =
      ∫ y in (J:ℝ)/N..((J:ℝ)+1)/N, W*(W*(histogram X B (o+W*y) - f (o+W*y))^2) := by
    rw [sqErr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      copy_integral o (fun x => (histogram X B x - f x)^2)]
  have h1 := mid_sum_le (N := N) (u := fun J => W * sqErr f X B (o+W*((J:ℝ)/N))
    (o+W*(((J:ℝ)+1)/N))) fun J => mul_nonneg hW.le
      (intervalIntegral.integral_nonneg_of_forall (by gcongr; linarith) fun _ => sq_nonneg _)
  refine h1.trans ?_
  simp only [h0]
  rw [sum_blocks hN (((copy_integrable o hW hi).const_mul W).const_mul W).intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    copy_integral o (fun x => (histogram X B x - f x)^2),
    intervalIntegral.integral_of_le (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)) hW.le

/-- The block comparison summed over the blocks inside [1/4,3/4]. The fit is arbitrary. -/
theorem mid_compare (h : LineH1 f) (hφD : Dens φ γ)
    (hγ : ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv f (o+W*y)) {ς δ : ℝ}
    (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, γ x ^ 2 ≤ ς)
    {n : ℕ} (hn : 0 < n) {X Y : Fin n → ℝ} (hc : Copy f φ X Y o W (1/8) (7/8)) {N T k : ℕ}
    (hN : 0 < N) (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hk : 0 < k) {ω R : ℕ → ℝ}
    (hω : ∀ J, 0 ≤ ω J) (hR : ∀ J, 0 ≤ R J)
    (hb : ∀ J < N, BlockBounds φ Y N T k J (ω J) (R J)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) {B : Bins} (hB : LineFit X B) :
    ∑ J ∈ mid N, blockOpt φ Y N (T*k) J ≤
      (1+3*ε) * (n * (W * lineLoss f X B)) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, γ x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hw0 : 0 ≤ 3/((N:ℝ)*T) := by positivity
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h3 := Finset.sum_le_sum fun J (hJ : J ∈ mid N) =>
    copy_block_compare h hφD hγ hc hn hB hT hk hN (mem_mid.mp hJ).2.1 (mem_mid.mp hJ).2.2
      (hb J (mem_mid.mp hJ).1) hε hε1 hη hkη
  have h4 := mid_loss_le (o := o) h hc.hW hB hN
  have h5 := sum_blocks hN (hφD.sq 0 1)
  have hsq {a b : ℝ} (hab : a ≤ b) : 0 ≤ ∫ x in a..b, γ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _
  have h6 := mid_sum_le (N := N) (u := fun J => ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, γ x ^ 2)
    fun J => hsq (by gcongr; linarith)
  have h7 := mid_sum_le (N := N) (u := fun J => ∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), γ x ^ 2)
    fun J => hsq (by linarith)
  have h8 := mid_sum_le (N := N)
    (u := fun J => ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, γ x ^ 2)
    fun J => hsq (by linarith)
  have h9 := mid_sum_le (N := N) hω
  have h10 := mid_sum_le (N := N) hR
  rw [h5] at h6
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h3 h4
  have c1 : 0 ≤ (1+3*ε)*(n:ℝ) := by positivity
  have c2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  have c3 : 0 ≤ 2*η*n/((N:ℝ)^2*T) := by positivity
  have c4 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  linarith [mul_le_mul_of_nonneg_left h4 c1, mul_le_mul_of_nonneg_left h9 c2,
    mul_le_mul_of_nonneg_left h6 c3,
    mul_le_mul_of_nonneg_left (add_le_add (h7.trans h1) (h8.trans h2)) c4]

/-- The comparison in expectation. The coupling moves the block optima to the line. -/
theorem mid_compare_mean : ∃ M : ℝ, 1 ≤ M ∧ ∀ {f φ γ : ℝ → ℝ} {o W : ℝ}, LineH1 f → Dens φ γ →
    0 < W → (∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y)) →
    (∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv f (o+W*y)) →
    ∀ {ς : ℝ}, 0 < ς → ∃ δ : ℝ, 0 < δ ∧ ∀ (T k : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ → 0 < k →
      0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 → 1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop,
      ∑ J ∈ mid (blocks T n), ∫ X, blockOpt φ X (blocks T n) (T*k) J ∂iidLaw (densLaw φ) n ≤
        (1+3*ε) * (n * (W * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f))) +
        8*T/(ε*η^2) * (blocks T n * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k +
          (blocks T n:ℝ)*T/n))) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, γ x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, γ x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by
  obtain ⟨M, hM, he⟩ := block_errors
  refine ⟨M, hM, fun {f φ γ o W} h hD hW hφ hγ ς hς => ?_⟩
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  refine ⟨δ, hδ, fun T k ε η hT hTδ hk hε hε1 hη0 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have := hD.prob
  have := h.density.prob
  filter_upwards [he φ γ hD T k hT hk, eventually_gt_atTop 0] with n h1 hn
  have hN := blocks_pos hT0 hn
  have hm : 0 < T*k := Nat.mul_pos hT0 hk
  set N := blocks T n
  have h1' : ∀ J, ∃ ω R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ ω X) ∧ (∀ X, 0 ≤ R X) ∧ (J < N →
      Integrable ω (iidLaw (densLaw φ) n) ∧ Integrable R (iidLaw (densLaw φ) n) ∧
      (∀ᵐ X ∂iidLaw (densLaw φ) n, BlockBounds φ X N T k J (ω X) (R X)) ∧
      (∫ X, ω X ∂iidLaw (densLaw φ) n) ≤
        √(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k + (N:ℝ)*T/n) ∧
      (∫ X, R X ∂iidLaw (densLaw φ) n) ≤
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, γ x ^ 2)*√T + 2*((N:ℝ)*T/n))) := fun J => by
    by_cases hJ : J < N
    · obtain ⟨ω, R, a, b, c⟩ := h1 J hJ
      exact ⟨ω, R, a, b, fun _ => c⟩
    · exact ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, fun h => absurd h hJ⟩
  choose ω R hω hR hall using h1'
  set P := iidLaw (densLaw φ) n
  set μ := sampleLaw n (tailLaw f)
  have : IsProbabilityMeasure μ := by simp only [μ]; unfold sampleLaw; infer_instance
  obtain ⟨Q, _, Φ, hΦ, hcopy⟩ := exists_couple h hD hW hφ n
  have hV : ∀ J ∈ mid N, Integrable (fun X => blockOpt φ X N (T*k) J) P := fun J hJ =>
    integrable_blockOpt hD hn hm (mem_mid.mp hJ).1
  have hωi' : Integrable (fun X => ∑ J ∈ Finset.range N, ω J X) P :=
    integrable_finsetSum _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).1
  have hRi' : Integrable (fun X => ∑ J ∈ Finset.range N, R J X) P :=
    integrable_finsetSum _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).2.1
  have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockBounds φ X N T k J (ω J X) (R J X) :=
    ae_all_iff.mpr fun J => by
      by_cases hJ : J < N
      · filter_upwards [(hall J hJ).2.2.1] with X hX _ using hX
      · exact Eventually.of_forall fun X h => absurd h hJ
  let c := 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, γ x ^ 2) + 9*n/((N:ℝ)*T)^2 * (2*ς)
  -- the difference is a variable on [0,1] that is below the loss on the line
  let G : (Fin n → ℝ) → ℝ := fun Y => 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J Y) +
    (∑ J ∈ Finset.range N, R J Y) - ∑ J ∈ mid N, blockOpt φ Y N (T*k) J
  have hG : Integrable G P :=
    ((hωi'.const_mul _).add hRi').sub (integrable_finsetSum _ hV)
  obtain ⟨H, hHi, hHe, hH⟩ := couple_avg hΦ hG
  have hpt : ∀ᵐ X ∂μ, -((1+3*ε) * (n * (W * lineOracle f X)) + c) ≤ H X := by
    filter_upwards [hH, couple_ae hΦ hb'] with X hX hbX
    refine hX _ ?_
    filter_upwards [hbX, hcopy] with V hbV hcV
    have hne : Nonempty {C : Bins // LineFit X C} := (exists_lineFit X).elim fun B hB => ⟨⟨B, hB⟩⟩
    have hp : 0 < (1+3*ε) * (n:ℝ) * W := by positivity
    have h2 : (-G (Φ (X, V)) - c) / ((1+3*ε) * n * W) ≤ lineOracle f X := by
      refine le_ciInf fun B => ?_
      rw [div_le_iff₀ hp]
      have h3 := mid_compare h hD hγ hw hn (hcV X) hN hT hTδ hk (fun J => hω J (Φ (X, V)))
        (fun J => hR J (Φ (X, V))) hbV hε hε1 hη0 hη hkη B.property
      simp only [G, c]
      linarith
    rw [div_le_iff₀ hp] at h2
    linarith
  have hOi := lineOracle_integrable h n
  have hA := (((hOi.const_mul W).const_mul (n:ℝ)).const_mul (1+3*ε)).add (integrable_const c)
  have h2 := integral_mono_ae hA.neg hHi hpt
  have hL : ∫ X, -((1+3*ε) * (n * (W * lineOracle f X)) + c) ∂μ =
      -((1+3*ε) * (n * (W * ∫ X, lineOracle f X ∂μ)) + c) := by
    have h1 := integral_add (((hOi.const_mul W).const_mul (n:ℝ)).const_mul (1+3*ε))
      (integrable_const c)
    rw [integral_neg, h1, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hGe : ∫ Y, G Y ∂P = 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ∫ Y, ω J Y ∂P) +
      (∑ J ∈ Finset.range N, ∫ Y, R J Y ∂P) - ∑ J ∈ mid N, ∫ Y, blockOpt φ Y N (T*k) J ∂P := by
    have h1 := integral_sub ((hωi'.const_mul (8*T/(ε*η^2))).add hRi') (integrable_finsetSum _ hV)
    simp only [G]
    refine h1.trans ?_
    rw [integral_add' (hωi'.const_mul _) hRi', integral_const_mul,
      integral_finsetSum _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).1,
      integral_finsetSum _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).2.1,
      integral_finsetSum _ hV]
  have h2' := hL.symm.trans_le (h2.trans_eq (hHe.trans hGe))
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).2.2.2.1
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).2.2.2.2
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have hω2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 hω2
  simp only [c] at h2'
  linarith

end OracleCount.LineRisk
