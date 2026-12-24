module

public import HalfRisk.Window
public import LineRisk.LowerLimit
public import LineRisk.Middle

/-! # The lower bound on one window

`win_lower`: for a window [α,β] at a positive distance from 0 there is one variable Z that is below
the loss on [α,β] of every fit at once. Its scaled mean is at least the constant times
∫ (f |f'|)^{2/3} over [α,β], up to a small error. Bins may cross α and β.

The density F on the line agrees with f on a larger window, so the block comparison of the line
applies to F and the sample from f. The coupling moves the block optima. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open GeneralPilot LineRisk SharpRisk
variable {f F φ γ : ℝ → ℝ} {o W : ℝ}

/-- The loss of a fit on the middle half of the window. -/
def winLoss (f : ℝ → ℝ) (o W : ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∫ x in o+W*(1/4)..o+W*(3/4), (histogram X B x - cut f x)^2

theorem half_err_integrable (h : HalfH1 f) {n : ℕ} {X : Fin n → ℝ} {B : Bins} (hB : LineFit X B) :
    Integrable fun x => (histogram X B x - cut f x)^2 :=
  (hB.memLp.sub h.density.memLp).integrable_sq

/-- The losses of the blocks add up to at most the loss on the window. -/
theorem win_loss_le (h : HalfH1 f) (hW : 0 < W) {n : ℕ} {X : Fin n → ℝ} {B : Bins}
    (hB : LineFit X B) {N : ℕ} (hN : 0 < N) :
    ∑ J ∈ mid N, sqErr (cut f) X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)) ≤ winLoss f o W X B := by
  have hi := half_err_integrable h hB
  have h0 (a b : ℝ) (hab : a ≤ b) : 0 ≤ ∫ x in a..b, (histogram X B x - cut f x)^2 :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _
  rw [mid_eq hN]
  rcases le_total (midL N) (midR N) with hLR | hLR
  · have h1 := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume)
      (f := fun x => (histogram X B x - cut f x)^2) (a := fun J : ℕ => o+W*((J:ℝ)/N)) hLR
      fun J _ => hi.intervalIntegrable
    have h2 : ∑ J ∈ Finset.Ico (midL N) (midR N),
        sqErr (cut f) X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)) =
        ∫ x in o+W*((midL N:ℝ)/N)..o+W*((midR N:ℝ)/N), (histogram X B x - cut f x)^2 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [sqErr]; push_cast; rfl
    rw [h2]
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    refine intervalIntegral.integral_mono_interval ?_ ?_ ?_
      (Eventually.of_forall fun _ => sq_nonneg _) hi.intervalIntegrable
    · have := (midL_mem hN).1; gcongr
    · have : (midL N:ℝ) ≤ midR N := by exact_mod_cast hLR
      gcongr
    · have := (midR_mem hN).2; gcongr
  · rw [Finset.Ico_eq_empty_of_le hLR, Finset.sum_empty]
    exact h0 _ _ (by linarith)

/-- The block comparison summed over the blocks inside [1/4,3/4]. The fit is arbitrary. -/
theorem win_compare (h : HalfH1 f) (hFH : LineH1 F) (h0 : 0 ≤ o+W*(1/8))
    (hF : ∀ x ∈ Icc (o+W*(1/8)) (o+W*(7/8)), F x = ext f x) (hφD : Dens φ γ)
    (hγ : ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv F (o+W*y)) {ς δ : ℝ}
    (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, γ x ^ 2 ≤ ς)
    {n : ℕ} (hn : 0 < n) {X Y : Fin n → ℝ} (hc : Copy F φ X Y o W (1/8) (7/8)) {N T k : ℕ}
    (hN : 0 < N) (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (hk : 0 < k) {ω R : ℕ → ℝ}
    (hω : ∀ J, 0 ≤ ω J) (hR : ∀ J, 0 ≤ R J)
    (hb : ∀ J < N, BlockBounds φ Y N T k J (ω J) (R J)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη0 : 0 < η) (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k) {B : Bins} (hB : LineFit X B) :
    ∑ J ∈ mid N, blockOpt φ Y N (T*k) J ≤
      (1+3*ε) * (n * (W * winLoss f o W X B)) + 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J) +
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
  have hsqE (J : ℕ) (hJ : J ∈ mid N) : sqErr F X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)) =
      sqErr (cut f) X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)) := by
    have hm := (mem_mid.mp hJ).2
    have a1 := mul_le_mul_of_nonneg_left hm.1 hc.hW.le
    have a2 := mul_le_mul_of_nonneg_left hm.2 hc.hW.le
    have a3 : W*((J:ℝ)/N) ≤ W*(((J:ℝ)+1)/N) := by have := hc.hW; gcongr; linarith
    have hW := hc.hW
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    simp only [hF x ⟨by linarith [hx.1], by linarith [hx.2]⟩, cut_eq hx0, ext_eq hx0]
  have h3 := Finset.sum_le_sum fun J (hJ : J ∈ mid N) =>
    copy_block_compare hFH hφD hγ hc hn hB hT hk hN (mem_mid.mp hJ).2.1 (mem_mid.mp hJ).2.2
      (hb J (mem_mid.mp hJ).1) hε hε1 hη hkη
  have h4 := mul_le_mul_of_nonneg_left (win_loss_le (o := o) h hc.hW hB hN) hc.hW.le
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
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  rw [Finset.sum_congr rfl hsqE] at h3
  have c1 : 0 ≤ (1+3*ε)*(n:ℝ) := by positivity
  have c2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  have c3 : 0 ≤ 2*η*n/((N:ℝ)^2*T) := by positivity
  have c4 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  linarith [mul_le_mul_of_nonneg_left h4 c1, mul_le_mul_of_nonneg_left h9 c2,
    mul_le_mul_of_nonneg_left h6 c3,
    mul_le_mul_of_nonneg_left (add_le_add (h7.trans h1) (h8.trans h2)) c4]

/-- Z is integrable and below the loss on the window of every fit. -/
def WinBelow (f : ℝ → ℝ) (o W : ℝ) (n : ℕ) (Z : (Fin n → ℝ) → ℝ) : Prop :=
  Integrable Z (sampleLaw n (tailLaw (cut f))) ∧
    ∀ᵐ X ∂sampleLaw n (tailLaw (cut f)), ∀ B, LineFit X B → Z X ≤ winLoss f o W X B

/-- The comparison in expectation. The coupling moves the block optima to the half-line. -/
theorem win_compare_mean : ∃ M : ℝ, 1 ≤ M ∧ ∀ {f F φ γ : ℝ → ℝ} {o W : ℝ}, HalfH1 f → LineH1 F →
    0 ≤ o+W*(1/8) → (∀ x ∈ Icc (o+W*(1/8)) (o+W*(7/8)), F x = ext f x) → Dens φ γ →
    0 < W → (∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*F (o+W*y)) →
    (∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv F (o+W*y)) →
    ∀ {ς : ℝ}, 0 < ς → ∃ δ : ℝ, 0 < δ ∧ ∀ (T k : ℕ) (ε η : ℝ), 5 ≤ T → 3/T ≤ δ → 0 < k →
      0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 → 1 ≤ ε*η*k → ∀ᶠ n : ℕ in atTop, ∃ Z, WinBelow f o W n Z ∧
      ∑ J ∈ mid (blocks T n), ∫ X, blockOpt φ X (blocks T n) (T*k) J ∂iidLaw (densLaw φ) n ≤
        (1+3*ε) * (n * (W * ∫ X, Z X ∂sampleLaw n (tailLaw (cut f)))) +
        8*T/(ε*η^2) * (blocks T n * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k +
          (blocks T n:ℝ)*T/n))) +
        blocks T n * (16*√M * (3*(2 + ∫ x in (0:ℝ)..1, γ x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))) +
        2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, γ x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by
  obtain ⟨M, hM, he⟩ := block_errors
  refine ⟨M, hM, fun {f F φ γ o W} h hFH h0 hF hD hW hφ hγ ς hς => ?_⟩
  obtain ⟨δ, hδ, hw⟩ := windows_small hD hς
  refine ⟨δ, hδ, fun T k ε η hT hTδ hk hε hε1 hη0 hη hkη => ?_⟩
  have hT0 : 0 < T := by omega
  have := hD.prob
  have := half_prob h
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
  set μ := sampleLaw n (tailLaw (cut f))
  have : IsProbabilityMeasure μ := by simp only [μ]; unfold sampleLaw; infer_instance
  obtain ⟨Q, _, Φ, hΦ, hcopy⟩ := exists_move hW (agree_unit hFH hW h0 hF hφ) n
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
  -- the difference is a variable on [0,1] that is below the loss on the window
  let G : (Fin n → ℝ) → ℝ := fun Y => 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ω J Y) +
    (∑ J ∈ Finset.range N, R J Y) - ∑ J ∈ mid N, blockOpt φ Y N (T*k) J
  have hG : Integrable G P :=
    ((hωi'.const_mul _).add hRi').sub (integrable_finsetSum _ hV)
  obtain ⟨H, hHi, hHe, hH⟩ := couple_avg hΦ hG
  have hp : 0 < (1+3*ε) * (n:ℝ) * W := by positivity
  refine ⟨fun X => (-H X - c)/((1+3*ε) * n * W),
    ⟨(hHi.neg.sub (integrable_const c)).div_const _, ?_⟩, ?_⟩
  · filter_upwards [hH, couple_ae hΦ hb'] with X hX hbX B hB
    rw [div_le_iff₀ hp]
    have h2 : -((1+3*ε) * (n * (W * winLoss f o W X B)) + c) ≤ H X := by
      refine hX _ ?_
      filter_upwards [hbX, hcopy] with V hbV hcV
      have hcp : Copy F φ X (Φ (X, V)) o W (1/8) (7/8) :=
        ⟨hW, by norm_num, by norm_num, hφ, fun l r hl _ hr => hcV X l r hl hr⟩
      have h3 := win_compare h hFH h0 hF hD hγ hw hn hcp hN hT hTδ hk
        (fun J => hω J (Φ (X, V))) (fun J => hR J (Φ (X, V))) hbV hε hε1 hη0 hη hkη hB
      simp only [G, c]
      linarith
    linarith
  have hGe : ∫ Y, G Y ∂P = 8*T/(ε*η^2) * (∑ J ∈ Finset.range N, ∫ Y, ω J Y ∂P) +
      (∑ J ∈ Finset.range N, ∫ Y, R J Y ∂P) - ∑ J ∈ mid N, ∫ Y, blockOpt φ Y N (T*k) J ∂P := by
    have h1 := integral_sub ((hωi'.const_mul (8*T/(ε*η^2))).add hRi') (integrable_finsetSum _ hV)
    simp only [G]
    refine h1.trans ?_
    rw [integral_add' (hωi'.const_mul _) hRi', integral_const_mul,
      integral_finsetSum _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).1,
      integral_finsetSum _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).2.1,
      integral_finsetSum _ hV]
  have hZe : (1+3*ε) * (n * (W * ∫ X, (-H X - c)/((1+3*ε) * n * W) ∂μ)) = -(∫ Y, G Y ∂P) - c := by
    have h2 : ∫ X, (-H X - c) ∂μ = -(∫ X, H X ∂μ) - c := by
      have := integral_sub hHi.neg (integrable_const (μ := μ) c)
      rw [integral_neg', integral_const, probReal_univ, one_smul] at this
      exact this
    rw [integral_div, h2, hHe]
    have := hp.ne'
    field_simp
    rfl
  rw [hZe, hGe]
  have h3 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).2.2.2.1
  have h4 := Finset.sum_le_card_nsmul _ _ _ fun J hJ => (hall J (Finset.mem_range.mp hJ)).2.2.2.2
  rw [Finset.card_range, nsmul_eq_mul] at h3 h4
  have hω2 : 0 ≤ 8*(T:ℝ)/(ε*η^2) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 hω2
  simp only [c]
  linarith

end OracleCount.HalfRisk
