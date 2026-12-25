module

public import TameBins.CriticalWindowInside
import Mathlib.Tactic

/-!
# Block D: the window argument for one sample

`window_det` is the part of the proof of `inside_law` that concerns one sample: on the good events
(cheap cuts, the number of observations close to its mean, the bound for the least loss and the law
on [0,1] for the observations in the window), all near fits have the law inside the window, with an
error relative to the rate integral of the window.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.CritD
open OracleCount OracleCount.LineCount GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {D : Set ℝ} {u w q : ℝ} {n : ℕ}

/-- **The window argument for one sample.** -/
theorem window_det (hf : Density f) (hD : D.OrdConnected) (h : Win f u w q) (huD : u ∈ D)
    (hvD : u+w ∈ D) {d e M ε₀ ρ F₀ c₀ ε ε₁ η κ δ : ℝ} {K N₀ : ℕ} (X : Fin n → ℝ)
    (hd : 0 < d) (hd1 : d ≤ 1/4) (hε₀ : 0 < ε₀) (hρ : 0 < ρ) (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hε : 0 < ε) (hε₁ : 0 ≤ ε₁) (hη : 0 < η) (hη2 : η ≤ 1/2) (hκ : κ = ε₀/16)
    (hexc : ∀ (N : ℕ) (Y : Fin N → ℝ), 1 ≤ cube N →
      (N:ℝ)*oracleLoss (unitFun f u w q) Y ≤ M*cube N →
      ∀ (g : ℝ → ℝ) (B : Bins) (τ : ℝ), MemLp g 2 unitVol → 0 ≤ τ → PilotNear g Y B τ →
        cube N^2*sqDist g (unitFun f u w q) ≤ ε₀ → cube N^2*τ ≤ ε₀ →
          Excess (unitFun f u w q) Y B e)
    (hends : ∀ c : ℝ, ρ ≤ (∫ x in (0:ℝ)..d, (c - ext (unitFun f u w q) x)^2) ∧
      ρ ≤ ∫ x in (1-d)..1, (c - ext (unitFun f u w q) x)^2)
    (hF : (∫ x in (0:ℝ)..1, unitFun f u w q x ^ 2) ≤ F₀)
    (hJ : c₀ ≤ ∫ x in (0:ℝ)..1, LineCount.rate (unitFun f u w q) x)
    (hN₀ : ∀ N : ℕ, N₀ ≤ N → 1 ≤ cube N ∧ 8*F₀/(δ*ε₀) ≤ cube N ∧ (M+e)/ρ < cube N)
    (h2N₀ : 2*(N₀:ℝ) ≤ n*q) (hnη : 4/(δ*η^2) ≤ n*q) (hηε : countC*η ≤ ε/4)
    (hε₁c : 16*ε₁ ≤ ε*c₀) (h4 : 4 ≤ ε/4*c₀*((n:ℝ)*q)^(2/3:ℝ))
    (hcount : ((tally X (Ico u (u+w)) : ℝ) - n*q)^2 ≤ 4*(n*q)/δ)
    (hgood : N₀ ≤ tally X (Ico u (u+w)) →
      (tally X (Ico u (u+w)) : ℝ)*oracleLoss (unitFun f u w q) (sub u w (inside X (Ico u (u+w))) X)
        ≤ M*cube (tally X (Ico u (u+w))) ∧
      ∀ B, UnitNear (unitFun f u w q) (sub u w (inside X (Ico u (u+w))) X) d e B →
        UnitLaw (unitFun f u w q) ε₁ K (sub u w (inside X (Ico u (u+w))) X) B)
    (hcut : ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      CutIn f X B u (κ * (n * q) ^ (4 / 3 : ℝ) / (n ^ 2 * w)) ∧
      CutIn f X B (u + w) (κ * (n * q) ^ (4 / 3 : ℝ) / (n ^ 2 * w))) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      InsideLaw f u w (ε * ∫ x in u..u+w, TameBins.rate f x) K X B := by
  have hw := h.hw
  have hq := h.hq
  have hφ := h.h1
  set φ := unitFun f u w q with hφdef
  have hS := sub_subSample X u hw
  set N := tally X (Ico u (u+w)) with hNdef
  set Y := sub u w (inside X (Ico u (u+w))) X
  have hδη : 0 < 4/(δ*η^2) := by positivity
  have hnq0 : 0 < n*q := hδη.trans_le hnη
  have hn' : (0:ℝ) < n := pos_of_mul_pos_left hnq0 hq.le
  have hn : 0 < n := by exact_mod_cast hn'
  -- N is close to nq
  have r2 : |(N:ℝ)/(n*q) - 1| ≤ η := by
    rw [show (N:ℝ)/(n*q) - 1 = (N - n*q)/(n*q) by field_simp]
    refine abs_le_of_sq_le_sq ?_ hη.le
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine hcount.trans ?_
    rw [div_le_iff₀ (by positivity)] at hnη
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left hnη hnq0.le]
  have r3 : |(N:ℝ)/(n*q) - 1| ≤ 1/2 := r2.trans hη2
  rw [abs_le, div_sub_one hnq0.ne', div_le_div_iff₀ hnq0 two_pos,
    neg_le_iff_add_nonneg, div_add_div _ _ hnq0.ne' two_ne_zero, le_div_iff₀ (by positivity)] at r3
  have hlo : n*q/2 ≤ N := by linarith [r3.1]
  have hhi : (N:ℝ) ≤ 2*(n*q) := by linarith [r3.2]
  have hNN₀ : N₀ ≤ N := by
    have : (N₀:ℝ) ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨t1, t2, t4⟩ := hN₀ N hNN₀
  obtain ⟨g2, hlaw⟩ := hgood hNN₀
  have t0 : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    rw [this, cube, Nat.cast_zero, Real.zero_rpow (by norm_num)] at t1
    linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast t0
  have hTN : 0 < cube N := by linarith
  -- the tolerance
  set κc := κ * (n * q) ^ (4 / 3 : ℝ) / (n ^ 2 * w)
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκc : 0 < κc := by positivity
  let W := (n/N:ℝ)^2*w
  have hWp : 0 < W := by positivity
  obtain ⟨τ₀, hτ₀, hcutB⟩ := hcut
  let τ := min τ₀ (min κc (1/((N:ℝ)^3*W+1)))
  have hτ : 0 < τ := by positivity
  refine ⟨τ, hτ, fun B hB => ?_⟩
  obtain ⟨c1, c2⟩ := hcutB B (hB.mono (min_le_left _ _))
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := image_in hB hD hf h huD hvD hκc.le c1 c2
  have hpilot := h.pilot_near hS hn t0 p1 p2
  change PilotNear (fun x => q*n/N*φ x) Y P (W*(τ+2*κc)) at hpilot
  -- the excess
  have hexcess : Excess φ Y P e := by
    refine hexc N Y t1 g2 _ P _ ((h1_memLp hφ).const_mul _) (by positivity) hpilot ?_ ?_
    · rw [sqDist_mul]
      have hF0 : 0 ≤ ∫ x in (0:ℝ)..1, φ x ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
      have s1 : (q*n/N-1)^2 ≤ 8/(δ*N) := by
        rw [show q*n/N-1 = -((N:ℝ) - n*q)/N by field_simp; ring, div_pow, neg_sq,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have s2 : 4*(n*q)/δ ≤ 8*N/δ := by gcongr ?_/_; linarith
        calc _ ≤ 8*N/δ*(δ*N) := by gcongr; exact hcount.trans s2
          _ = _ := by field_simp
      calc cube N^2*((q*n/N-1)^2*∫ x in (0:ℝ)..1, φ x ^ 2) ≤ cube N^2*(8/(δ*N)*F₀) := by
            gcongr
        _ = 8*F₀/δ/cube N := by rw [← cube_pow N]; field_simp
        _ ≤ ε₀ := by
          rw [div_le_iff₀ (by positivity)] at t2
          rw [div_div, div_le_iff₀ (by positivity)]; linarith
    · have k1 : ((n:ℝ)*q)^(4/3:ℝ) ≤ 4*(N:ℝ)^(4/3:ℝ) := by
        calc ((n:ℝ)*q)^(4/3:ℝ) ≤ (2*(N:ℝ))^(4/3:ℝ) :=
              Real.rpow_le_rpow hnq0.le (by linarith) (by norm_num)
          _ = 2^(4/3:ℝ)*(N:ℝ)^(4/3:ℝ) := Real.mul_rpow (by norm_num) hN'.le
          _ ≤ 2^(2:ℝ)*(N:ℝ)^(4/3:ℝ) := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
          _ = _ := by norm_num
      have k2 : cube N^2*(N:ℝ)^(4/3:ℝ) = (N:ℝ)^2 := by
        rw [← cube_sq, ← Real.rpow_add hN', show (2/3:ℝ)+4/3 = (2:ℕ) by norm_num,
          Real.rpow_natCast]
      have s2 : τ ≤ κc := (min_le_right _ _).trans (min_le_left _ _)
      have k3 : W*κc = κ*((n:ℝ)*q)^(4/3:ℝ)/(N:ℝ)^2 := by
        simp only [W, κc]; field_simp
      calc cube N^2*(W*(τ+2*κc)) ≤ cube N^2*(W*(κc+2*κc)) := by gcongr
        _ = 3*κ*(cube N^2*((n:ℝ)*q)^(4/3:ℝ))/(N:ℝ)^2 := by
            rw [show W*(κc+2*κc) = 3*(W*κc) by ring, k3]; ring
        _ ≤ 3*κ*(4*(cube N^2*(N:ℝ)^(4/3:ℝ)))/(N:ℝ)^2 := by
            have k4 : cube N^2*((n:ℝ)*q)^(4/3:ℝ) ≤ 4*(cube N^2*(N:ℝ)^(4/3:ℝ)) := by
              have := mul_le_mul_of_nonneg_left k1 (sq_nonneg (cube N)); linarith
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k4 (by positivity))
              (by positivity)
        _ = 12*κ := by rw [k2]; field_simp; ring
        _ ≤ ε₀ := by rw [hκ]; linarith
  -- the loss is small
  have hloss : cube N^2*histLoss φ Y P ≤ M+e := by
    have s1 : (N:ℝ)*histLoss φ Y P ≤ N*oracleLoss φ Y + e*cube N := hexcess.2
    have s3 : cube N*(cube N^2*histLoss φ Y P) ≤ cube N*(M+e) := by
      calc _ = cube N^3*histLoss φ Y P := by ring
        _ = (N:ℝ)*histLoss φ Y P := by rw [cube_pow]
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left s3 hTN
  have hsmall : histLoss φ Y P < ρ := by
    have ht := t4
    rw [div_lt_iff₀ hρ] at ht
    have s1 : cube N ≤ cube N^2 := le_self_pow₀ t1 two_ne_zero
    have s2 : cube N*ρ ≤ cube N^2*ρ := by gcongr
    exact lt_of_mul_lt_mul_left (by linarith : cube N^2*histLoss φ Y P < cube N^2*ρ)
      (by positivity)
  obtain ⟨b, hb1, hb2, hPb⟩ := last_knot hφ p1 hd (by linarith) (fun c => (hends c).2) hsmall
  have hBb := p3 b (by linarith) hb2 hPb
  obtain ⟨a, ha0, ha1, hPa, hBa⟩ : ∃ a, 0 ≤ a ∧ a ≤ d ∧ OracleCount.IsKnot P a ∧
      OracleCount.IsKnot B (u+w*a) := by
    obtain ⟨a, a1, a2, a3⟩ := first_knot hφ p1 hd (by linarith) (fun c => (hends c).1) hsmall
    exact ⟨a, a1.le, a2, a3, p3 a a1 (by linarith) a3⟩
  have hbet := hB.between hD hf h huD hvD hS hn t0 p1 ha0 (by linarith) hb2.le hPa hPb hBa hBb
    (fun e he => p4 (by
      obtain ⟨x1, x2, x3⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨x1, le_trans ?_ x2, x3.trans ?_⟩
      · have := mul_nonneg hw.le ha0; linarith
      · nlinarith))
  have hlawP := hlaw P ⟨hexcess, q*n/N, a, b, W*τ, ?_, ?_, ha0, ha1, hb1, hb2.le, ?_, hbet⟩
  · exact unit_to_inside_rel h hS hn t0 p1 hhi r2 hηε hc₀ hJ hε₁ hε₁c hε.le h4 p5 hlawP
  · rw [div_le_div_iff₀ two_pos hN']; linarith
  · rw [div_le_iff₀ hN']; linarith
  · have s1 : τ ≤ 1/((N:ℝ)^3*W+1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at s1
    show (N:ℝ)^3*(W*τ) ≤ 1
    linarith

end TameBins.Profile.Tails.CritD
