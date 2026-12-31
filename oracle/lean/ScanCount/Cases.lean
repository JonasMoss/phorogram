import ScanCount.Stage
import Mathlib.Tactic

/-! # The choice with too few or too many bins -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber CountCurve
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K : ℝ}

/-- **A fixed competitor.** Its cross term is small even after the factor L. -/
theorem Reg.anchor (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ U X) ∧ Integrable U (sampleLaw f n) ∧
      ∫ X, U X ∂sampleLaw f n ≤ ε/Extreme.Fast.gap w n ∧ (⌈dd w n⌉₊:ℝ)*w n ≤ 1 ∧ 0 < ⌈dd w n⌉₊ ∧
      1 ≤ (⌈dd w n⌉₊:ℝ)/dd w n ∧ (⌈dd w n⌉₊:ℝ)/dd w n ≤ 2 ∧
      ∀ X σ l, dd w n^2*σ ≤ 1 → Best X (w n) σ l → l.length = ⌈dd w n⌉₊ →
        rr f X (dd w n) l ≤ K^2 + 1 + U X := by
  have hF := h.F_pos
  have hK := h.K_pos
  filter_upwards [(dd_top hw).eventually_ge_atTop 1, hw.gap_top.eventually_ge_atTop 1, hw.positive,
    (width_zero hw).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)), hw.gap_le,
    log_dd hw 1 (show 0 < 8*F*K^2/ε^2 by positivity), eventually_gt_atTop 0]
    with n hd1 hL1 hw0 hdw hL2 hrate hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set d := dd w n
  set Λ := Extreme.Fast.gap w n
  have hd : 0 < d := by linarith
  have hL : 0 < Λ := by linarith
  have hnd : (n:ℝ) = Λ*d^3 := dd_cube hL
  set k := ⌈d⌉₊
  have a1 : d ≤ k := Nat.le_ceil _
  have a2 : (k:ℝ) ≤ d + 1 := (Nat.ceil_lt_add_one hd.le).le
  have hk0 : (0:ℝ) < k := by linarith
  have hk : 0 < k := by exact_mod_cast hk0
  have hkw : (k:ℝ)*w n ≤ 1 := by
    calc (k:ℝ)*w n ≤ (2*d)*w n := by gcongr; linarith
      _ ≤ 1 := by linarith
  obtain ⟨m, m1, m2, m3⟩ := h.even hk hkw
  have m3 := m3 hw0
  obtain ⟨c1, c2⟩ := h.cen_second hn hw0 m1
  set J := ∫ X, |ShortBins.total (cen f X) m| ∂sampleLaw f n
  have hb : d^2*ShortBins.total (ShortBins.bias f) m ≤ K^2 := by
    calc _ ≤ d^2*(K^2/k^2) := by gcongr
      _ = K^2*(d/k)^2 := by field_simp
      _ ≤ K^2*1 := by
          gcongr
          exact pow_le_one₀ (by positivity) (by rw [div_le_one hk0]; exact a1)
      _ = K^2 := mul_one _
  refine ⟨fun X => 2*d^2*|ShortBins.total (cen f X) m|, fun X => by positivity, c1.const_mul _, ?_, hkw, hk,
    by rw [le_div_iff₀ hd]; linarith, by rw [div_le_iff₀ hd]; linarith, fun X σ l hσ hl hlen => ?_⟩
  · rw [integral_const_mul]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    calc (2*d^2*J)^2 = 4*d^4*J^2 := by ring
      _ ≤ 4*d^4*(F/n*ShortBins.total (ShortBins.bias f) m) := by gcongr
      _ = 4*d^2*(F/n)*(d^2*ShortBins.total (ShortBins.bias f) m) := by ring
      _ ≤ 4*d^2*(F/n)*K^2 := by gcongr
      _ = 4*F*K^2*Λ/(d*Λ^2) := by rw [hnd]; field_simp
      _ ≤ 4*F*K^2*(2*Real.log n)/(d*Λ^2) := by gcongr
      _ = (8*F*K^2*Real.log n^1)/(d*Λ^2) := by ring
      _ ≤ (ε^2*d)/(d*Λ^2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hrate
          linarith
      _ = (ε/Λ)^2 := by field_simp
  · have g1 := hl.rr_le (f := f) (d := d) h.dens.cont hn hw0 m1 (m2.trans hlen.symm)
    have g2 := rr_eq f X d m
    have g3 := h.nn_nonneg (X := X) hw0 m1 d
    have g4 : xx f X d m ≤ 2*d^2*|ShortBins.total (cen f X) m| := by
      have := mul_le_mul_of_nonneg_left (le_abs_self (ShortBins.total (cen f X) m)) (sq_nonneg d)
      unfold xx; linarith
    have g5 : bb f d m ≤ K^2 := hb
    linarith

variable {f₀ : ℝ → ℝ} {c₁ P η d w τ c₀ : ℝ} {n : ℕ} {Y : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}

/-- **Too few bins.** -/
theorem Stage.few (S : Stage f₀ g c₁ F K P η d w n Y) (hc : Fits w τ c) (hτ : d^2*τ ≤ 1) (hc₀ : 0 < c₀)
    (hleast : ∀ (w : ℝ) (l : List (ℝ × ℝ)), 0 < w → Chain w 0 1 l → 0 < l.length →
      c₀/(l.length:ℝ)^2 ≤ ShortBins.total (ShortBins.bias (ext f₀)) l)
    (hη : η*(12*K^2) ≤ c₀) (hη' : η*(3*F+12) ≤ 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᵐ X ∂sampleLaw f₀ n, ∀ (k : Numbers w) (u : ℝ), ((k:ℕ):ℝ)/d ≤ 1 →
      4*(C + F + 5) ≤ c₀/(((k:ℕ):ℝ)/d)^2 → 0 ≤ u →
      c₀/(((k:ℕ):ℝ)/d)^2 ≤ lo f₀ d c k X ∧
      (su (ext f₀) d (c k) X + gp f₀ d c k ≤ C + u → lo f₀ d c k X ≤ 8*u + 17*Y X) := by
  have hF := S.reg.F_pos
  have hK := S.reg.K_pos
  have hd := S.d_pos
  filter_upwards [S.facts] with X hX k u hk1 hk2 hu
  obtain ⟨l, l1, l2, l3, l4⟩ := S.list hc k X
  have hk0 := S.pos k
  have hkn : (0:ℝ) < ((k:ℕ):ℝ) := by exact_mod_cast k.2.1
  have y0 := S.Y0 X
  set κ := ((k:ℕ):ℝ)/d with hκ
  have b1 : c₀/κ^2 ≤ bb (ext f₀) d l := by
    have := hleast w l S.w_pos l1.chain (by rw [l2]; exact k.2.1)
    rw [l2] at this
    calc c₀/κ^2 = d^2*(c₀/((k:ℕ):ℝ)^2) := by rw [hκ]; field_simp
      _ ≤ _ := by unfold bb; gcongr
  have n0 := S.reg.nn_nonneg (X := X) S.w_pos l1.chain d
  refine ⟨by rw [l4]; linarith, fun hcrit => ?_⟩
  have e1 := (S.gp_low hc k).2
  have e2 := S.lo_mean hc hτ k
  have n1 := hX.top l l1.chain
  have x1 := abs_le.mp (hX.cross l l1.chain)
  have r1 := rr_eq (ext f₀) X d l
  rw [l2] at n1
  change _ ≤ F*κ + η*(1+κ) + Y X at n1
  change _ ≤ 3*K^2/κ^2 + 3*(F+1)*κ + 9 at e2
  rw [l3] at hcrit
  rw [l4]
  set b := bb (ext f₀) d l
  set ν := nn (ext f₀) X d l
  have b0 : 0 ≤ b := (by positivity : 0 ≤ c₀/κ^2).trans b1
  have h1 : η*∫ X, lo f₀ d c k X ∂sampleLaw f₀ n ≤ b/4 + 1 := by
    have h2 : 3*(F+1)*κ ≤ 3*(F+1) := mul_le_of_le_one_right (by positivity) hk1
    have h3 := mul_le_mul_of_nonneg_left (e2.trans (by linarith : _ ≤ 3*K^2/κ^2 + (3*F+12))) S.η_pos.le
    have h4 : η*(3*K^2/κ^2) ≤ b/4 := by
      calc η*(3*K^2/κ^2) = η*(12*K^2)/κ^2/4 := by ring
        _ ≤ c₀/κ^2/4 := by gcongr
        _ ≤ b/4 := by linarith
    linarith
  have h5 : η*b ≤ 1/4*b := mul_le_mul_of_nonneg_right S.η_half b0
  have h6 : F*κ ≤ F := mul_le_of_le_one_right hF.le hk1
  have h7 : η*(1+κ) ≤ 1/4*(1+1) := mul_le_mul S.η_half (by linarith) (by linarith) (by norm_num)
  have := S.η_half
  linarith

/-- **Too many bins.** -/
theorem Stage.over (S : Stage f₀ g c₁ F K P η d w n Y) (hc : Fits w τ c) (hτ : d^2*τ ≤ 1) {C G Λ : ℝ}
    (hL : 0 < Λ) (hG : 8*(C+5) ≤ 7*(G-1)) {W : (Fin n → ℝ) → ℝ} (hW0 : ∀ X, 0 ≤ W X) {M : ℝ} (hM : 1 ≤ M)
    (hW : ∀ (k : ℕ) (σ : ℝ) (e : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable e → (∀ X, NearBest w σ X (e X)) →
        d^2*σ ≤ 1 → M ≤ k/d → k*w ≤ 1 →
          G - 1 + k/d/Λ/4 ≤ -∫ X, su (ext f₀) d e X ∂sampleLaw f₀ n ∧
          ∀ X, -su (ext f₀) d e X ≤ 9/8*(-∫ X, su (ext f₀) d e X ∂sampleLaw f₀ n) + 3 + W X) :
    ∀ᵐ X ∂sampleLaw f₀ n, ∀ (k : Numbers w) (u : ℝ), M ≤ ((k:ℕ):ℝ)/d → 0 ≤ u →
      su (ext f₀) d (c k) X + gp f₀ d c k ≤ C + u →
        lo f₀ d c k X ≤ 5*(3*K^2+3*F+10)*(Λ*u + Λ*W X) + 8*Y X := by
  have hF := S.reg.F_pos
  filter_upwards [S.lo_top hc hτ] with X hX k u hk hu hcrit
  obtain ⟨q1, q2⟩ := hW k τ (c k) (hc.meas k) (hc.near k) hτ hk k.2.2
  have q2 := q2 X
  have e1 := (S.gp_low hc k).1
  have t1 := hX k
  have w0 := hW0 X
  set κ := ((k:ℕ):ℝ)/d with hκ
  have hκ1 : 1 ≤ κ := hM.trans hk
  have h1 : κ/Λ ≤ 5*(u + W X) := by linarith
  have h2 : κ ≤ 5*(Λ*u + Λ*W X) := by
    rw [div_le_iff₀ hL] at h1; linarith
  have h3 : 3*K^2/κ^2 ≤ 3*K^2*κ := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ κ*κ^2 := one_le_mul_of_one_le_of_one_le hκ1 (one_le_pow₀ hκ1)
    calc 3*K^2 = 3*K^2*1 := (mul_one _).symm
      _ ≤ 3*K^2*(κ*κ^2) := by gcongr
      _ = _ := by ring
  have h4 : (3*K^2+3*F+10)*κ ≤ (3*K^2+3*F+10)*(5*(Λ*u + Λ*W X)) := by gcongr
  linarith

end OracleCount.ScanCount
