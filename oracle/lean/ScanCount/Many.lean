import ScanCount.Grow
import Mathlib.Tactic

/-! # Every fit with many bins has a low score, and what this says about its loss -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w σ d : ℝ}

theorem Reg.bb_nonneg (_h : Reg f g c F K) (hw : 0 < w) (hl : Chain w 0 1 l) (d : ℝ) : 0 ≤ bb f d l := by
  unfold bb
  refine mul_nonneg (sq_nonneg _) (List.sum_nonneg fun x hx => ?_)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact intervalIntegral.integral_nonneg (by linarith [(Chain.mem hl hw e he).2.1]) fun x _ => sq_nonneg _

theorem Reg.nn_nonneg (_h : Reg f g c F K) (hw : 0 < w) (hl : Chain w 0 1 l) (d : ℝ) : 0 ≤ nn f X d l := by
  unfold nn
  refine mul_nonneg (sq_nonneg _) (List.sum_nonneg fun x hx => ?_)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact ShortBins.noise_nonneg (by linarith [(Chain.mem hl hw e he).2.1])

/-- **Every fit with many bins has a low score.** -/
theorem Reg.many (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) {G : ℝ} (hG : 0 ≤ G) : ∃ M ≥ 1, ∀ ε > 0,
    ∀ᶠ n : ℕ in atTop, ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧ Integrable W (sampleLaw f n) ∧
      ∫ X, W X ∂sampleLaw f n ≤ ε ∧ ∀ᵐ X ∂sampleLaw f n, ∀ σ l, dd w n^2*σ ≤ 1 → Best X (w n) σ l →
        M ≤ l.length/dd w n → G + l.length/dd w n/Extreme.Fast.gap w n/4 - W X ≤ -rr f X (dd w n) l := by
  have hF := h.F_pos
  have hK := h.K_pos
  obtain ⟨C, hC, htop⟩ := h.even_top hw
  set K₂ := 2*(G+C) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set M := 1 + 2*(G + K₂/4 + K^2 + 2)/F with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2*(G + K₂/4 + K^2 + 2)/F := by positivity
    linarith
  refine ⟨M, hM1, fun ε hε => ?_⟩
  obtain ⟨P, hP, ht⟩ := h.trial hw one_pos (show (1:ℝ) ≤ M+1 by linarith) (show 0 < min 1 (ε/2) by positivity)
  filter_upwards [htop (ε/2) (by positivity), ht, (dd_top hw).eventually_ge_atTop 1, hw.gap_top.eventually_ge_atTop 1,
    hw.positive, ((gap_width hw).const_mul (2*K₂)).eventually (gt_mem_nhds (show 2*K₂*0 < 1 by norm_num)),
    eventually_gt_atTop 0] with n ⟨W, W0, Wi, Wm, hW⟩ ⟨Y, Y0, Yi, Ym, hY⟩ hd1 hL1 hw0 hgw hn
  set d := dd w n
  set Λ := Extreme.Fast.gap w n
  have hd : 0 < d := by linarith
  have hL : 0 < Λ := by linarith
  refine ⟨fun X => W X + Y X, fun X => add_nonneg (W0 X) (Y0 X), Wi.add Yi, by
    rw [integral_add Wi Yi]; linarith [min_le_right 1 (ε/2)], ?_⟩
  filter_upwards [hY] with X hY σ l hσ hl hk
  have w0 := W0 X
  have y0 := Y0 X
  set κ := (l.length:ℝ)/d with hκ
  have hlen : (l.length:ℝ) = κ*d := by rw [hκ]; field_simp
  rcases le_total K₂ (κ/Λ) with h1 | h1
  · have h2 := hW X σ l hσ hl (by
      rw [hlen]; exact le_mul_of_one_le_left hd.le (hM1.trans hk))
    linarith
  · have hk2 : κ ≤ K₂*Λ := by rwa [div_le_iff₀ hL] at h1
    set k₀ := ⌈M*d⌉₊
    have a1 : M*d ≤ k₀ := Nat.le_ceil _
    have a2 : (k₀:ℝ) ≤ M*d + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have a3 : M ≤ (k₀:ℝ)/d := by rwa [le_div_iff₀ hd]
    have a4 : (k₀:ℝ)/d ≤ M + 1 := by rw [div_le_iff₀ hd]; linarith
    obtain ⟨p, p1, p2, m, m1, m2, m3⟩ := hY k₀ (hM1.trans a3) a4
    have a5 : m.length ≤ l.length := by
      rw [m2]; refine Nat.ceil_le.mpr ?_
      rw [hlen]; gcongr
    have a6 : 2*((l.length:ℝ)*w n) ≤ 1 := by
      calc 2*((l.length:ℝ)*w n) = 2*(κ*(d*w n)) := by rw [hlen]; ring
        _ ≤ 2*(K₂*Λ*(d*w n)) := by gcongr
        _ = 2*K₂*(Λ*(d*w n)) := by ring
        _ ≤ 1 := hgw.le
    have a7 := hl.grow (f := f) h.dens.cont hn hw0 m1 a5 a6 d
    have a8 := h.high_price p1 one_pos (le_refl 1)
    have a9 : F/2*(M-1) ≤ p*((k₀:ℝ)/d-1) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have b1 : F/2*(M-1) = G + K₂/4 + K^2 + 2 := by rw [hM]; field_simp; ring
    have b2 := min_le_left 1 (ε/2)
    have b3 : K^2/1^2 = K^2 := by norm_num
    rw [b3] at a8
    linarith

/-- **The loss follows from the score.** -/
theorem Facts.loss_low (hZ : Facts f g F P η d w X y) (hη : η ≤ 1/2) (hl : Chain w 0 1 l) (hb : 0 ≤ bb f d l) :
    -rr f X d l - η - y ≤ bb f d l + nn f X d l ∧
      bb f d l + nn f X d l - rr f X d l ≥ -2*rr f X d l + 3/2*bb f d l - η - y := by
  have h1 := abs_le.mp (hZ.cross l hl)
  have h2 := rr_eq f X d l
  have h3 : η*bb f d l ≤ 1/2*bb f d l := by gcongr
  constructor <;> linarith

/-- The loss of a fit is at most a multiple of its number of bins. -/
theorem Reg.loss_top (h : Reg f g c F K) (hZ : Facts f g F P η d w X y) (hη0 : 0 < η) (hη : η ≤ 1/2)
    (hy : 0 ≤ y) (hn : 0 < n) (hw : 0 < w) (hd : 0 < d) (hl : Best X w σ l) (hσ : d^2*σ ≤ 1) (hk : 0 < l.length) :
    bb f d l + nn f X d l ≤ 3*K^2/(l.length/d)^2 + 3*(F+1)*(l.length/d) + 7 + 8*y := by
  have hF := h.F_pos
  have hk0 : (0:ℝ) < l.length := by exact_mod_cast hk
  have hkw : (l.length:ℝ)*w ≤ 1 := by
    have h1 : ShortBins.total (fun _ => w) l ≤ ShortBins.total (fun e => e.2-e.1) l :=
      total_mono fun e he => (Chain.mem hl.chain hw e he).2.1
    rw [const_total, Chain.length hl.chain, sub_zero] at h1
    linarith
  obtain ⟨m, m1, m2, m3⟩ := h.even hk hkw
  have m3 := m3 hw
  have g1 := hl.rr_le (f := f) (d := d) h.dens.cont hn hw m1 m2
  have e1 := rr_eq f X d l
  have e2 := rr_eq f X d m
  have b1 := h.bb_nonneg hw hl.chain d
  have b2 := h.bb_nonneg hw m1 d
  have n2 := h.nn_nonneg (X := X) hw m1 d
  have x1 := abs_le.mp (hZ.cross l hl.chain)
  have x2 := abs_le.mp (hZ.cross m m1)
  have n1 := hZ.top l hl.chain
  have b3 : bb f d m ≤ K^2/(l.length/d)^2 := by
    calc bb f d m ≤ d^2*(K^2/(l.length:ℝ)^2) := by unfold bb; gcongr
      _ = _ := by field_simp
  set κ := (l.length:ℝ)/d
  have hκ : 0 < κ := by positivity
  have c1 : η*bb f d l ≤ 1/2*bb f d l := by gcongr
  have c2 : η*bb f d m ≤ 1/2*bb f d m := by gcongr
  have c3 : η*(1+κ) ≤ 1/2*(1+κ) := by gcongr
  have e3 : 3*K^2/κ^2 = 3*(K^2/κ^2) := by ring
  rw [e3]
  linarith

end OracleCount.ScanCount
