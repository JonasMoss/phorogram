import ScanCount.Lower
import ScanCount.Cross
import ScanCount.Trial
import Mathlib.Tactic

/-! # The facts about all partitions used in the choice of the number of bins -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- The squared bias, the squared error and the cross term in units of 1/d². -/
def bb (f : ℝ → ℝ) (d : ℝ) (l : List (ℝ × ℝ)) : ℝ := d^2*ShortBins.total (ShortBins.bias f) l
def nn (f : ℝ → ℝ) (X : Fin n → ℝ) (d : ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  d^2*ShortBins.total (ShortBins.noise f X) l
def xx (f : ℝ → ℝ) (X : Fin n → ℝ) (d : ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  2*(d^2*ShortBins.total (cen f X) l)

theorem rr_eq (f : ℝ → ℝ) (X : Fin n → ℝ) (d : ℝ) (l : List (ℝ × ℝ)) :
    rr f X d l = bb f d l - nn f X d l + xx f X d l := rfl

/-- The facts for all partitions with bins of width at least w. -/
structure Facts (f g : ℝ → ℝ) (F P η d w : ℝ) (X : Fin n → ℝ) (y : ℝ) : Prop where
  low : ∀ l, Chain w 0 1 l → ∀ p q, F ≤ 2*p → p ≤ P → 0 ≤ q → q ≤ 8 →
    q^(1/3:ℝ)*curve f g p ≤ q*bb f d l - nn f X d l + p*(l.length/d) + η*(1+l.length/d) + y
  top : ∀ l, Chain w 0 1 l → nn f X d l ≤ F*(l.length/d) + η*(1+l.length/d) + y
  cross : ∀ l, Chain w 0 1 l → |xx f X d l| ≤ η*bb f d l + η + y

theorem const_total (s : ℝ) (l : List (ℝ × ℝ)) : ShortBins.total (fun _ => s) l = s*l.length := by
  have := total_mul s (fun _ => 1) l
  simp only [mul_one] at this
  rw [this, total_one]

/-- The least width cutoff vanishes on the scale 1/d. -/
theorem cutoff_zero {w : ℕ → ℝ} (hw : Dense w) : Tendsto (fun n => cutoff w n*dd w n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1/(Extreme.Fast.gap w n)^6) atTop (𝓝 0) := by
    simp only [one_div]
    exact ((tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp hw.gap_top).inv_tendsto_atTop
  refine h1.congr' ?_
  filter_upwards [(dd_top hw).eventually_gt_atTop 0] with n hd
  unfold cutoff Extreme.Fast.splitAt
  field_simp

theorem Reg.facts (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) (P : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ η ∧ ∀ᵐ X ∂sampleLaw f n, Facts f g F P η (dd w n) (w n) X (Y X) := by
  have hF := h.F_pos
  obtain ⟨D₀, hD, β, hβ, hlow⟩ := h.chain_low P (show 0 < η/3 by positivity)
  filter_upwards [noise_fact h hw (show 0 < η/3 by positivity), cross_fact h hw (show 0 < η/3 by positivity),
    (dd_top hw).eventually_ge_atTop D₀, (dd_top hw).eventually_gt_atTop 0,
    (cutoff_zero hw).eventually (gt_mem_nhds hβ), hw.positive]
    with n ⟨Y, Y0, Yi, Ym, hY⟩ ⟨Z, Z0, Zi, Zm, hZ⟩ d1 d2 u1 hw0
  refine ⟨fun X => Y X + Z X, fun X => add_nonneg (Y0 X) (Z0 X), Yi.add Zi, by
    rw [integral_add Yi Zi]; linarith, ?_⟩
  filter_upwards [hY, hZ] with X hY hZ
  have y0 := Y0 X
  have z0 := Z0 X
  have k0 : ∀ l : List (ℝ × ℝ), 0 ≤ (l.length:ℝ)/dd w n := fun l => by positivity
  refine ⟨fun l hl p q h1 h2 h3 h4 => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · have g1 := hlow p q (dd w n) (cutoff w n) (w n) 0 1 l h1 h2 h3 h4 d1 u1.le hw0 hl le_rfl le_rfl
    have g2 := hY l hl p h1
    have e1 : ShortBins.total (fun e => p - charge f (cutoff w n) p e + η/3) l +
        ShortBins.total (charge f (cutoff w n) p) l = (p+η/3)*l.length := by
      rw [← total_add, ← const_total]
      congr 1; funext e; ring
    have e2 : ShortBins.total (fun e => p - charge f (cutoff w n) p e + η/3) l/dd w n +
        ShortBins.total (charge f (cutoff w n) p) l/dd w n = (p+η/3)*(l.length/dd w n) := by
      rw [← add_div, e1]; ring
    have := mul_nonneg hη.le (k0 l)
    change q^(1/3:ℝ)*(∫ x in (0:ℝ)..1, phi f g p x) ≤ _
    unfold bb nn
    linarith
  · have g2 := hY l hl F (by linarith)
    have g3 : ShortBins.total (charge f (cutoff w n) F) l ≤ F*l.length := by
      rw [← const_total]
      refine total_mono fun e he => ?_
      obtain ⟨m1, m2, m3⟩ := Chain.mem hl hw0 e he
      unfold charge
      split_ifs
      · exact le_rfl
      · have := (h.avg_mem m1 (by linarith) m3).2
        exact max_le (by linarith) hF.le
    have g4 := div_le_div_of_nonneg_right g3 d2.le
    have := mul_nonneg hη.le (k0 l)
    rw [mul_div_assoc] at g4
    unfold nn
    linarith
  · have g1 := hZ l hl
    have : 0 ≤ bb f (dd w n) l := by
      unfold bb
      refine mul_nonneg (sq_nonneg _) (List.sum_nonneg fun x hx => ?_)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact intervalIntegral.integral_nonneg (by linarith [(Chain.mem hl hw0 e he).2.1]) fun x _ => sq_nonneg _
    have := mul_nonneg hη.le this
    unfold xx
    unfold bb at this ⊢
    linarith

/-! ### The least squared bias -/

theorem Reg.curve_pos (h : Reg f g c F K) : 0 < curve f g F := by
  have hF := h.F_pos
  obtain ⟨x, hx, hgx⟩ := h.moves
  have e : ∀ y ∈ Icc (0:ℝ) 1, ps F (f y) = F := fun y hy => by
    unfold ps; rw [max_eq_right (by linarith [h.high y hy]), sub_zero]
  refine intervalIntegral.integral_pos zero_lt_one (h.phi_cont F) (fun y hy =>
    (h.phi_bound (P := F) (by linarith) le_rfl ⟨hy.1.le, hy.2⟩).1) ⟨x, hx, ?_⟩
  unfold phi psi
  rw [e x hx]
  positivity

/-- **The squared bias of k bins is at least of order 1/k².** -/
theorem Reg.least (h : Reg f g c F K) : ∃ c₀ > 0, ∀ (w : ℝ) (l : List (ℝ × ℝ)), 0 < w → Chain w 0 1 l →
    0 < l.length → c₀/(l.length:ℝ)^2 ≤ ShortBins.total (ShortBins.bias f) l := by
  have hF := h.F_pos
  have hH := h.curve_pos
  set H := curve f g F
  obtain ⟨D₀, hD, β, hβ, hlow⟩ := h.chain_low F (show 0 < H/4 by positivity)
  set D := max D₀ (4*(F+H/4)/H)
  have hD1 : 0 < D := hD.trans_le (le_max_left _ _)
  refine ⟨H/(2*D^2), by positivity, fun w l hw hl hk => ?_⟩
  have hk0 : (0:ℝ) < l.length := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ l.length := by exact_mod_cast hk
  have g1 := hlow F 1 (D*l.length) 0 w 0 1 l (by linarith) le_rfl zero_le_one (by norm_num)
    ((le_max_left _ _).trans (le_mul_of_one_le_right hD1.le hk1)) (by rw [zero_mul]; exact hβ.le) hw hl le_rfl le_rfl
  have g2 : ShortBins.total (fun e => F - charge f 0 F e + H/4) l ≤ (F+H/4)*l.length := by
    rw [← const_total]
    refine total_mono fun e he => ?_
    obtain ⟨m1, m2, m3⟩ := Chain.mem hl hw e he
    unfold charge
    rw [ite_eq_right (by linarith)]
    linarith [le_max_right (avg f e - F) 0]
  have g3 : ShortBins.total (fun e => F - charge f 0 F e + H/4) l/(D*l.length) ≤ H/4 := by
    rw [div_le_iff₀ (by positivity)]
    refine g2.trans ?_
    have : 4*(F+H/4)/H ≤ D := le_max_right _ _
    rw [div_le_iff₀ hH] at this
    nlinarith
  rw [Real.one_rpow] at g1
  change 1*H ≤ _ at g1
  have g4 : H/2 ≤ (D*l.length)^2*ShortBins.total (ShortBins.bias f) l := by linarith
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith

end OracleCount.ScanCount
