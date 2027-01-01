import BestWidth.HindsightMain
import Mathlib.Tactic

/-! # The loss for slope one, least width δ and price p

`unitRisk δ p` is defined by a derivative for least width one. `width_loss` shows that it is the
loss per unit of length of the penalised fit with bins of width δ or more, for x + W(x). This is
Brownian scaling, and it holds for all near best fits at once. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.SmallClaims
open Penalised Penalised.Local BestWidth

theorem wide_loss {d a b : ℝ} (hd : 0 < d) {l : List Bin} (h : BestWidth.Wide d a b l) (W : Path) (θ : ℝ) :
    total (integratedLoss W θ) l = total (risk W θ) l := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [bin_integratedLoss W θ (by linarith), ih]

/-- **Brownian scaling.** Observe dY = x dx + dW on [0,L]. Take any fit with bins of width at least
δ whose penalised cost is within s(L) = o(L) of the best. Its loss divided by L is close to
R(δ,p) = `unitRisk δ p`, up to an error G that is the same for all such fits and whose mean is
below ε for all large L. -/
theorem width_loss {δ p ε : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) {s : ℝ → ℝ}
    (hs' : Tendsto (fun L => s L/L) atTop (𝓝 0)) (hε : 0 < ε) :
    ∃ G : ℝ → Path → ℝ, Dom G ε ∧ ∀ᶠ L in atTop, ∀ W l, NearBest (s L) L W δ p l →
      |total (integratedLoss W 1) l/L - unitRisk δ p| ≤ G L W := by
  have h1 := limitCost_deriv δ hp
  obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ : ∃ q : ℝ,
      (unitRisk δ p - ε/4 < (limitCost δ p q - limitCost δ p 0)/q ∧
        (limitCost δ p (-q) - limitCost δ p 0)/(-q) < unitRisk δ p + ε/4) ∧ q ∈ Ioo (0:ℝ) (1/4) := by
    have a1 := h1.tendsto_slope_zero_right.eventually_const_lt
      (show unitRisk δ p - ε/4 < unitRisk δ p by linarith)
    have hneg : Tendsto (fun q : ℝ => -q) (𝓝[>] 0) (𝓝[<] 0) := by
      simpa using tendsto_neg_nhdsGT (a := (0:ℝ))
    have a2 := hneg.eventually (h1.tendsto_slope_zero_left.eventually_lt_const
      (show unitRisk δ p < unitRisk δ p + ε/4 by linarith))
    obtain ⟨q, ⟨b1, b2⟩, b3⟩ := ((a1.and a2).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num))).exists
    simp only [zero_add, smul_eq_mul, inv_mul_eq_div] at b1 b2
    exact ⟨q, ⟨b1, b2⟩, b3⟩
  have hq0 := hq.1
  have q1 : |q| ≤ 1/2 := by rw [abs_of_pos hq0]; linarith [hq.2]
  have q2 : |-q| ≤ 1/2 := by rwa [abs_neg]
  have hη : 0 < q*(ε/8) := by positivity
  refine ⟨fun L W => ε/4 + (1/q)*(err δ p 0 L W + err δ p q L W + err δ p (-q) L W + s L/L), ?_, ?_⟩
  · have h2 : Dom (fun L _ => s L/L) (q*(ε/8)) := (Dom.const (q*(ε/8))).mono le_rfl
      ((hs'.eventually_lt_const hη).mono fun L hL _ => hL.le)
    refine ((Dom.const (ε/4)).add ((((err_dom hδ hp (by norm_num) hη).add (err_dom hδ hp q1 hη)).add
      (err_dom hδ hp q2 hη)).add h2 |>.mul (by positivity : 0 ≤ 1/q))).mono ?_
      (Eventually.of_forall fun _ _ => le_rfl)
    have : (1/q)*(q*(ε/8) + q*(ε/8) + q*(ε/8) + q*(ε/8)) = ε/2 := by field_simp; ring
    linarith
  · filter_upwards [eventually_ge_atTop δ] with L hL W l hw'
    have hw := hw'.1
    obtain ⟨k, hk, he⟩ := best_attained' hδ hL p 0 W
    have hl := hw'.2 k hk
    rw [he] at hl
    have hL0 : 0 < L := by linarith
    rw [wide_loss hδ hw]
    have g1 := best_le hδ hL p q W hw
    have g2 := best_le hδ hL p (-q) W hw
    rw [total_tilt] at g1 g2
    obtain ⟨r, hr⟩ : ∃ r, r = total (risk W 1) l/L := ⟨_, rfl⟩
    have er : total (risk W 1) l = r*L := by rw [hr]; field_simp
    rw [← hr]
    have k1 : best δ p q L W/L ≤ best δ p 0 L W/L + s L/L + q*r := by
      rw [← add_div, div_add' _ _ _ hL0.ne']; gcongr; rw [er] at g1; linarith
    have k2 : best δ p (-q) L W/L ≤ best δ p 0 L W/L + s L/L - q*r := by
      rw [← add_div, div_sub' hL0.ne']; gcongr; rw [er] at g2; linarith
    have e0 := abs_le.1 (le_refl (err δ p 0 L W))
    have e1 := abs_le.1 (le_refl (err δ p q L W))
    have e2 := abs_le.1 (le_refl (err δ p (-q) L W))
    rw [lt_div_iff₀ hq0] at hq1
    rw [div_lt_iff_of_neg (by linarith)] at hq2
    set E := err δ p 0 L W + err δ p q L W + err δ p (-q) L W + s L/L
    have p1 : 0 ≤ err δ p q L W := abs_nonneg _
    have p2 : 0 ≤ err δ p (-q) L W := abs_nonneg _
    have m1 : q*(unitRisk δ p - r) ≤ q*(ε/4) + E := by
      simp only [E]; linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]
    have m2 : q*(r - unitRisk δ p) ≤ q*(ε/4) + E := by
      simp only [E]; linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2]
    have m3 : q*(ε/4 + 1/q*E) = q*(ε/4) + E := by field_simp
    rw [← m3] at m1 m2
    exact abs_le.2 ⟨by linarith [le_of_mul_le_mul_left m1 hq0], le_of_mul_le_mul_left m2 hq0⟩

end OracleCount.SmallClaims
