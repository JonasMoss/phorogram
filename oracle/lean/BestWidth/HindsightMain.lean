module
public import BestWidth.Hindsight
import Mathlib.Tactic

/-! The limit of the least loss over all widths and prices is the least constant. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {d p q ε : ℝ} {s : ℝ → ℝ}

theorem err_dom (hd : 0 < d) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (hε : 0 < ε) : Dom (err d p q) ε :=
  best_l1 hd hp hq hε

/-- Above: the exact fit at the best width and price. -/
theorem hindsight_upper (hs : ∀ L, 0 ≤ s L) (hε : 0 < ε) :
    ∃ G : ℝ → Path → ℝ, (∀ L W, 0 ≤ G L W) ∧ Dom G ε ∧
      ∀ᶠ L in atTop, ∀ W, hindsight (s L) L W-bestUnitRisk ≤ G L W := by
  obtain ⟨d,p,hd,hp,hb⟩ := best_attained
  have h1 := (limitCost_deriv d hp).tendsto_slope_zero_left
  obtain ⟨q,hq,hq0⟩ := ((h1.eventually_lt_const (show unitRisk d p < bestUnitRisk+ε/2 by linarith)).and
    (Ioo_mem_nhdsLT (show (-1/4:ℝ) < 0 by norm_num))).exists
  have hq1 : |q| ≤ 1/2 := abs_le.mpr ⟨by linarith [hq0.1],by linarith [hq0.2]⟩
  have hq2 : 0 < -q := by linarith [hq0.2]
  rw [zero_add,smul_eq_mul,inv_mul_eq_div] at hq
  have hη : 0 < -q*(ε/4) := by positivity
  refine ⟨fun L W => ε/2+(1/(-q))*(err d p 0 L W+err d p q L W),fun L W => ?_,?_,?_⟩
  · have : 0 ≤ err d p 0 L W+err d p q L W := add_nonneg (abs_nonneg _) (abs_nonneg _)
    positivity
  · refine ((Dom.const (ε/2)).add (((err_dom hd hp (by norm_num) hη).add
      (err_dom hd hp hq1 hη)).mul (by positivity : 0 ≤ 1/(-q)))).mono (le_of_eq ?_)
      (Eventually.of_forall fun _ _ => le_rfl)
    have : q ≠ 0 := by linarith
    field_simp; ring
  · filter_upwards [eventually_ge_atTop d] with L hL W
    have hL0 : 0 < L := by linarith
    obtain ⟨l,hl,hw,he⟩ := exact_fit hd hL hp (hs L) W
    have g1 := best_le hd hL p q W hw
    rw [total_q,he] at g1
    have g2 : total (risk W 1) l/L ≤ (best d p 0 L W/L-best d p q L W/L)/(-q) := by
      rw [le_div_iff₀ hq2,← sub_div,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hL0.le
    have g3 := le_abs_self (best d p 0 L W/L-limitCost d p 0)
    have g4 := neg_abs_le (best d p q L W/L-limitCost d p q)
    change _ ≤ err _ _ _ _ _ at g3
    change -err _ _ _ _ _ ≤ _ at g4
    have g5 : (best d p 0 L W/L-best d p q L W/L)/(-q) ≤
        (limitCost d p q-limitCost d p 0)/q+(1/(-q))*(err d p 0 L W+err d p q L W) := by
      have : (limitCost d p q-limitCost d p 0)/q+(1/(-q))*(err d p 0 L W+err d p q L W) =
          (limitCost d p 0-limitCost d p q+(err d p 0 L W+err d p q L W))/(-q) := by
        have : q ≠ 0 := by linarith
        field_simp; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hq2.le
    linarith [hindsight_le hL0 hl]

/-- Below: a finite grid on the compact set of widths and prices. -/
theorem hindsight_lower (hs : ∀ L, 0 ≤ s L) (hs' : Tendsto (fun L => s L/L) atTop (𝓝 0)) (hε : 0 < ε) :
    ∃ G : ℝ → Path → ℝ, (∀ L W, 0 ≤ G L W) ∧ Dom G ε ∧
      ∀ᶠ L in atTop, ∀ W, bestUnitRisk-hindsight (s L) L W ≤ G L W := by
  classical
  have hK := bestUnitRisk_pos
  set K := bestUnitRisk
  obtain ⟨C,hC,htoll⟩ := toll_dom
  set η := ε/4
  have hη : 0 < η := by positivity
  let A := K*C/η+1
  have hA : 0 < A := by positivity
  obtain ⟨d₀,D,P,h0,h0D,hP,hbox⟩ := box (le_max_right K 1) A
  set M := max K 1
  have hD : 0 < 2*D := by linarith
  -- a corner for each point of the box
  have hc (z : ℝ × ℝ) (hz : z ∈ Icc d₀ D ×ˢ Icc 0 P) := corner (h0.trans_le hz.1.1) hz.2.1 hη
  choose! q r hq hq2 hr hrd hcor using hc
  obtain ⟨t,htB,htc⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc d₀ D ×ˢ Icc 0 P)).elim_nhds_subcover
    (fun z => Metric.closedBall z (r z)) fun z hz => Metric.closedBall_mem_nhds z (hr z hz)
  let E (z : ℝ × ℝ) (L : ℝ) (W : Path) := (1/q z)*(err (z.1-r z) (max (z.2-r z) 0) (q z) L W+
    err (z.1+r z) (z.2+r z) 0 L W+s L/L)
  let F (L : ℝ) (W : Path) := (K/A)*(toll W (max L 0)/L)+K*(err (2*D) 0 0 L W+err d₀ P 0 L W)
  have hE0 (z) (hz : z ∈ t) (L : ℝ) (hL : 0 ≤ L) (W : Path) : 0 ≤ E z L W :=
    mul_nonneg (one_div_nonneg.mpr (hq z (htB z hz)).le)
      (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (div_nonneg (hs L) hL))
  have hF0 (L : ℝ) (hL : 0 ≤ L) (W : Path) : 0 ≤ F L W := by
    have h1 := toll_nonneg W (b := max L 0) (le_max_right _ _)
    have h2 : 0 ≤ err (2*D) 0 0 L W := abs_nonneg _
    have h3 : 0 ≤ err d₀ P 0 L W := abs_nonneg _
    unfold F; positivity
  let c : ℝ := t.card+1
  have hc0 : 0 < c := by positivity
  have hEd (z) (hz : z ∈ t) : Dom (E z) (η/c) := by
    have hz' := htB z hz
    have hqz := hq z hz'
    have h1 : 0 < q z*(η/c)/3 := by positivity
    have g1 : 0 < z.1-r z := by linarith [hrd z hz']
    have g2 : Dom (fun L _ => s L/L) (q z*(η/c)/3) :=
      (Dom.const _).mono le_rfl ((hs'.eventually_lt_const h1).mono fun L hL _ => hL.le)
    refine ((((err_dom g1 (le_max_right _ _) (by rw [abs_of_pos hqz]; exact hq2 z hz') h1).add
      (err_dom (by linarith [hr z hz']) (by linarith [hr z hz',hz'.2.1]) (by norm_num) h1)).add g2).mul
      (one_div_nonneg.mpr hqz.le)).mono (le_of_eq ?_) (Eventually.of_forall fun _ _ => le_rfl)
    field_simp; ring
  have hFd : Dom F (2*η) := by
    have h1 : 0 < η/(2*K) := by positivity
    refine ((htoll.mul (by positivity : 0 ≤ K/A)).add (((err_dom (q := 0) hD le_rfl (by norm_num) h1).add
      (err_dom (q := 0) h0 hP (by norm_num) h1)).mul hK.le)).mono ?_ ?_
    · have e1 : K/A*C ≤ η := by
        rw [div_mul_eq_mul_div,div_le_iff₀ hA]
        have : η*A = K*C+η := by unfold A; field_simp
        linarith
      have e2 : K*(η/(2*K)+η/(2*K)) = η := by field_simp; ring
      linarith
    · filter_upwards [eventually_ge_atTop 0] with L hL W
      simp only [F,max_eq_left hL]; exact le_rfl
  refine ⟨fun L W => |η+∑ z ∈ t, E z L W+F L W|,fun _ _ => abs_nonneg _,?_,?_⟩
  · refine (((Dom.const η).add (Dom.sum t hEd)).add hFd).mono ?_ ?_
    · have : (t.card:ℝ)*(η/c) ≤ η := by
        rw [← mul_div_assoc,div_le_iff₀ hc0]; unfold c; nlinarith
      unfold η at *; linarith
    · filter_upwards [eventually_ge_atTop 0] with L hL W
      rw [abs_of_nonneg]
      exact add_nonneg (add_nonneg hη.le (Finset.sum_nonneg fun z hz => hE0 z hz L hL W)) (hF0 L hL W)
  · have hbig : ∀ᶠ L in atTop, ∀ z ∈ t, z.1+r z ≤ L :=
      (Finset.eventually_all t).mpr fun z _ => eventually_ge_atTop _
    filter_upwards [hbig,eventually_ge_atTop (2*D),hs'.eventually_lt_const (show (0:ℝ) < 1 by norm_num)]
      with L hL hLD hsL W
    have hL0 : 0 < L := by linarith
    have hsL' : s L ≤ L := by rw [div_lt_one hL0] at hsL; exact hsL.le
    refine le_trans ?_ (le_abs_self _)
    have hsum : 0 ≤ ∑ z ∈ t, E z L W := Finset.sum_nonneg fun z hz => hE0 z hz L hL0.le W
    have hF := hF0 L hL0.le W
    suffices h : K-(η+∑ z ∈ t, E z L W+F L W) ≤ hindsight (s L) L W by linarith
    refine le_hindsight hL0 (hs L) fun l hl => ?_
    have hrisk := hl.nonneg hL0
    obtain ⟨d,p,hd,_,hp,hf⟩ := hl
    by_cases hr1 : total (risk W 1) l ≤ M*L
    swap
    · have : M ≤ total (risk W 1) l/L := by rw [le_div_iff₀ hL0]; exact (not_le.mp hr1).le
      linarith [le_max_left K 1]
    -- each of the three conditions fails only if F is at least K
    have hT := toll_nonneg W hL0.le
    have hF' : F L W = K/A*(toll W L/L)+K*(err (2*D) 0 0 L W+err d₀ P 0 L W) := by
      simp only [F,max_eq_left hL0.le]
    have k1 : 0 ≤ K/A*(toll W L/L) := by positivity
    have k2 : 0 ≤ err (2*D) 0 0 L W := abs_nonneg _
    have k3 : 0 ≤ err d₀ P 0 L W := abs_nonneg _
    by_cases c1 : toll W L ≤ A*L
    swap
    · have : K ≤ K/A*(toll W L/L) := by
        have h1 : A ≤ toll W L/L := by rw [le_div_iff₀ hL0]; exact (not_le.mp c1).le
        calc K = K/A*A := by field_simp
          _ ≤ _ := by gcongr
      have : 0 ≤ K*(err (2*D) 0 0 L W+err d₀ P 0 L W) := by positivity
      linarith
    have hcond (d' p' : ℝ) (h : err d' p' 0 L W < 1) : best d' p' 0 L W ≤ (limitCost d' p' 0+1)*L := by
      have := (abs_lt.mp h).2
      rw [← div_le_iff₀ hL0]; linarith
    by_cases c2 : err (2*D) 0 0 L W < 1
    swap
    · have : K*1 ≤ K*(err (2*D) 0 0 L W+err d₀ P 0 L W) := by gcongr; linarith [not_lt.mp c2]
      linarith
    by_cases c3 : err d₀ P 0 L W < 1
    swap
    · have : K*1 ≤ K*(err (2*D) 0 0 L W+err d₀ P 0 L W) := by gcongr; linarith [not_lt.mp c3]
      linarith
    have hin := hbox (s L) L W d p l hLD hsL' hd hp hf hr1 c1 (hcond _ _ c2) (hcond _ _ c3)
    obtain ⟨z,hz,hzd⟩ := mem_iUnion₂.mp (htc (show (d,p) ∈ Icc d₀ D ×ˢ Icc 0 P from hin))
    have hz' := htB z hz
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at hzd
    have g := corner_low (hr z hz') (hrd z hz') (hq z hz') (hcor z hz') (hL z hz) hzd.1 hzd.2 hp hf
    have g2 : E z L W ≤ ∑ z ∈ t, E z L W :=
      Finset.single_le_sum (f := fun z => E z L W) (fun z hz => hE0 z hz L hL0.le W) hz
    have g3 : E z L W = (err (z.1-r z) (max (z.2-r z) 0) (q z) L W+err (z.1+r z) (z.2+r z) 0 L W+s L/L)/q z := by
      unfold E; ring
    rw [← g3] at g
    linarith

/-- **Hindsight over the width and the price does not help.** For each path take the least loss over all
widths in (0,L], all prices, and all tilings within s(L) of the best score at that width and price. If
s(L) = o(L), its value per unit of length tends to the least constant K of one fixed width and price.
The convergence is in mean, with a dominating function in place of a measurability claim. -/
theorem hindsight_limit (hs : ∀ L, 0 ≤ s L) (hs' : Tendsto (fun L => s L/L) atTop (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∃ Y : Path → ℝ, Integrable Y wiener ∧
      (∀ W, |hindsight (s L) L W-bestUnitRisk| ≤ Y W) ∧ ∫ W, Y W ∂wiener ≤ ε := by
  obtain ⟨G,hG0,hG,h1⟩ := hindsight_upper (s := s) hs (half_pos hε)
  obtain ⟨G',hG0',hG',h2⟩ := hindsight_lower hs hs' (half_pos hε)
  refine (hG.add hG').mono (F := fun L W => G L W+G' L W) (by linarith) ?_
  filter_upwards [h1,h2] with L g1 g2 W
  rw [abs_le]
  constructor
  · linarith [g2 W,hG0 L W]
  · linarith [g1 W,hG0' L W]

/-- The same limit as an integral of the absolute error. -/
theorem hindsight_l1 (hs : ∀ L, 0 ≤ s L) (hs' : Tendsto (fun L => s L/L) atTop (𝓝 0)) :
    Tendsto (fun L => ∫⁻ W, ENNReal.ofReal |hindsight (s L) L W-bestUnitRisk| ∂wiener) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with h|h
  · exact Eventually.of_forall fun _ => h ▸ le_top
  filter_upwards [hindsight_limit hs hs' (ENNReal.toReal_pos hε.ne' h)] with L ⟨Y,h1,h2,h3⟩
  calc _ ≤ ∫⁻ W, ENNReal.ofReal (Y W) ∂wiener := lintegral_mono fun W => ENNReal.ofReal_le_ofReal (h2 W)
    _ = ENNReal.ofReal (∫ W, Y W ∂wiener) :=
      (ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun W => (abs_nonneg _).trans (h2 W))).symm
    _ ≤ ε := by rw [← ENNReal.ofReal_toReal h]; exact ENNReal.ofReal_le_ofReal h3

end OracleCount.BestWidth
