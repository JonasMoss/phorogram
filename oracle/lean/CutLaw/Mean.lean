module
public import CutLaw.Report
import Mathlib.Tactic

/-! The mean of the limiting loss is a third of the mean height of the limit process, by Brownian
scaling. So the limit law and the limit of the mean loss fit together. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HaarRisk Information Penalised HistogramAIC HistogramAIC.Linear
variable {k n : ℕ} {w η c d b : ℝ} {P : Problem k} {Q : (Fin (k+1) → ℝ) → ℝ} {E : Paths k → ℝ}

/-- The same problem with the loss multiplied by b. -/
def priced (P : Problem k) (b : ℝ) : Problem k := { P with D := fun t => b * P.D t }

theorem priced_excess (t : Fin (k+1) → ℝ) : excess (priced P b) t = b * excess P t := by
  unfold excess priced; ring

theorem priced_payoff (a : ℝ) (p : Paths k) (h : Fin (k+1) → ℝ) :
    payoff (priced P b) a p h =
      ∑ j, P.coef j * B (p j) (a * (F P.f (P.s j + h j) - F P.f (P.s j))) -
        b * (a^2 * excess P (P.s+h)) := by
  have := priced_excess (P := P) (b := b) (P.s+h)
  unfold payoff
  change _ - a^2 * excess (priced P b) (P.s+h) = _
  rw [this]
  change ∑ j, P.coef j * B (p j) (a * (F P.f (P.s j + h j) - F P.f (P.s j))) - _ = _
  ring

theorem priced_coercive (hc : Coercive P w c) (hb : 0 < b) : Coercive (priced P b) w (b*c) :=
  ⟨mul_pos hb hc.1,fun t ht => by
    rw [priced_excess,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.2 t ht) hb.le⟩

theorem priced_approx (hQ : Approx P Q) (hb : 0 < b) : Approx (priced P b) (fun u => b * Q u) := by
  refine ⟨fun r h => by simp only [hQ.1]; ring,fun e he => ?_⟩
  obtain ⟨ρ,hρ,h⟩ := hQ.2 (e/b) (by positivity)
  refine ⟨ρ,hρ,fun u hu hn => ?_⟩
  change |excess (priced P b) (P.s+u) - _| ≤ _
  rw [priced_excess,← mul_sub,abs_mul,abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (h u hu hn) hb.le).trans_eq ?_
  field_simp

theorem priced_window (hw : 0 < w) (hη : Room k w P.s η) (m : ℝ) (p : Paths k) :
    window (priced P b) η m p = top P hw hη m b (pathField P.f P.s η m 1 p) := by
  unfold window top
  congr 1
  funext h
  rw [priced_payoff]
  unfold net pathField spot disp
  simp

/-- **Scaling.** Multiplying the quadratic form by b multiplies the mean height by b^(-1/3). -/
theorem constant_scale (hP : Setting P w η c d E) (hQ : Approx P Q) (hb : 0 < b) :
    constant (priced P b) (fun u => b * Q u) = shrink b * constant P Q := by
  obtain ⟨hf,hw,hs,hD,hη,hc,hd,hE,ht⟩ := hP
  obtain ⟨d',hd',E',hE',ht'⟩ := exists_tame (P := priced P b) hf (priced_coercive hc hb) hη
  have h1 := window_mean (P := priced P b) hf (hD.const_mul b) hη (priced_approx hQ hb) hd' hE' ht'
    scale_top
  have h2 := value_limit hf hD hη hQ hd hE ht hb
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [scale_top.eventually (eventually_ge_atTop 1)] with n hm
  have hg := density_clock hf.h1 (widthScale n) hm
  have hm0 : 0 < widthScale n := by linarith
  have hA : ∀ t ∈ Icc (0:ℝ) 1, whiteClock (densityAmp P.f) (widthScale n) t = F P.f t / widthScale n := by
    intro t ht
    rw [whiteClock,whiteEnd_eq ht]
    simp only [densityAmp,Real.sq_sqrt (hf.h1.dens.nonneg _)]
    rfl
  have e1 := field_law hf hw hs hη hg hm0 one_pos hA
  have e2 := field_law hf hw hs hη hg hm0 (shrink_pos hb) hA
  have hmeas (μ : Measure (Spot P.s η → ℝ)) : AEStronglyMeasurable (top P hw hη (widthScale n) b) μ :=
    (top_meas hw hη _ _).aestronglyMeasurable
  simp only [priced_window hw hη]
  rw [← integral_map (pathField_meas _ _).aemeasurable (hmeas _),← e1,e2,
    integral_map (pathField_meas _ _).aemeasurable (hmeas _)]
  simp_rw [top_path hw hη hb]
  rw [integral_const_mul]
  rfl

/-- **The mean of the limiting loss.** It is a third of the mean height of the limit process. -/
theorem mean_curve (hP : Setting P w η c d E) (hQ : Approx P Q) (hQc : Continuous Q)
    (hpos : ∀ u, Moves u → 0 ≤ Q u) {U : Paths k → Fin (k+1) → ℝ} (hUm : Measurable U)
    (hU : ∀ᵐ p ∂paths k, IsPeak (limitValue P Q p) (U p)) :
    (∫ p, Q (U p) ∂paths k) = constant P Q / 3 := by
  have hP' := hP
  obtain ⟨hf,hw,hs,hD,hη,hc,hd,hE,ht⟩ := hP
  have hval (b : ℝ) (p : Paths k) (u) : limitValue (priced P b) (fun u => b * Q u) p u =
      limitValue P Q p u + (1-b) * Q u := by
    unfold limitValue
    change ∑ j, P.coef j * B (p j) (ext P.f (P.s j) * u j) - b * Q u = _
    ring
  -- facts at a price b
  have hprice (b : ℝ) (hb : 0 < b) : Integrable (peak (priced P b) (fun u => b * Q u)) (paths k) ∧
      ∀ᵐ p ∂paths k, limitValue P Q p (U p) + (1-b) * Q (U p) ≤
        peak (priced P b) (fun u => b * Q u) p := by
    obtain ⟨d',hd',E',hE',ht'⟩ := exists_tame (P := priced P b) hf (priced_coercive hc hb) hη
    refine ⟨peak_int (P := priced P b) hf (hD.const_mul b) hη (priced_approx hQ hb) hd' hE' ht',?_⟩
    filter_upwards [ht',hU] with p h1 h2
    rw [← hval]
    exact peak_ge (P := priced P b) hf (priced_approx hQ hb) hη.pos h1 hd' h2.moves
  have hpk : ∀ᵐ p ∂paths k, limitValue P Q p (U p) = peak P Q p := by
    filter_upwards [ht,hU] with p h1 h2
    refine le_antisymm (peak_ge hf hQ hη.pos h1 hd h2.moves) ?_
    have : Nonempty {u : Fin (k+1) → ℝ // Moves u} := ⟨⟨0,rfl,rfl⟩⟩
    exact ciSup_le fun u => h2.le u.2
  have hi0 := peak_int hf hD hη hQ hd hE ht
  have hQ0 : ∀ᵐ p ∂paths k, 0 ≤ Q (U p) ∧ 0 ≤ limitValue P Q p (U p) := by
    filter_upwards [hU] with p h
    have h0 := h.le (v := 0) ⟨rfl,rfl⟩
    rw [value_zero hQ] at h0
    exact ⟨hpos _ h.moves,h0⟩
  have hQi : Integrable (fun p => Q (U p)) (paths k) := by
    obtain ⟨h1,h2⟩ := hprice (1/2) (by norm_num)
    refine (h1.const_mul 2).mono' (hQc.measurable.comp hUm).aestronglyMeasurable ?_
    filter_upwards [h2,hQ0] with p a b
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]
    linarith [b.2]
  let C := constant P Q
  have hC (b : ℝ) (hb : 0 < b) : C + (1-b) * ∫ p, Q (U p) ∂paths k ≤ shrink b * C := by
    obtain ⟨h1,h2⟩ := hprice b hb
    have hv : Integrable (fun p => limitValue P Q p (U p)) (paths k) := hi0.congr (hpk.mono fun _ h => h.symm)
    have h3 := integral_mono_ae (hv.add (hQi.const_mul (1-b))) h1 h2
    simp only [Pi.add_apply] at h3
    rw [integral_add hv (hQi.const_mul _),integral_const_mul,integral_congr_ae hpk] at h3
    exact h3.trans_eq (constant_scale hP' hQ hb)
  have key := (cube_root_correction (F := fun _ q => -C*(1+q)^(-1/3:ℝ))
    (A := fun _ => ∫ p, Q (U p) ∂paths k) (B := fun _ => C) (d := fun _ => 0) (C := C)
    (fun q _ => tendsto_const_nhds) tendsto_const_nhds (fun _ => by simp) fun _ q hq => by
      have := hC (1+q) (by linarith [(abs_le.mp hq).1])
      unfold shrink at this
      linarith).1
  exact tendsto_nhds_unique tendsto_const_nhds key

end OracleCount.FactorFour.CutLaw
