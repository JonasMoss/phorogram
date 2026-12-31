import ShortBins.Joint
import ShortBins.Top
import Penalised.EdgeMass
import Mathlib.Tactic

/-! # More than 1/(2w) bins

Then every observation can have a narrow bin of its own, and the score is about 1/(n w), which is
large. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {κ : ℝ} {w : ℕ → ℝ}

/-- The share of the observations outside [0, 1-2v). -/
def tail2 (v : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ := 1 - sampleMass X 0 (1-2*v)

theorem tail2_facts {n : ℕ} {v F : ℝ} (h : H1Density f) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hn : 0 < n)
    (hv : 0 < v) (hv2 : 2*v ≤ 1) : (∀ X : Fin n → ℝ, 0 ≤ tail2 v X) ∧
      Integrable (tail2 v (n := n)) (sampleLaw f n) ∧ ∫ X, tail2 v X ∂sampleLaw f n ≤ F*(2*v) := by
  have := sampleLaw_prob h n
  have hD := h.dens
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx => by rw [ext_eq hx]; exact hF x hx
  have hi : Integrable (fun X : Fin n → ℝ => sampleMass X 0 (1-2*v)) (sampleLaw f n) :=
    Integrable.of_bound (mass_meas measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (mass_nonneg _ _ _)]; exact mass_le_one _ _ _)
  refine ⟨fun X => sub_nonneg.mpr (mass_le_one _ _ _), (integrable_const 1).sub hi, ?_⟩
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  have i1 : IntervalIntegrable f volume 0 (1-2*v) :=
    (hf.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
  have i2 : IntervalIntegrable f volume (1-2*v) 1 :=
    (hf.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  have e1 := (Penalised.edge_mass (n := n) h le_rfl (show 0 ≤ 1-2*v by linarith) (by linarith) hn).2
  have e2 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  rw [h.mass] at e2
  have e3 := intervalIntegral.integral_mono_on (μ := volume) (show 1-2*v ≤ 1 by linarith) i2
    (intervalIntegrable_const (c := F)) fun x hx => hF x ⟨by linarith [hx.1], hx.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at e3
  have e4 : ∫ X, tail2 v X ∂sampleLaw f n = 1 - ∫ X, sampleMass X 0 (1-2*v) ∂sampleLaw f n := by
    unfold tail2; rw [integral_sub (integrable_const _) hi]; simp
  have e5 : ∫ X, sampleMass X 0 (1-2*v) ∂sampleLaw f n = ∫ t in (0:ℝ)..1-2*v, f t := e1
  rw [e4, e5]; linarith

theorem many_ge {n k : ℕ} {v τ : ℝ} (hn : 0 < n) (hv : 0 < v) {X : Fin n → ℝ} {d : Fin (k+1) → ℝ}
    (hd : NearBest v τ X d) (h1 : 2*n+2 ≤ k) (h2 : k*v ≤ 1) :
    1/(n*v)*(1 - tail2 v X) ≤ -score X (cutBins d) + τ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨l, l1, l2, l3⟩ := isolate hv X h1 h2
  obtain ⟨e, b1, b2⟩ := to_cuts l1 l2
  have h4 := hd.best e b1
  have h5 := gain_cuts (b1.cuts hv) X
  rw [b2] at h5
  have h6 : 1/(n*v)*(1 - tail2 v X) = pts X 0 (1-2*v)/(n^2*v) := by
    rw [tail2, sub_sub_cancel, mass_pts]; field_simp
  rw [h6]; linarith

theorem many_le {n k : ℕ} {v : ℝ} (hn : 0 < n) (hv : 0 < v) {X : Fin n → ℝ} {d : Fin (k+1) → ℝ}
    (hd : WideCuts v d) : -score X (cutBins d) ≤ 1/(n*v) + pairSum v X := by
  obtain ⟨l, l1, l2, l3⟩ := of_cuts hd
  rw [gain_cuts (hd.cuts hv), l3]
  exact l1.gain_top hv hn X

/-- The second moment of the sum over all pairs is small in the units of the loss. -/
theorem pair_rate (h : Good f) (hr : InRange κ w) (F : ℝ) (hF : 0 ≤ F) :
    Tendsto (fun n : ℕ => (4*(F*lg (w n)) + 5*(F*lg (w n))^2)*(n*w n)/rr f w n) atTop (𝓝 0) := by
  refine hr.unit_small h.cst (q := fun n => (4*(F*lg (w n)) + 5*(F*lg (w n))^2)*(n*w n)) ?_
  have hκ := hr.pos
  have h1 := (log_rate (κ := 5*κ/2) (by positivity) (4*F) (2*F+1)).pow 2 |>.const_mul 9
  rw [zero_pow two_ne_zero, mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hr.w_pos, hr.u_one, hr.nw.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0]
      with n hw hu h2 hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hu0 : 0 < uu w n := by linarith
    have := lg_nonneg hw (by nlinarith)
    positivity
  · filter_upwards [hr.w_pos, hr.u_one, hr.nw.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0,
      hr.power_le (a := 5/3) (b := 1) (by norm_num) (by norm_num)] with n hw hu h2 hn h3
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hu0 : 0 < uu w n := by linarith
    have hl := lg_nonneg hw (by nlinarith)
    have hlog := Real.log_natCast_nonneg n
    have hlg : lg (w n) ≤ 2*(1+2*Real.log n) := by
      have : Real.log (1/w n) ≤ 2*Real.log n := by
        rw [← Real.log_rpow hn', Real.rpow_ofNat]
        exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hw]; exact hu)
      unfold lg; linarith
    have e1 : uu w n^(2/3:ℝ)*(n*w n) = uu w n^(5/3:ℝ)*(n:ℝ)^(-1:ℝ) := by
      have : (n:ℝ)*w n = uu w n^(1:ℝ)*(n:ℝ)^(-1:ℝ) := by
        rw [Real.rpow_one, Real.rpow_neg_one, uu]; field_simp
      rw [this, ← mul_assoc, ← Real.rpow_add hu0]; norm_num
    have e2 : ((n:ℝ)^(-(5*κ/2/3)))^2 = (n:ℝ)^(-(κ*(5/3))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; congr 1; push_cast; ring
    have h5 : F*lg (w n) + 1 ≤ 4*F*Real.log n + (2*F+1) := by nlinarith
    calc _ = (4*(F*lg (w n)) + 5*(F*lg (w n))^2)*(uu w n^(2/3:ℝ)*(n*w n)) := by ring
      _ ≤ (9*(4*F*Real.log n + (2*F+1))^2)*(n:ℝ)^(-(κ*(5/3))) := by
          rw [e1]
          have h6 : 4*(F*lg (w n)) + 5*(F*lg (w n))^2 ≤ 9*(4*F*Real.log n + (2*F+1))^2 := by
            have h7 : 0 ≤ F*lg (w n) := by positivity
            have h8 := pow_le_pow_left₀ (by linarith) h5 2
            nlinarith
          gcongr
      _ = _ := by rw [← e2]; ring

/-- **More than 1/(2w) bins.** If the score passes the test, it is bounded by one variable of small
mean. -/
theorem top_scores (h : Good f) (hr : InRange κ w) {A : ℝ} (hA : 0 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ P : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ P X) ∧ Integrable P (sampleLaw f n) ∧
      ∫ X, P X ∂sampleLaw f n ≤ η*rr f w n ∧
      ∀ (k : ℕ) (τ : ℝ) (e : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable e → (∀ X, NearBest (w n) τ X (e X)) →
        τ ≤ 1 → k*w n ≤ 1 → 1 < 2*(k*w n) → ∀ X, ∀ s : ℝ, 0 ≤ s →
          2*(∫ X, adv f e X ∂sampleLaw f n) - 1 - s ≤ adv f e X → adv f e X + A ≤ P X + 9*s := by
  obtain ⟨c₀, hc₀, F, hF, hb⟩ := h.bounds
  have hS := sq2_nonneg f
  have t1 := (pair_rate h hr F hF.le).const_mul 36
  rw [mul_zero] at t1
  have t2 := hr.nw.const_mul (4*(3+sq2 f+A))
  have t3 := hr.nw.const_mul (16*F)
  rw [mul_zero] at t2 t3
  filter_upwards [t1.eventually (gt_mem_nhds hη), t2.eventually (gt_mem_nhds one_pos),
    t3.eventually (gt_mem_nhds one_pos), hr.nw.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)), hr.w_pos, hr.u_one, h.scale hr,
    eventually_ge_atTop 1] with n h1 h2 h3 h4 hw hu ⟨hB, hR⟩ hn
  have := sampleLaw_prob h.h1 n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hnw : 0 < n*w n := by positivity
  have hw1 : w n ≤ n*w n := le_mul_of_one_le_left hw.le hn1
  have hD := h.h1.dens
  obtain ⟨p1, p2⟩ := pair_second (n := n) hD hF.le (fun x hx => by rw [ext_eq hx]; exact (hb x hx).2) hw
    (by linarith) hn hu
  rw [law_eq h.h1] at p1 p2
  obtain ⟨T0, Ti, Tm⟩ := tail2_facts (n := n) h.h1 (fun x hx => (hb x hx).2) hn hw (by linarith)
  refine ⟨fun X => 36*(n*w n)*pairSum (w n) X^2, fun X => by positivity, p1.const_mul _, ?_,
    fun k τ e hem he hτ hk1 hk2 X s hs hsel => ?_⟩
  · rw [integral_const_mul]
    rw [← mul_div_assoc, div_lt_iff₀ hR] at h1
    calc _ ≤ 36*(n*w n)*(4*(F*lg (w n)) + 5*(F*lg (w n))^2) := by gcongr
      _ = 36*((4*(F*lg (w n)) + 5*(F*lg (w n))^2)*(n*w n)) := by ring
      _ ≤ _ := h1.le
  · have hk : 2*n+2 ≤ k := by
      have : (2*n+2:ℝ) ≤ k := by
        by_contra hc
        push Not at hc
        have : (k:ℝ)*w n ≤ (2*n+2)*w n := by gcongr
        nlinarith
      exact_mod_cast this
    set q := 1/(n*w n) with hq
    have hq0 : 0 < q := by positivity
    have hq1 : q*(n*w n) = 1 := by rw [hq]; field_simp
    have hint := adv_int h.h1 hw hem he
    have m1 : q*(1 - F*(2*w n)) - 1 - sq2 f ≤ ∫ X, adv f e X ∂sampleLaw f n := by
      have g := integral_mono (μ := sampleLaw f n) (f := fun X => q*(1 - tail2 (w n) X) - 1 - sq2 f)
        (by fun_prop) hint.2.2 fun X => by
          have := many_ge hn hw (he X) hk hk1
          unfold adv minus; simp only; linarith
      refine le_trans ?_ g
      rw [integral_sub (by fun_prop) (by fun_prop), integral_sub (by fun_prop) (by fun_prop),
        integral_const_mul, integral_sub (by fun_prop) (by fun_prop)]
      simp only [integral_const, probReal_univ, one_smul]
      gcongr
    have m2 : adv f e X ≤ q + pairSum (w n) X - sq2 f := by
      have := many_le (X := X) hn hw (he X).wide
      unfold adv minus; linarith
    have q1 : 4*(3+sq2 f+A) ≤ q := by
      rw [hq, le_div_iff₀ hnw]; linarith
    have q2 : F*(2*w n) ≤ 1/8 := by nlinarith
    have q3 : q*(7/8) ≤ q*(1 - F*(2*w n)) := by gcongr; linarith
    set P := pairSum (w n) X
    have q4 : q/2 ≤ P + s := by linarith
    have q5 : 36*(n*w n)*P^2 = 36*P^2/q := by rw [hq]; field_simp
    simp only
    rw [q5]
    rcases le_total (q/4) P with hP | hP
    · have : 9*P ≤ 36*P^2/q := by rw [le_div_iff₀ hq0]; nlinarith
      linarith
    · have : 0 ≤ 36*P^2/q := by positivity
      linarith

end OracleCount.ShortBins
