module
public import CutLaw.Place
public import CutLaw.Size
import HaarRisk.PaperKmt
import Mathlib.Tactic

/-! On a coupled space the fitted cuts and their training gain are, with high probability, close
to a nearly best displacement in the Gaussian experiment. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HaarRisk Information Penalised
variable {k n : ℕ} {w η : ℝ} {P : Problem k}

/-- Feasible cuts near s can be replaced by a rational displacement. -/
theorem swap (hf : Density P.f) (hs : P.s ∈ Cuts k w) (hD : ContinuousOn P.D (Cuts k w))
    (hη : Room k w P.s η) (X : Fin n → ℝ) {t : Fin (k+1) → ℝ} (ht : t ∈ Cuts k w)
    (hd : ‖t-P.s‖ < η) {ε : ℝ} (hε : 0 < ε) : ∃ h : Loc k η, ‖disp h - (t-P.s)‖ ≤ ε ∧
      |excess P (P.s + disp h) - excess P t| ≤ ε ∧
      |noise P X t - noise P X (P.s + disp h)| ≤ ε := by
  obtain ⟨M,hM,hl⟩ := F_lip hf
  let S := ∑ j, |P.coef j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε₁ := ε/(S*M+1)
  have hε₁ : 0 < ε₁ := by positivity
  have he : ε₁ ≤ ε := div_le_self hε.le (by linarith [mul_nonneg hS hM.le])
  obtain ⟨ρ,hρ,hcont⟩ := Metric.continuousOn_iff.mp (hD.sub continuousOn_const) t ht ε hε
  obtain ⟨h,h3,h4⟩ := round (s := P.s) X (moves_sub hs ht) hd (lt_min hε₁ (half_pos hρ))
  refine ⟨h,h3.trans ((min_le_left _ _).trans he),?_,?_⟩
  · have := hcont (P.s + disp h) (hη.mem _ h.2.1 h.2.2) (by
      rw [dist_eq_norm,show P.s + disp h - t = disp h - (t-P.s) by abel]
      linarith [h3.trans (min_le_right _ _)])
    rw [Real.dist_eq] at this
    exact this.le
  · have h6 : |noise P X t - noise P X (P.s + disp h)| ≤ S*M*ε₁ := by
      rw [noise,noise,← Finset.sum_sub_distrib,mul_assoc,Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have h7 := h4 j
      rw [Pi.sub_apply,add_sub_cancel] at h7
      have h8 : P.coef j * (G P.f X (t j) - G P.f X (P.s j)) -
          P.coef j * (G P.f X ((P.s + disp h) j) - G P.f X (P.s j)) =
          P.coef j * (F P.f (P.s j + disp h j) - F P.f (t j)) := by
        unfold G; rw [Pi.add_apply,h7]; ring
      rw [h8,abs_mul]
      refine mul_le_mul_of_nonneg_left ((hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hM.le))
        (abs_nonneg _)
      have := norm_le_pi_norm (disp h - (t-P.s)) j
      rw [Real.norm_eq_abs] at this
      rw [show P.s j + disp h j - t j = (disp h - (t-P.s)) j by simp only [Pi.sub_apply]; ring]
      exact this.trans (h3.trans (min_le_left _ _))
    refine h6.trans ?_
    have : (S*M+1)*ε₁ = ε := mul_div_cancel₀ _ (by positivity)
    linarith

/-- The deterministic part: on one good outcome of the coupling the fitted cuts have a shadow. -/
theorem shadow (hf : Density P.f) (hw : 0 < w) (hs : P.s ∈ Cuts k w)
    (hD : ContinuousOn P.D (Cuts k w)) (hη : Room k w P.s η) {c : ℝ} (hc : Coercive P w c)
    {K K₂ S e κ A δ ε : ℝ} {X : Fin n → ℝ} {y : ℝ → ℝ} {m ks C Z θ o : ℝ} (hm : 1 ≤ m)
    (hθ : 0 < θ) (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) (hS : 0 ≤ S) (he : 0 < e) (he' : 2*e ≤ δ) (hκ : 0 < κ)
    (hA : 0 < A) (hAc : A < c*(m*η)^2)
    (hnoise : ∀ h : Loc k η,
      |m^2 * noise P X (P.s + disp h) - ∑ j, P.coef j * sampleField P.s η m y (spot hw hη h j)| ≤
        e * (m^2 * excess P (P.s + disp h)) + 2*S*(C^2/θ + θ) + K₂*(Z^2/m))
    (hrest : rest K K₂ S θ m ks C Z ≤ κ) {g : (Fin (k+1) → ℝ) → ℝ}
    (hg : ∀ t ∈ Cuts k w, |g t - (noise P X t - excess P t)| ≤ e * excess P t + K*ks^2)
    {t : Fin (k+1) → ℝ} (ht : t ∈ Cuts k w) (hbest : ∀ u ∈ Cuts k w, g u ≤ g t + o)
    (hex : m^2 * excess P t ≤ A) (hsmall : 2*(e*A) + (8+2*e)*κ + m^2*o ≤ δ)
    (hε : 2*(e*A) + (5+2*e)*κ ≤ ε) (hκε : κ ≤ ε) :
    ∃ h : Loc k η, ‖m • (t - P.s) - m • disp h‖ ≤ ε ∧
      |m^2 * g t - net P hw hη m 1 (sampleField P.s η m y) h| ≤ ε ∧
      Near P hw hη m δ (sampleField P.s η m y) h := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m^2 := by positivity
  have hmle : m ≤ m^2 := by nlinarith
  have r1 : 0 ≤ K*(m^2*ks^2) := by positivity
  have r2 : 0 ≤ 2*S*(C^2/θ + θ) := by positivity
  have r3 : 0 ≤ K₂*(Z^2/m) := by positivity
  unfold rest at hrest
  have hexn (u) (hu : u ∈ Cuts k w) : 0 ≤ excess P u :=
    (mul_nonneg hc.1.le (sq_nonneg _)).trans (hc.2 u hu)
  have hd : ‖t-P.s‖ < η := by
    by_contra! h
    have h1 := hc.2 t ht
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.pos.le h 2) hc.1.le
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hm2.le
    have : m^2*(c*η^2) = c*(m*η)^2 := by ring
    linarith
  obtain ⟨h,h1,h2,h3⟩ := swap hf hs hD hη X ht hd (show 0 < κ/m^2 by positivity)
  have hh : P.s + disp h ∈ Cuts k w := hη.mem _ h.2.1 h.2.2
  have k2 := mul_le_mul_of_nonneg_left (abs_le.mp h2).2 hm2.le
  have k2' := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 hm2.le
  have k3 := mul_le_mul_of_nonneg_left (abs_le.mp h3).2 hm2.le
  have k3' := mul_le_mul_of_nonneg_left (abs_le.mp h3).1 hm2.le
  have ek : m^2*(κ/m^2) = κ := by field_simp
  have ek' : m^2*(-(κ/m^2)) = -κ := by rw [mul_neg,ek]
  rw [ek,mul_sub] at k2 k3
  rw [ek',mul_sub] at k2' k3'
  -- the gain in terms of the empirical noise
  have hG (u) (hu : u ∈ Cuts k w) : |m^2*g u - (m^2*noise P X u - m^2*excess P u)| ≤
      e*(m^2*excess P u) + K*(m^2*ks^2) := by
    have := mul_le_mul_of_nonneg_left (hg u hu) hm2.le
    rw [← abs_of_pos hm2,← abs_mul,abs_of_pos hm2] at this
    calc _ = |m^2*(g u - (noise P X u - excess P u))| := by congr 1; ring
      _ ≤ _ := this
      _ = _ := by ring
  have hN := abs_le.mp (hnoise h)
  have hT := abs_le.mp (hG t ht)
  have e1 : e*(m^2*excess P t) ≤ e*A := mul_le_mul_of_nonneg_left hex he.le
  have e2 : e*(m^2*excess P (P.s + disp h)) ≤ e*A + e*κ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) he.le
  have hnet : net P hw hη m 1 (sampleField P.s η m y) h =
      ∑ j, P.coef j * sampleField P.s η m y (spot hw hη h j) - m^2*excess P (P.s + disp h) := by
    unfold net; ring
  have hab : |m^2 * g t - net P hw hη m 1 (sampleField P.s η m y) h| ≤ 2*(e*A) + (4+e)*κ := by
    rw [hnet,abs_le]; constructor <;> linarith [hN.1,hN.2,hT.1,hT.2]
  refine ⟨h,?_,hab.trans (by linarith [mul_pos he hκ]),fun h' => ?_⟩
  · rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hm0,norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left h1 hm0.le).trans (le_trans ?_ hκε)
    exact (mul_le_mul_of_nonneg_right hmle (by positivity)).trans_eq ek
  · have hh' : P.s + disp h' ∈ Cuts k w := hη.mem _ h'.2.1 h'.2.2
    have a1 := (abs_le.mp (hnoise h')).1
    have a2 := (abs_le.mp (hG _ hh')).1
    have a3 := mul_le_mul_of_nonneg_left (hbest _ hh') hm2.le
    have a4 : 0 ≤ m^2*excess P (P.s + disp h') := mul_nonneg hm2.le (hexn _ hh')
    have a5 := mul_le_mul_of_nonneg_right he' a4
    have a6 : net P hw hη m (1+δ) (sampleField P.s η m y) h' =
        ∑ j, P.coef j * sampleField P.s η m y (spot hw hη h' j) - m^2*excess P (P.s + disp h')
          - δ*(m^2*excess P (P.s + disp h')) := by unfold net; ring
    rw [a6]
    linarith [(abs_le.mp hab).2,mul_pos he hκ]

end OracleCount.FactorFour.CutLaw
