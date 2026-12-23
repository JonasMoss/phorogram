module

public import SampleMenu.Near

/-! # Menus that depend on the sample

`random_menu`: the placement R n X may depend on the sample in any way. If it is close to r in L¹
whenever a statistic q n X is small, and q n has mean tending to zero, then the scaled mean of the
least loss on the menu of R n X has the same limit as for the menu of r. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g r : ℝ → ℝ} {c l : ℝ} {G : ℕ → ℕ}

theorem knotLoss_nonneg (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (S : Set ℝ) : 0 ≤ knotLoss f X S :=
  Real.iInf_nonneg fun _ => histLoss_nonneg _ _ _

theorem random_menu (hD : Dens f g) (hr : Placement r c) (hc : 0 < c) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / cb n) atTop (𝓝 l))
    {R : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hR : ∀ n X, Placement (R n X) c)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => knotLoss f X (placed (R n X) (G n)))
      (iidLaw (densLaw f) n))
    {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hq0 : ∀ n X, 0 ≤ q n X)
    (hqi : ∀ᶠ n in atTop, Integrable (q n) (iidLaw (densLaw f) n))
    (hq : Tendsto (fun n => ∫ X, q n X ∂iidLaw (densLaw f) n) atTop (𝓝 0))
    (hqR : ∀ η > 0, ∃ κ > 0, ∀ᶠ n in atTop, ∀ X, q n X ≤ κ → l1 (R n X) r ≤ η) :
    (∀ᶠ n in atTop, Integrable (fun X => knotLoss f X (placed (R n X) (G n)))
      (iidLaw (densLaw f) n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss f X (placed (R n X) (G n)) ∂iidLaw (densLaw f) n) atTop
      (𝓝 (placedConst f g r l)) := by
  obtain ⟨C, hU⟩ := menu_crude (G := G) hD hc hl hG
  have := hD.prob
  have hG0 : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [(crit_atTop hl hG).eventually_gt_atTop 0] with n h
    exact_mod_cast h
  -- the loss for r
  have hri : ∀ᶠ n in atTop, Integrable (fun X => knotLoss f X (placed r (G n)))
      (iidLaw (densLaw f) n) := by
    filter_upwards [hG0, eventually_gt_atTop 0] with n h1 hn
    obtain ⟨p, hp, -, he⟩ := hr.exists_mesh hc h1
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine ((meshOpt_integrable hD hn hp.win_all).const_mul (n:ℝ)⁻¹).congr
      (ae_of_all _ fun X => ?_)
    dsimp only
    rw [he, ← mesh_loss_eq hD.cont X hp, inv_mul_cancel_left₀ hn'.ne']
  have hRi : ∀ᶠ n in atTop, Integrable (fun X => knotLoss f X (placed (R n X) (G n)))
      (iidLaw (densLaw f) n) := by
    filter_upwards [hU, hm, eventually_gt_atTop 0] with n h1 h2 hn
    obtain ⟨U, -, u1, -, -, u4⟩ := h1
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine (u1.const_mul (n:ℝ)⁻¹).mono' h2 ?_
    filter_upwards [u4] with X hX
    rw [Real.norm_of_nonneg (knotLoss_nonneg _ _ _), ← div_eq_inv_mul, le_div_iff₀ hn', mul_comm]
    exact hX _ (hR n X)
  refine ⟨hRi, ?_⟩
  have hlim := dens_placed_risk hD hc hl hr hG (R := fun _ => r)
    (Eventually.of_forall fun _ => hr) (by simp [l1])
  have hdiff : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss f X (placed (R n X) (G n)) ∂iidLaw (densLaw f) n -
      placedRisk f r (G n) n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hE⟩ := menu_uniform hD hr hc hl hG (show 0 < ε/4 by positivity)
    obtain ⟨κ, hκ, hnear⟩ := hqR η hη
    let τ : ℝ := ε/(4*(|C|+1))
    have hτ : 0 < τ := by positivity
    have hτC : τ * C ≤ ε/4 := by
      have h1 : τ * C ≤ τ * (|C|+1) := mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self C]) hτ.le
      have h2 : τ * (|C|+1) = ε/4 := by simp only [τ]; field_simp
      linarith
    have hq' := hq.const_mul (1/(4*τ*κ))
    rw [mul_zero] at hq'
    filter_upwards [hU, hE, hnear, hRi, hri, hqi,
      hq'.eventually_le_const (show 0 < ε/4 by positivity), eventually_gt_atTop 0]
      with n h1 h2 h3 h4 h5 h6 h7 hn
    obtain ⟨U, u0, u1, u2, u3, u4⟩ := h1
    obtain ⟨E, e0, e1, e2, e3⟩ := h2
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hcb := cb_pos hn
    have hpt : ∀ᵐ X ∂iidLaw (densLaw f) n,
        |n * knotLoss f X (placed (R n X) (G n)) - n * knotLoss f X (placed r (G n))| ≤
          E X + τ/cb n * U X ^ 2 + cb n * (1/(4*τ*κ) * q n X) := by
      filter_upwards [u4, e3] with X x1 x2
      have a1 := e0 X
      have a2 := hq0 n X
      by_cases h8 : q n X ≤ κ
      · have a3 := x2 _ (hR n X) (h3 X h8)
        have a4 : 0 ≤ τ/cb n * U X ^ 2 := by positivity
        have a5 : 0 ≤ cb n * (1/(4*τ*κ) * q n X) := by positivity
        linarith
      · have a3 := x1 _ (hR n X)
        have a4 := x1 _ hr
        have a5 := mul_nonneg hn'.le (knotLoss_nonneg f X (placed (R n X) (G n)))
        have a6 := mul_nonneg hn'.le (knotLoss_nonneg f X (placed r (G n)))
        have a7 : |n * knotLoss f X (placed (R n X) (G n)) - n * knotLoss f X (placed r (G n))|
            ≤ U X := by rw [abs_le]; constructor <;> linarith
        have a8 : U X ≤ τ/cb n * U X ^ 2 + cb n * (1/(4*τ)) := by
          have e : τ/cb n * U X ^ 2 + cb n * (1/(4*τ)) - U X =
              (2*τ*U X - cb n)^2/(4*τ*cb n) := by field_simp; ring
          have : 0 ≤ (2*τ*U X - cb n)^2/(4*τ*cb n) := by positivity
          linarith
        have a9 : cb n * (1/(4*τ)) ≤ cb n * (1/(4*τ*κ) * q n X) := by
          refine mul_le_mul_of_nonneg_left ?_ hcb.le
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_left (not_le.1 h8).le (by positivity : 0 ≤ 4*τ)
          linarith
        linarith
    have i0 := (h4.const_mul (n:ℝ)).sub (h5.const_mul (n:ℝ))
    have i1 := e1.add (u2.const_mul (τ/cb n))
    have i2 := (h6.const_mul (1/(4*τ*κ))).const_mul (cb n)
    have j1 := integral_mono_ae i0.abs (i1.add i2) hpt
    have j2 := integral_add i1 i2
    have j3 := integral_add e1 (u2.const_mul (τ/cb n))
    have j4 := integral_sub (h4.const_mul (n:ℝ)) (h5.const_mul (n:ℝ))
    simp only [Pi.add_apply, Pi.sub_apply] at j1 j2 j3 j4
    rw [j2, j3, integral_const_mul, integral_const_mul (cb n), integral_const_mul] at j1
    rw [integral_const_mul, integral_const_mul] at j4
    have j5 := (abs_integral_le_integral_abs (μ := iidLaw (densLaw f) n)
      (f := fun X => n * knotLoss f X (placed (R n X) (G n)) - n * knotLoss f X (placed r (G n))))
    rw [j4, ← mul_sub, abs_mul, abs_of_pos hn'] at j5
    have j6 : τ/cb n * ∫ X, U X ^ 2 ∂iidLaw (densLaw f) n ≤ ε/4 * cb n := by
      calc _ ≤ τ/cb n * (C * cb n ^ 2) := mul_le_mul_of_nonneg_left u3 (by positivity)
        _ = τ * C * cb n := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hτC hcb.le
    have j7 := mul_le_mul_of_nonneg_left h7 hcb.le
    have j8 : (n:ℝ) * |∫ X, knotLoss f X (placed (R n X) (G n)) ∂iidLaw (densLaw f) n -
        ∫ X, knotLoss f X (placed r (G n)) ∂iidLaw (densLaw f) n| ≤ 3*ε/4 * cb n := by
      linarith
    rw [Real.dist_eq, sub_zero, placedRisk, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))]
    have e : (n:ℝ) = (n:ℝ)^(2/3:ℝ) * cb n := by
      rw [cb, ← Real.rpow_add hn']; norm_num
    rw [e] at j8
    have j9 : (n:ℝ)^(2/3:ℝ) * |∫ X, knotLoss f X (placed (R n X) (G n)) ∂iidLaw (densLaw f) n -
        ∫ X, knotLoss f X (placed r (G n)) ∂iidLaw (densLaw f) n| * cb n ≤ 3*ε/4 * cb n := by
      rw [← e] at j8
      calc _ = (n:ℝ)^(2/3:ℝ) * cb n * |∫ X, knotLoss f X (placed (R n X) (G n))
            ∂iidLaw (densLaw f) n - ∫ X, knotLoss f X (placed r (G n)) ∂iidLaw (densLaw f) n| := by
            ring
        _ ≤ _ := by rw [← e]; exact j8
    have := le_of_mul_le_mul_right j9 hcb
    linarith
  have := hdiff.add hlim
  rw [zero_add] at this
  exact this.congr fun n => by ring

end OracleCount.SampleMenu
