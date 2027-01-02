module
public import Penalised.FastTransfer
import Mathlib.Tactic

/-! Integrable remainders for all valid partitions, before applying Markov's inequality. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {γ M a A d L w : ℝ} {n : ℕ} {X : Fin n → ℝ}
local notation "μ" => iidLaw (densLaw f)

theorem PrefixBudget.increase {Q : Measure ℝ} {t r s : ℝ}
    (h : PrefixBudget Q X w t r) (hle : r ≤ s) : PrefixBudget Q X w t s := by
  intro D hd hdis
  obtain ⟨Y,h1,h2,h3⟩ := h D hd hdis
  exact ⟨Y,h1,h2.trans hle,h3⟩

def Budgets (f : ℝ → ℝ) (X : Fin n → ℝ) (a A w L d r : ℝ) :=
  (PrefixBudget (densLaw f) X w (longPrice a A (6*L)) (d*(1+r)) ∧
   PrefixBudget (densLaw f) X (splitAt d L) (longPrice a A (14*log L)) (d*(1+r))) ∧
  PrefixBudget (densLaw f) X 1 (longPrice a A (2*log L)) (1+r)

variable {u : ℕ → ℝ}
local notation "Λ" => Fast.gap u
local notation "δ" => countScale (Fast.gap u)

theorem Dense.budgets (hw : Dense u) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∃ R : (Fin n → ℝ) → ℝ,
      (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧ (∫ X, R X ∂μ n) ≤ C/Λ n ∧
      ∀ᵐ X ∂μ n, Budgets f X a A (u n) (Λ n) (δ n) (R X) := by
  obtain ⟨B,hB,h⟩ := prefix_bins
  have hb : 0 < B := by linarith
  let C := 192*B*(4*A/a+1)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hw.scales.ready ha hA,hw.scales.identity,eventually_ge_atTop 2,
    (hw.scales.mass_ratio ha).eventually (eventually_ge_atTop 6),
    (tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1)]
    with n hn hi hn' hv hg
  change 1 ≤ log (Λ n) at hg
  have hd := hn.1.count
  have hl : 0 < Λ n := by linarith [hn.1.large]
  have hu := hn.1.width
  have aux (w x d : ℝ) (hw : 0 < w) (hx : 1 ≤ x) (hm : x ≤ n*a*w/2)
      (he : exp (-x/2)/w ≤ d/Λ n) :
      ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧
        (∫ X, R X ∂μ n) ≤ C*(d/Λ n) ∧
        ∀ᵐ X ∂μ n, PrefixBudget (densLaw f) X w (longPrice a A x) (R X) := by
    obtain ⟨R,hp,hr,hb',hr'⟩ := h hf hn' hs ha hA hw hx hm
    refine ⟨R,hp,hr,hb'.trans ?_,hr'⟩
    have := mul_le_mul_of_nonneg_left he hc.le
    unfold C at *
    simp only [div_eq_mul_inv] at this ⊢
    linarith only [this]
  obtain ⟨S,hs₀,hs₁,hs₂,hs₃⟩ := aux _ _ _ hu (by linarith [hn.1.large] : 1 ≤ 6*Λ n)
    ((le_div_iff₀ hl).mp hv) (short_exp hd hn.1.large hu hi.2.2)
  obtain ⟨T,ht₀,ht₁,ht₂,ht₃⟩ := aux _ _ (δ n) (by unfold splitAt; positivity :
    0 < splitAt (δ n) (Λ n)) hn.1.log_min hn.2 (by
      rw [show -(14*log (Λ n))/2 = -((7:ℕ)*log (Λ n)) by push_cast; ring,
        exp_neg,exp_natCast_mul,exp_log hl]
      unfold splitAt
      field_simp
      norm_num)
  obtain ⟨G,hg₀,hg₁,hg₂,hg₃⟩ := aux 1 (2*log (Λ n)) 1 one_pos (by linarith)
    (by linarith [hn.2,mul_le_mul_of_nonneg_left hn.1.support (by positivity : 0 ≤ n*a)])
    (by rw [show -(2*log (Λ n))/2 = -log (Λ n) by ring,exp_neg,exp_log hl,div_one,one_div])
  refine ⟨fun X => (S X+T X)/δ n + G X,fun X =>
    add_nonneg (div_nonneg (add_nonneg (hs₀ X) (ht₀ X)) hd.le) (hg₀ X),
    ((hs₁.add ht₁).div_const _).add hg₁,?_,?_⟩
  · have hst : Integrable (fun X => S X+T X) (μ n) := hs₁.add ht₁
    rw [integral_add (hst.div_const _) hg₁,integral_div,integral_add hs₁ ht₁]
    refine (add_le_add (div_le_div_of_nonneg_right (add_le_add hs₂ ht₂) hd.le) hg₂).trans_eq ?_
    field_simp
    ring
  filter_upwards [hs₃,ht₃,hg₃] with X hS hT hG
  have hle : S X+T X ≤ δ n*(1+((S X+T X)/δ n+G X)) := by
    rw [mul_add,mul_add,mul_div_cancel₀ _ hd.ne']
    linarith [mul_nonneg hd.le (hg₀ X)]
  exact ⟨⟨PrefixBudget.increase hS ((le_add_of_nonneg_right (ht₀ X)).trans hle),
    PrefixBudget.increase hT ((le_add_of_nonneg_left (hs₀ X)).trans hle)⟩,
    PrefixBudget.increase hG (by linarith [div_nonneg (add_nonneg (hs₀ X) (ht₀ X)) hd.le])⟩

theorem Model.noise_budget_gap {θ : ℝ} (h : Model f g γ M) (hw : Dense u)
    (htheta : 0 < θ) (htheta' : θ ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∃ R : (Fin n → ℝ) → ℝ,
      (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧ (∫ X, R X ∂μ n) ≤ C/Λ n ∧
      ∀ᵐ X ∂μ n, ∀ D, Valid (u n) D →
        fluctuation γ f X (δ n) (Λ n) D ≤ (1/2+2*θ)*tally γ f (δ n) D + 1 + R X := by
  have ha := h.a_pos
  have hA := h.A_pos
  have hV := h.V_nn
  have hJ := h.J_nn
  obtain ⟨C,hc,hall⟩ := simultaneous_noise ha hA
  have ht := threshold_ratio ha h.A hw.gap_top (hw.scales.mass_ratio ha)
  have hg : Tendsto (fun n => longPrice h.a h.A (14*log (Λ n))/Λ n) atTop (𝓝 0) := by
    have hu := (log_ratio hw.gap_top).const_mul (64*(4*h.A/h.a+2)*14)
    rw [mul_zero] at hu
    exact hu.congr (fun n => by unfold longPrice; ring)
  refine ⟨(h.V+1)*C,by positivity,?_⟩
  filter_upwards [hw.scales.ready ha hA,eventually_ge_atTop 2,
    ht.eventually (gt_mem_nhds (by linarith : (1:ℝ)<(1+2*θ))),
    hg.eventually (gt_mem_nhds htheta),
    hw.scales.count_top.eventually (eventually_ge_atTop (h.V+h.J))]
    with n hn hn' ht' hg' hd'
  obtain ⟨hr,hx⟩ := hn
  have hl : 0 < Λ n := by linarith [hr.large]
  have hd := hr.count
  obtain ⟨R,hp,hi,hm,_,hu⟩ := hall h.dens hn' h.means hr.width hr.unit hr.grid hr.large
    hr.overhead hr.count (by unfold tiltSize; positivity) hr.tilt hr.support hr.cover
    hr.window hr.singles hr.pairs hr.mass_min hr.admissible hr.rounding hr.log_min hx
  refine ⟨fun X => h.V*R X/δ n,fun X => div_nonneg (mul_nonneg hV (hp X)) hd.le,
    (hi.const_mul _).div_const _,?_,?_⟩
  · rw [integral_div,integral_const_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hV) hd.le).trans ?_
    field_simp
    linarith
  filter_upwards [hu] with X hX
  intro D hD
  obtain ⟨hz,had⟩ := power_weights h.dens.cont hD.1 hJ
    (fun x hx => ⟨h.v_pos.le.trans (h.weights x hx).1,(h.weights x hx).2⟩) h.lip
  let z := powerWeight f γ
  let T := threshold h.a h.A (Λ n) (Fast.mass h.a u n)
  let G := longPrice h.a h.A (14*log (Λ n))
  let U := total (longs D (splitAt (δ n) (Λ n))) z
  have hT : T ≤ (1+2*θ)*Λ n := ((div_lt_iff₀ hl).mp ht').le
  have hG : G ≤ θ*Λ n := ((div_lt_iff₀ hl).mp hg').le
  have hU : 0 ≤ U := Finset.sum_nonneg fun e he => (hz e (Finset.mem_filter.mp he).1).1
  have hle : U ≤ total D z := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun e he _ => (hz e he).1)
  have h1 := hX D hD z h.V h.J hV hJ hz had
  have h2 := mul_le_mul_of_nonneg_left (min_le_right
    (total (shorts D (splitAt (δ n) (Λ n))) z) (total D z/2)) (hl.le.trans hr.floor)
  change noise _ X D z ≤ T * min (total (shorts D (splitAt (δ n) (Λ n))) z) (total D z/2) + T/2*(h.V+h.J) + G*U + h.V*R X at h1
  have h3 := mul_le_mul_of_nonneg_right hT (hU.trans hle)
  have h4 := mul_le_mul_of_nonneg_right (hT.trans (show (1+2*θ)*Λ n ≤ 2*Λ n by gcongr; linarith)) (add_nonneg hV hJ)
  have h5 := mul_le_mul_of_nonneg_right hG hU
  change noise _ X D z / (δ n*Λ n) ≤ (1/2+2*θ)*(total D z/δ n) + 1 + h.V*R X/δ n
  field_simp
  unfold T at *
  linarith only [h1,h2,h3,h4,h5,mul_le_mul_of_nonneg_left hle (show 0 ≤ θ*Λ n by positivity),
    mul_le_mul_of_nonneg_left hd' hl.le,mul_pos hd hl,
    mul_le_mul_of_nonneg_right hr.large (mul_nonneg hV (hp X)),mul_nonneg hV (hp X)]

theorem Model.noise_budget (h : Model f g γ M) (hw : Dense u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∃ R : (Fin n → ℝ) → ℝ,
      (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧ (∫ X, R X ∂μ n) ≤ C/Λ n ∧
      ∀ᵐ X ∂μ n, ∀ D, Valid (u n) D →
        fluctuation γ f X (δ n) (Λ n) D ≤ 3/4*tally γ f (δ n) D + 1 + R X := by
  simpa only [show (1:ℝ)/2+2*(1/8) = 3/4 by norm_num] using
    h.noise_budget_gap hw (by norm_num : (0:ℝ) < 1/8) le_rfl

end OracleCount.Penalised.Extreme.Fast
