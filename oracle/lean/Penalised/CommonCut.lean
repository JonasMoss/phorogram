module
public import Penalised.Agreement
public import Penalised.Marked
public import Penalised.Loss
import Mathlib.Tactic

/-! Finite-horizon differentiation and infinite-horizon reduction to one
positive-probability cylinder. No selection hypothesis on exact fits. -/
open MeasureTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

/-- Even an arbitrary choice among optimal lists gives a measurable loss
up to a null set. The lists themselves need not be measurable. -/
theorem optimal_loss_measurable (θ p : ℝ) (n : ℕ) (l : Path → List Bin)
    (hl : ∀ᵐ W ∂wiener, Tiles 0 n (l W) ∧
      total (cost W θ p 0) (l W) = value θ p 0 n W) :
    AEStronglyMeasurable (fun W => total (integratedLoss W θ) (l W)) wiener := by
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
    (f := fun q W => (value θ p q n W - value θ p 0 n W)/q)
  · exact fun q => (((value_measurable _ _ _ _).sub
      (value_measurable _ _ _ _)).div_const q).aestronglyMeasurable
  filter_upwards [finite_deriv θ p,hl] with W hw h
  obtain ⟨c,hc,_,he⟩ := hw n
  rw [he _ h.1 h.2]
  exact zero_slope.mp hc

/-- Differentiation of the *mean* optimum at each fixed horizon. -/
theorem mean_deriv (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) (l : Path → List Bin)
    (hl : ∀ᵐ W ∂wiener, Tiles 0 n (l W) ∧
      total (cost W θ p 0) (l W) = value θ p 0 n W) :
    HasDerivAt (fun q => mean θ p q n)
      (∫ W, total (integratedLoss W θ) (l W) ∂wiener) 0 := by
  let F := fun q W => (value θ p q n W - value θ p 0 n W)/q
  have hq : ∀ᶠ q in 𝓝[≠] (0:ℝ), |q| ≤ 1/4 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/4)] with q h
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h
    exact h.le
  have hm (q : ℝ) : AEStronglyMeasurable (F q) wiener :=
    (((value_measurable _ _ _ _).sub (value_measurable _ _ _ _)).div_const q).aestronglyMeasurable
  have hb : ∀ᶠ q in 𝓝[≠] (0:ℝ), ∀ᵐ W ∂wiener, ‖F q W‖ ≤ cap θ p n W := by
    filter_upwards [hq,self_mem_nhdsWithin] with q h hne
    filter_upwards with W
    have hu := tilt_change θ p (a := q) (b := 0) (by norm_num) (by norm_num) n W
    have hd := tilt_change θ p (a := 0) (b := q) (by linarith [(abs_le.mp h).1])
      (by linarith [(abs_le.mp h).2]) n W
    simp only [sub_zero,zero_sub,abs_neg] at hu hd
    have hc := cap_nonneg θ p n W
    change q ≠ 0 at hne
    simp only [F, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
    have ht := mul_nonneg (abs_nonneg q) hc
    unfold cap at ht ⊢
    apply abs_le.mpr
    constructor <;> linarith
  apply zero_slope.mpr
  have he : ∀ᵐ W ∂wiener, Tendsto (fun q => F q W) (𝓝[≠] 0)
      (𝓝 (total (integratedLoss W θ) (l W))) := by
    filter_upwards [finite_deriv θ p,hl] with W hw h
    obtain ⟨c,hc,_,he⟩ := hw n
    rw [he _ h.1 h.2]
    exact zero_slope.mp hc
  apply (tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
    hb (cap_int θ p n) he).congr'
  filter_upwards [hq] with q h
  unfold F mean
  rw [integral_div, integral_sub (value_int θ hp (show |q| ≤ 1/2 by linarith) n)
    (value_int θ hp (q := 0) (by norm_num) n)]

def HasForcingBlock (θ p : ℝ) : Prop :=
  ∃ E : Set Block, MeasurableSet E ∧ 0 < wiener.real (block 0 ⁻¹' E) ∧ Forces θ p E

theorem common_cut_deriv_signed (θ p : ℝ) (hf : HasForcingBlock θ p) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 := by
  obtain ⟨E,hm,hpos,hg⟩ := hf
  exact deriv_of_block θ p (brownian_agreement θ p) hm hpos hg

theorem common_cut_deriv (θ : ℝ) {p : ℝ} (_hp : 0 ≤ p) (hf : HasForcingBlock θ p) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 :=
  common_cut_deriv_signed θ p hf

theorem common_cut_loss (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (hf : HasForcingBlock θ p) :
    ∃ c, HasDerivAt (H θ p) c 0 ∧ ∀ l : ℕ → Path → List Bin,
      (∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧
        total (cost W θ p 0) (l n W) = value θ p 0 n W) →
      Tendsto (fun n : ℕ => (∫ W, total (integratedLoss W θ) (l n W) ∂wiener) / n)
        atTop (𝓝 c) := by
  obtain ⟨c,_,hc⟩ := common_cut_deriv θ hp hf
  refine ⟨c,hc,fun l hl => mean_loss_limit hp hc (d := fun _ => 0)
    (by simp) l ?_ (fun n => optimal_loss_measurable θ p n _ (hl n))⟩
  intro n
  filter_upwards [hl n] with W h
  exact ⟨h.1,by rw [h.2,add_zero]⟩

end OracleCount.Penalised.Local
