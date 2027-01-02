module
public import Penalised.PeakMass
public import Penalised.Outward
public import Penalised.Survival
public import Penalised.Localize
import Mathlib.Tactic

/-! A sharp Brownian tent occurs with positive probability at every
sufficiently large amplitude. The common-cut hypothesis follows. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem wins_eq (δ t : ℝ) :
    wins δ t = (backwards t ⁻¹' below δ) ∩ (forwards t ⁻¹' below δ) := by
  ext W
  constructor
  · intro hw
    constructor
    · intro x hx
      change W (t-x) - W t < 0
      apply sub_neg.mpr
      have he : |t-(t-(x:ℝ))| = (x:ℝ) := by rw [sub_sub_cancel,abs_of_nonneg x.2.1]
      exact hw _ (he.symm ▸ hx) (he.symm ▸ x.2.2)
    · intro x hx
      change W (t+x) - W t < 0
      apply sub_neg.mpr
      have he : |t-(t+(x:ℝ))| = (x:ℝ) := by
        rw [show t-(t+(x:ℝ)) = -(x:ℝ) by ring,abs_neg,abs_of_nonneg x.2.1]
      exact hw _ (he.symm ▸ hx) (he.symm ▸ x.2.2)
  · rintro ⟨hb,hf⟩ x hx hu
    rcases le_total x t with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx hu
      have hh : W (t-(t-x))-W t < 0 := hb ⟨t-x,sub_nonneg.mpr h,hu⟩ hx
      rwa [sub_sub_cancel,sub_neg] at hh
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hx hu
      have hh : W (t+(x-t))-W t < 0 := hf ⟨x-t,sub_nonneg.mpr h,hu⟩ hx
      rwa [show t+(x-t) = x by ring,sub_neg] at hh

theorem brownian_wins : WinEstimate := by
  obtain ⟨c,hc,hs⟩ := survival
  refine ⟨c,hc,fun δ hd hu t ht hv => ?_⟩
  rw [wins_eq]
  have he := below_measurable δ
  exact ⟨((backwards_measurable t) he).inter ((forwards_measurable t) he),
    (hs δ hd hu).trans_eq (outward t ht hv he).symm⟩

theorem brownian_peak {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) (hr' : r ≤ 1/4) :
    ∀ᶠ M : ℝ in atTop, 0 < wiener.real (block 0 ⁻¹' peakEvent M ε r) :=
  peak_mass_of_wins brownian_wins he hr hr'

theorem unbounded_peaks (A : ℝ) :
    ∃ M ≥ A, 0 < wiener.real (block 0 ⁻¹' peakEvent M (1/32768) (1/32)) :=
  ((eventually_ge_atTop A).and (brownian_peak (by norm_num) (by norm_num) (by norm_num))).exists

theorem brownian_forcing (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) : HasForcingBlock θ p := by
  obtain ⟨M,hm,hpos⟩ := unbounded_peaks (tentScale θ p (1/32768) (1/32))
  exact ⟨_,(peak_closed _ _ _).measurableSet,hpos,
    forcing_of_scale hp (by norm_num) le_rfl (by norm_num) (by norm_num) hm⟩

/-- The limiting expected loss per unit length. -/
def lossConstant (θ p : ℝ) := deriv (H θ p) 0

/-- A signed bin price supports counts on either side of the free fit.
The tilt derivative still identifies the test risk. See
oracle/notes/count-optimism.md, section 5. -/
theorem brownian_deriv_signed (θ p : ℝ) :
    HasDerivAt (J θ p) (lossConstant θ p) 0 ∧ HasDerivAt (H θ p) (lossConstant θ p) 0 := by
  obtain ⟨M,hm,hpos⟩ := unbounded_peaks (tentScale θ |p| (1/32768) (1/32))
  have hf : HasForcingBlock θ p :=
    ⟨_,(peak_closed _ _ _).measurableSet,hpos,
      forcing_of_scale_signed (by norm_num) le_rfl (by norm_num) (by norm_num) hm⟩
  obtain ⟨c,hj,hh⟩ := common_cut_deriv_signed θ p hf
  rw [lossConstant, hh.deriv]
  exact ⟨hj,hh⟩

theorem brownian_deriv (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt (J θ p) (lossConstant θ p) 0 ∧ HasDerivAt (H θ p) (lossConstant θ p) 0 := by
  obtain ⟨c,hj,hh⟩ := deriv_of_unbounded_peaks unbounded_peaks θ hp
  rw [lossConstant, hh.deriv]
  exact ⟨hj,hh⟩

theorem brownian_loss_limit (θ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (l : ℕ → Path → List Bin)
    (hl : ∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧
      total (cost W θ p 0) (l n W) = value θ p 0 n W) :
    Tendsto (fun n : ℕ => (∫ W, total (integratedLoss W θ) (l n W) ∂wiener) / n)
      atTop (𝓝 (lossConstant θ p)) := by
  obtain ⟨c,hc,h⟩ := common_cut_loss θ hp (brownian_forcing θ hp)
  rw [lossConstant, hc.deriv]
  exact h l hl

theorem brownian_near_loss_limit (θ : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {d : ℕ → ℝ} (hd : Tendsto (fun n : ℕ => d n / n) atTop (𝓝 0))
    (l : ℕ → Path → List Bin)
    (hl : ∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧
      total (cost W θ p 0) (l n W) ≤ value θ p 0 n W + d n)
    (hm : ∀ n, AEStronglyMeasurable (fun W => total (integratedLoss W θ) (l n W)) wiener) :
    Tendsto (fun n : ℕ => (∫ W, total (integratedLoss W θ) (l n W) ∂wiener) / n)
      atTop (𝓝 (lossConstant θ p)) :=
  mean_loss_limit hp (brownian_deriv θ hp).2 hd l hl hm

/-- Differentiation commutes with the limit of the mean cost per unit
length at zero. No argmin or selection appears in the statement. -/
theorem mean_derivative_limit (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n : ℕ => deriv (fun q => mean θ p q n) 0 / n)
      atTop (𝓝 (deriv (H θ p) 0)) := by
  choose l hl he using fun n W => attained θ p 0 n W
  have hopt (n : ℕ) : ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧
      total (cost W θ p 0) (l n W) = value θ p 0 n W :=
    Eventually.of_forall fun W => ⟨hl n W, (he n W).symm⟩
  apply (brownian_loss_limit θ hp l hopt).congr'
  filter_upwards with n
  rw [(mean_deriv θ hp n (l n) (hopt n)).deriv]

end OracleCount.Penalised.Local
