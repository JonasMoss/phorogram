module
public import Penalised.FastMarkedRisk
import Mathlib.Tactic

/-! Exact splitting of the empirical expected risk at the short-bin cutoff. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedSplit
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate MarkedPieces MarkedRisk
open scoped Classical

variable {n : ℕ} {γ α b U : ℝ} {f : ℝ → ℝ} {D S : Bins}

def full (γ : ℝ) (f : ℝ → ℝ) (fit : (Fin n → ℝ) → Bins) (h : ℝ) :=
  (h⁻¹)^2 * ∫ X, powerLoss γ (mix γ n) (ext f) X (fit X) ∂data f n

def long (γ : ℝ) (f : ℝ → ℝ) (fit : (Fin n → ℝ) → Bins) (h L : ℝ) :=
  (h⁻¹)^2 * ∫ X, powerLoss γ (mix γ n) (ext f) X (longs (fit X) (h/L^6)) ∂data f n

theorem pointwise (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) (d : ℝ) :
    powerLoss γ (mix γ n) f X D = loss γ f X D d univ +
      powerLoss γ (mix γ n) f X (longs D d) := by
  have eq : bins D d univ = shorts D d := by
    ext e
    simp only [MarkedBase.mem_bins,shorts,Finset.mem_filter,mem_univ,and_true]
  rw [loss,eq]
  exact (Finset.sum_filter_add_sum_filter_not D (fun e => e.2-e.1 ≤ d)
    (MarkedBase.cell γ f X)).symm

theorem split {N : ℕ → ℕ} {L h W : ℕ → ℝ}
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (reg : Regime atTop N L h W) (hf : H1Density f)
    (P : Conditions f D S b U) (hg : 0 ≤ γ)
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i), Valid (W i) (fit i X)) :
    ∀ᶠ i in atTop, full γ f (fit i) (h i) =
      MarkedRisk.risk γ f (fit i) (h i) (L i) + long γ f (fit i) (h i) (L i) := by
  obtain ⟨T,hT⟩ := model hf P
  obtain ⟨_,_,_,hpoly⟩ := MarkedCrude.polynomial reg hf.dens hT.positive hg
  have := hf.prob
  filter_upwards [hpoly,obs,hfit,reg.pos,reg.pos_n,reg.cube]
    with i hp ho hv hh hn hc
  let d := h i/L i^6
  let F := fun X => powerLoss γ (mix γ (N i)) (ext f) X (fit i X)
  let Z := fun X => loss γ (ext f) X (fit i X) d univ
  have hi (t : ℝ) := MarkedCrude.integrable hf.dens.cont hg MeasurableSet.univ ho hv
    (fun X B => hp X B t univ)
  have hF : Integrable F (data f (N i)) := by
    refine (hi 1).congr ?_
    filter_upwards [hv] with X hX
    have eq : bins (fit i X) 1 univ = fit i X := by
      ext e
      rw [MarkedBase.mem_bins]
      refine ⟨And.left,fun he => ?_⟩
      obtain ⟨hl,_,hr⟩ := hX.1.proper e he
      exact ⟨he,by linarith,trivial⟩
    rw [loss,eq]
    rfl
  have hlong : (fun X => powerLoss γ (mix γ (N i)) (ext f) X (longs (fit i X) d)) =
      fun X => F X - Z X := by
    funext X
    exact (eq_sub_of_add_eq' (pointwise γ (ext f) X (fit i X) d).symm)
  have scale : h i*((N i:ℝ)/L i) = ((h i)⁻¹)^2 := by rw [← hc]; field_simp
  change (h i)⁻¹^2 * (∫ X, F X ∂data f (N i)) =
    (∫ X, h i*((N i:ℝ)/L i)*Z X ∂data f (N i)) +
      (h i)⁻¹^2 * (∫ X, powerLoss γ (mix γ (N i)) (ext f) X (longs (fit i X) d) ∂data f (N i))
  rw [integral_const_mul,scale,hlong,integral_sub hF (show Integrable Z _ from hi d)]
  ring

end OracleCount.Penalised.Extreme.Fast.MarkedSplit
