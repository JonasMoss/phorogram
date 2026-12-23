module

public import NoUniform.Family
public import NoUniform.Tube
public import NoUniform.Repair
public import NoUniform.Ratio
public import NoUniform.Signs
public import GeneralPilot.Compact
public import Uniform.Lower
import Mathlib.Tactic

/-! WIP: never compiled, contains sorry. The event around a bump, and the average over the signs.
Notation: A = y^3, x_j = pt D l j, Q = Measure.pi fun _ => unitVol. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open GeneralPilot

variable {M n : ℕ} {D b l y t : ℝ} {σ : Fin M → Bool} {j : Fin M}

/-- The count errors around the point j are typical for the sign +. Same event for all signs. -/
def Typical (y D b l : ℝ) (j : Fin M) (X : Fin n → ℝ) : Prop := ∀ t ∈ Icc (0:ℝ) 1,
  |cdfErr (tilt b) X t - cdfErr (tilt b) X (pt D l j) - y^3*b*l^2*rise ((t - pt D l j)/l)| ≤
    b*l^2*((y^3 + y^2*(|t - pt D l j|/l))/200)

/-- WIP. Case |t-x_j| ≤ (D-2)l: Short.near, the left side is 0. Otherwise the own copy is 0 and
|signed| ≤ 1 (Short.bound, rise_nonneg, rise_le), and D-2 ≥ 400y. -/
theorem copy (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D) (σ : Fin M → Bool) :
    y^3*|signed rise D l σ t - sg (σ j)*rise ((t - pt D l j)/l)| ≤
      y^2*(|t - pt D l j|/l)/400 := by
  sorry

/-- WIP. By prim_fam: cdfErr fam t = cdfErr tilt t - y^3 b l^2 signed rise t. Then copy at t; the
signed sum at x_j is 0 by Short.near and rise 0 = 0. -/
theorem typical_of_tube (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D)
    (hσ : σ j = true) {X : Fin n → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1,
      |cdfErr (fam (y^3) D b l σ) X t - cdfErr (fam (y^3) D b l σ) X (pt D l j)| ≤
        b*l^2*((y^3 + y^2*(|t - pt D l j|/l))/400)) : Typical y D b l j X := by
  sorry

/-- WIP. shape: Short.near and clip_of_mem. second: prim_fam, prim_tilt (the linear part gives
b(q-p)^2/4 exactly), |signed rise| ≤ 1. tube: as above, 1/200 + 1/400; for the sign - the own
copy of rise is 0 outside (x_j, x_j+2l). -/
theorem window_of_typical (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D)
    (σ : Fin M → Bool) {X : Fin n → ℝ} (h : Typical y D b l j X) :
    Window (fam (y^3) D b l σ) X (pt D l j) l b y (1 + b*(pt D l j - 1/2)) (σ j) := by
  sorry

/-- WIP. overlap with θ = 48/5 y^6: fam σ - fam (flip j σ) = 2 sg(σ j) y^3 b l bump((t-x_j)/l), then
unit_int, int_scale, int_bump_out and n b^2 l^3 = 1. The probability is the integral of the density
over H by iid_density, withDensity_apply. -/
theorem likely (G : Good M (y^3) D b l) (hn : n*(b^2*l^3) = 1) (σ : Fin M → Bool) (j : Fin M)
    {H : Set (Fin n → ℝ)} (hm : MeasurableSet H)
    (hH : 1/2 ≤ (iidLaw (densLaw (fam (y^3) D b l σ)) n).real H) :
    1/(4*(1+Real.exp (2*(48/5*y^6)))) ≤ ∫ X in H, min (NoUniform.dens (fam (y^3) D b l σ) X)
      (NoUniform.dens (fam (y^3) D b l (flip j σ)) X) ∂(Measure.pi fun _ => unitVol) := by
  sorry

/-- WIP. Upper bound for the oracle risk with a grid of width at most l. Copy the proof of
Dens.cheap with T = 1/l, but use n*(w^2*Γ) ≤ n*l^2*Γ. Do not use Dens.cheap itself: its width is
n^{-1/3}, and then c depends on b. -/
theorem oracle_fam (G : Good M (y^3) D b l) (hn : n*(b^2*l^3) = 1) (σ : Fin M → Bool) :
    n * ∫ X, oracleLoss (fam (y^3) D b l σ) X ∂sampleLaw (fam (y^3) D b l σ) n ≤
      ((1+24*y^3)^2 + 2)/l := by
  sorry

/-- WIP. **The average over the signs.** Pointwise for almost every X: signs_average with α = Bins,
ok = FreePartition, loss P σ = lossOf (fam σ) X P, L σ = oracleLoss (fam σ) X, w σ = dens (fam σ) X,
S = {j | X ∈ H j}, step from repair and window_of_typical. Then integrate over Q; for σ j = false
use the symmetry of min and flip_flip. -/
theorem average (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D)
    (hn : n*(b^2*l^3) = 1) {H : Fin M → Set (Fin n → ℝ)} (hm : ∀ j, MeasurableSet (H j))
    (ht : ∀ᵐ X ∂(Measure.pi fun _ : Fin n => unitVol), ∀ j, X ∈ H j → Typical y D b l j X)
    (hp : ∀ j σ, σ j = true → 1/2 ≤ (iidLaw (densLaw (fam (y^3) D b l σ)) n).real (H j))
    {B : (Fin n → ℝ) → Bins} (hB : ∀ X, FreePartition (B X))
    {g : (Fin M → Bool) → (Fin n → ℝ) → ℝ}
    (hgi : ∀ σ, Integrable (g σ) (sampleLaw (fam (y^3) D b l σ) n))
    (hg : ∀ σ, ∀ᵐ X ∂sampleLaw (fam (y^3) D b l σ) n,
      histLoss (fam (y^3) D b l σ) X (B X) ≤ g σ X) :
    y^6/5*(b^2*l^3)*(M*2^M*(1/(4*(1+Real.exp (2*(48/5*y^6)))))/2) ≤
      ∑ σ, ((∫ X, g σ X ∂sampleLaw (fam (y^3) D b l σ) n) -
        ∫ X, oracleLoss (fam (y^3) D b l σ) X ∂sampleLaw (fam (y^3) D b l σ) n) := by
  sorry

/-- WIP. **No rule is uniformly sharp over Lipschitz densities**, with an absolute constant c. G is
any measurable majorant of the loss, so that no measurability of the rule is needed. -/
theorem no_uniform_lipschitz : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ B : (Fin n → ℝ) → Bins, (∀ X, FreePartition (B X)) → ∃ f : ℝ → ℝ, H1Density f ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, |f x - f z| ≤ L*|x - z|) ∧
      (∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ f x) ∧ (∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x) ∧
      Integrable (oracleLoss f) (sampleLaw f n) ∧ 0 < ∫ X, oracleLoss f X ∂sampleLaw f n ∧
      ∀ G : (Fin n → ℝ) → ENNReal, Measurable G →
        (∀ᵐ X ∂sampleLaw f n, ENNReal.ofReal (histLoss f X (B X)) ≤ G X) →
        ENNReal.ofReal ((1+c) * ∫ X, oracleLoss f X ∂sampleLaw f n) ≤
          ∫⁻ X, G X ∂sampleLaw f n := by
  sorry

end OracleCount.NoUniform
