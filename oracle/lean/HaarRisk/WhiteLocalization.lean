module
public import HaarRisk.WhiteField
public import HaarRisk.WhiteProcess
public import HaarRisk.NodalPieces
public import HaarRisk.MacroRisk
import Mathlib.Tactic

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

variable {f P : ℝ → ℝ} {S : Finset ℝ} {hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1}

def densityAmp (f : ℝ → ℝ) (x : ℝ) := √(ext f x)

/-- Expected normalized cost of the recursive oracle in Gaussian noise. -/
def gaussianRisk (S : Finset ℝ) (f : ℝ → ℝ) (m : ℝ) :=
  meanValue whiteLaw (fractionCuts S) (ext f) (whiteProcess (densityAmp f) m) m

def nodalRisk (S : Finset ℝ) (J : ℕ) (f : ℝ → ℝ) (m : ℝ) :=
  meanValue whiteLaw (fractionCuts S) (nodal J f) (whiteProcess (nodalNoise J f) m) m

theorem densityAmp_cont (hf : H1Density f) : Continuous (densityAmp f) :=
  hf.dens.cont.sqrt

theorem whiteClock_increment (v : ℝ → ℝ) (m : ℝ) :
    whiteClock v m 1 - whiteClock v m 0 = (∫ x in (0:ℝ)..1, v x^2)/m := by
  simp [whiteClock,whiteEnd]

theorem white_mass (hf : H1Density f) (m : ℝ) :
    whiteClock (densityAmp f) m 1 - whiteClock (densityAmp f) m 0 = 1/m := by
  rw [whiteClock_increment]
  simp_rw [densityAmp, Real.sq_sqrt (hf.dens.nonneg _),hf.dens.mass]

theorem density_clock (hf : H1Density f) (m : ℝ) (hm : 1 ≤ m) :
    GaussianClock whiteLaw (whiteProcess (densityAmp f) m) (whiteClock (densityAmp f) m) :=
  whiteProcess_clock ((densityAmp_cont hf).intervalIntegrable 0 1)
    (((densityAmp_cont hf).pow 2).intervalIntegrable 0 1) (by linarith)

theorem nodal_clock (J : ℕ) (f : ℝ → ℝ) (m : ℝ) (hm : 1 ≤ m) :
    GaussianClock whiteLaw (whiteProcess (nodalNoise J f) m) (nodalClock J f m) :=
  whiteProcess_clock (v := nodalNoise J f) ((nodal_signal (NodalGrid.amp f) J).int 0 1)
    ((nodal_signal (NodalGrid.amp f) J).sq 0 1) (by linarith)

theorem diff_clock (hf : H1Density f) (J : ℕ) (m : ℝ) (hm : 1 ≤ m) :
    GaussianClock whiteLaw (fun t ω => whiteProcess (densityAmp f) m t ω -
      whiteProcess (nodalNoise J f) m t ω)
      (whiteClock (fun x => densityAmp f x - nodalNoise J f x) m) :=
  whiteProcess_diff (u := nodalNoise J f) ((densityAmp_cont hf).intervalIntegrable 0 1)
    (((densityAmp_cont hf).pow 2).intervalIntegrable 0 1)
    ((nodal_signal (NodalGrid.amp f) J).int 0 1)
    ((nodal_signal (NodalGrid.amp f) J).sq 0 1) (by linarith)

theorem white_pieces (hp : FieldProfile (whiteField hs) P) {J : ℕ} (hJ : 0 < J)
    (f : ℝ → ℝ) : ∃ B K, Piecewise whiteLaw (whiteField hs) P (nodal J f)
      (deriv (nodal J f)) (whiteProcess (nodalNoise J f)) (nodalClock J f)
      (nodalTarget J f P) B K :=
  nodal_pieces hJ hp (nodal_clock J f) fun m hm _ _ he hq hlin =>
    white_match hs (nodal_clock J f m hm) he hq hlin

theorem white_coupling (hf : H1Density f) (hp : FieldProfile (whiteField hs) P) :
    NodalCoupling whiteLaw (whiteField hs) P f (whiteProcess (densityAmp f))
      (whiteClock (densityAmp f)) := by
  refine ⟨density_clock hf,fun m _ => (white_mass hf m).le,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with J hJ
  obtain ⟨B,K,hy⟩ := white_pieces hp hJ f
  exact ⟨_,_,_,B,K,_,hy,fun m hm =>
    ⟨diff_clock hf J m hm,(whiteClock_increment _ m).le⟩⟩

theorem white_macro_regret (hf : H1Density f) (hne : S.Nonempty)
    (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {a : ℝ} (ha : 0 < a) :
    ∃ E : ℝ → (WhiteVec → ℝ) → ℝ, (∀ m, 1 ≤ m → Integrable (E m) whiteLaw) ∧
      Tendsto (fun m => ∫ ω, E m ω ∂whiteLaw) atTop (𝓝 0) ∧
      ∀ m ω, ∀ T : Tree, T.Allowed (fractionCuts S) 0 1 →
        (∀ e ∈ T.bins 0 1, a ≤ e.2-e.1) →
        0 ≤ layoutRegret (fractionCuts S) (ext f) (whiteProcess (densityAmp f)) T m ω ∧
          layoutRegret (fractionCuts S) (ext f) (whiteProcess (densityAmp f)) T m ω ≤ E m ω := by
  obtain ⟨P,_,hp⟩ := white_profile hs hne
  exact h1_macro_regret hf hp (white_coupling hf hp) ha

theorem white_approx (hf : H1Density f) (hne : S.Nonempty)
    (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ m : ℝ, 1 ≤ m →
      |gaussianRisk S f m - nodalRisk S J f m| ≤ ε := by
  filter_upwards [nodal_mean_transfer whiteLaw hf S hne hs he] with J hJ
  intro m hm
  exact hJ m hm _ _ _ _ _ (density_clock hf m hm) (nodal_clock J f m hm)
    (diff_clock hf J m hm) (white_mass hf m).le (whiteClock_increment _ m).le

end OracleCount.HaarRisk
