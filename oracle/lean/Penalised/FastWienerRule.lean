module
public import Penalised.FastWienerReserve
import Mathlib.Tactic

/-! Expected statistics for arbitrary measurable finite menus, including path-dependent rules. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerRule
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve
open scoped Classical

variable {T : ℝ} {m : ℕ} {G : Grid m} {D : Path → Bins}

structure Rule (T : ℝ) (D : Path → Bins) : Prop where
  large : 1 ≤ T
  valid : ∀ W, Fits 0 T (D W)
  finite : ∃ S : Finset Bins, ∀ W, D W ∈ S
  obs : ∀ P : Bins → Prop, MeasurableSet {W | P (D W)}

theorem fixed (ht : 1 ≤ T) {C : Bins} (h : Fits 0 T C) :
    Rule T (fun _ => C) :=
  ⟨ht,fun _ => h,⟨{C},by simp⟩,fun P => MeasurableSet.const _⟩

theorem picking (hg : Full G) (hh : 1 ≤ m*G.step) (t : ℝ) :
    Rule (m*G.step) (pick G t) := by
  refine ⟨hh,fun W => WienerCost.fits (valid hg t W),⟨G.menu,fun W => (winner G).mem _⟩,?_⟩
  intro P
  have h := (winner G).obs (fun _ C => if P C then 1 else 0) (fun _ => measurable_const)
  have hs : Measurable (fun W => t • SurvivalSample.sample G W) :=
    (SurvivalSample.sample_meas G).const_smul t
  simpa [Function.comp_def,pick] using measurableSet_eq_fun (h.comp hs) (measurable_const (a := (1:ℝ)))

theorem Rule.meas (h : Rule T D) (g : Path → Bins → ℝ) (hg : ∀ C, Measurable (fun W => g W C)) :
    Measurable fun W => g W (D W) := by
  obtain ⟨S,hs⟩ := h.finite
  have he : (fun W => g W (D W)) =
      fun W => ∑ C ∈ S, {V | D V = C}.indicator (fun V => g V C) W := by
    ext W
    simp [indicator,hs W]
  exact he.symm ▸ (Finset.measurable_fun_sum _ fun C _ => (hg C).indicator (h.obs (· = C)))

def tally (D : Path → Bins) (f : Path → Bin → ℝ) (W : Path) := ∑ e ∈ D W, f W e

def B₀ (_ : Path) := cubic
def N₀ (_ : Path) (_ : Bin) : ℝ := 1

structure Controlled (f : Path → Bin → ℝ) : Prop where
  meas : ∀ e, Measurable (fun W => f W e)
  bound : ∀ W e, |f W e| ≤ mag W e

theorem cb : Controlled B₀ := ⟨fun _ => measurable_const,fun W e => (basic W e).2.1⟩
theorem cn : Controlled N₀ := ⟨fun _ => measurable_const,fun W e => by simpa [N₀] using (basic W e).2.2.1⟩

theorem cx : Controlled xterm := by
  refine ⟨fun e => ?_,fun W e => (basic W e).2.2.2.1⟩
  have hi : Continuous (fun W : Path => ∫ x in e.1..e.2, W x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (W : Path) x => W x) (by exact continuous_eval) _ _
  unfold xterm Local.cross
  fun_prop

theorem cq : Controlled Local.noise :=
  ⟨fun _ => by unfold Local.noise; fun_prop,fun W e => (basic W e).2.2.2.2⟩

variable {f : Path → Bin → ℝ}

theorem Rule.control (h : Rule T D) (hf : Controlled f) (W : Path) :
    |tally D f W| ≤ reserve T W :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun e _ => hf.bound W e)).trans (sum_mag W (h.valid W)))

theorem Rule.integrable (h : Rule T D) (hf : Controlled f) :
    Integrable (tally D f) wiener := by
  have hm : Measurable (tally D f) := h.meas (fun W C => ∑ e ∈ C, f W e)
    (fun _ => Finset.measurable_fun_sum _ fun e _ => hf.meas e)
  exact (reserve_int T).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact h.control hf W)

def meanTerm (T : ℝ) (D : Path → Bins) (f : Path → Bin → ℝ) :=
  (∫ W, tally D f W ∂wiener) / T

theorem Rule.bound (h : Rule T D) (hf : Controlled f) : |meanTerm T D f| ≤ K := by
  have hp := zero_lt_one.trans_le h.large
  rw [meanTerm,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm K]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono (h.integrable hf).abs (reserve_int T) (h.control hf)).trans (mean_le h.large))

def tuple (T : ℝ) (D : Path → Bins) : Stats :=
  (meanTerm T D B₀,meanTerm T D N₀,meanTerm T D xterm,meanTerm T D Local.noise)

end OracleCount.Penalised.Extreme.Fast.WienerRule
