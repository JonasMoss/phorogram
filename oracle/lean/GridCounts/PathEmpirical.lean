module
public import GridCounts.PathRecord
public import Penalised.EmpiricalKMT
import Mathlib.Tactic

/-! # Restriction of the empirical coupling to a window

For oracle/notes/ratio-one-general.md, §4. Take differences of
the empirical bridge approximation at the grid points and the
left endpoint. The cost is twice the global uniform error.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot
open Penalised

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {f : ℝ → ℝ} {n : ℕ} {l r T : ℝ}

/-- Bridge increments on a grid with probability clock u. -/
def bridgeVector (W : ℝ≥0 → Ω → ℝ) (a : ℝ) (u : ι → ℝ) (ω : Ω) (i : ι) :=
  W (u i).toNNReal ω - W a.toNNReal ω - (u i - a)*W 1 ω

def pathScale (T : ℝ) (v : ι → ℝ) (i : ι) := √T * v i

@[fun_prop]
theorem measurable_pathScale (T : ℝ) : Measurable (pathScale (ι := ι) T) := by
  unfold pathScale
  fun_prop

theorem bridgeVector_ae [Countable ι] (hw : IsBrownianReal W μ) (a : ℝ) (u : ι → ℝ) :
    AEMeasurable (bridgeVector W a u) μ := by
  have hm := hw.toIsPreBrownianReal.aemeasurable
  exact aemeasurable_pi_iff.mpr fun i =>
    ((hm (u i).toNNReal).sub (hm a.toNNReal)).sub ((hm 1).const_mul _)

/-- The KMT discrepancy in raw count units. -/
def bridgeError (f : ℝ → ℝ) (X : Fin n → ℝ) (W : ℝ≥0 → ℝ) (t : ℝ) :=
  (n:ℝ)*(leftCDF X t - prim (ext f) t) - √(n:ℝ) * bridgeAt W (prim (ext f) t)

def probClock (f : ℝ → ℝ) (t : ℝ) := prim (ext f) t

theorem bridge_scale_eq (ht : 0 < T) (hc : T^3 = (n:ℝ)) :
    √(n:ℝ) = T * √T := by
  rw [← hc,show T^3 = T^2*T by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]

omit [MeasurableSpace Ω] in
theorem bridge_window_eq (hf : H1Density f) (hn : 0 < n) (ht : 0 < T) (hc : T^3 = (n:ℝ))
    (hl : 0 ≤ l) (hr : r ≤ 1) (X : Fin n → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc l r) (ω : Ω) (i : ι) :
    windowPath (densLaw f) n T l (localRecord (Ico l r) (draw n X)) (u i) -
      pathScale T (bridgeVector W (probClock f l) (probClock f ∘ u) ω) i =
      (bridgeError f X (fun s => W s ω) (u i) - bridgeError f X (fun s => W s ω) l) / T := by
  rw [windowPath_eq hf hn X hl hr (hu i)]
  simp only [pathScale,bridgeVector,Function.comp_apply,probClock,bridgeError,bridgeAt,
    bridge_scale_eq ht hc]
  field_simp
  ring

omit [MeasurableSpace Ω] in
theorem bridge_window_miss (hf : H1Density f) (hn : 0 < n) (ht : 0 < T) (hc : T^3 = (n:ℝ))
    (hl : 0 ≤ l) (hr : r ≤ 1) (X : Fin n → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc l r) {ω : Ω} {d : ℝ}
    (h : (localRecord (Ico l r) (draw n X),
      pathScale T (bridgeVector W (probClock f l) (probClock f ∘ u) ω)) ∈
        pathMiss (densLaw f) n T l u (2*d/T)) :
    ∃ t ∈ Icc (0:ℝ) 1, d < |bridgeError f X (fun s => W s ω) t| := by
  obtain ⟨i,hi⟩ := h
  by_contra! h'
  apply hi.not_ge
  rw [bridge_window_eq hf hn ht hc hl hr X W u hu,abs_div,abs_of_pos ht]
  have h₁ := h' (u i) ⟨hl.trans (hu i).1,(hu i).2.trans hr⟩
  have h₂ := h' l ⟨hl,(hu i).1.trans ((hu i).2.trans hr)⟩
  rw [two_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂)) ht.le

end OracleCount.GridCone
