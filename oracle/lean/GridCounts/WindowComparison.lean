module
public import GridCounts.WindowEstimate
public import GridCounts.WindowSumMoment
import Mathlib.Tactic

/-! # The sample window comparison

For oracle/notes/ratio-one-general.md, §3, Corollary 3. The two inputs
from Lemma 2 are a bound on each window's cell RMS and a bound on the
knots outside the windows. The pathwise comparison is simultaneous on
the event where the targets and fits are eligible and the latter bound
holds. No conditioning on this event is needed for the mean estimate.
-/

open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Grid ends L,U inside the reference interval A,B of Lemma 1. -/
structure SampleWindow (n : ℕ) (T G a δ R : ℝ) (f : ℝ → ℝ) where
  A : ℝ
  B : ℝ
  L : ℝ
  U : ℝ
  σ : ℝ
  lower : 0 ≤ A
  left : A ≤ L
  right : U ≤ B
  upper : B ≤ 1
  buffer : T*(B-A) ≤ 2*(Real.log n)^2
  steep : δ ≤ |σ|
  slope : PhysicalSlope A B σ f
  start : L ∈ latticeSites a (1/G)
  stop : U ∈ latticeSites a (1/G)
  ordered : L < U
  width : 2*R ≤ T*(U-L)

variable {n k : ℕ} {T G a δ R β₀ C c : ℝ} {f : ℝ → ℝ}
  {P : Measure ℝ} [IsProbabilityMeasure P]

def SampleWindow.cells (v : SampleWindow n T G a δ R f) := ⌈T*(v.U-v.L)⌉₊

def SampleWindow.counts (v : SampleWindow n T G a δ R f) (z : Fin n → ℝ)
    (q : ℝ → ℝ) (β : ℝ) :=
  optimalCounts (latticeSites a (1/G)) (windowFee z T G q β) v.L v.U

/-- Pointwise conclusion on every eligible fit. The uncovered part
of the count is allowed to depend on the observations. -/
def WindowComparison (W : Fin k → SampleWindow n T G a δ R f)
    (β₀ : ℝ) (b err : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ z q β x j, BestPath (latticeSites a (1/G)) (windowFee z T G q β) x j →
    (∀ i, let v := W i
      WindowFit z T G β₀ a v.A v.B v.L v.U v.σ q β x j) →
    ((x '' Iic j \ ⋃ i, Icc (W i).L (W i).U).ncard : ℝ) ≤ b z →
    (∑ i, (↑(sInf ((W i).counts z q β)) : ℝ)) - err z ≤ j ∧
      (j : ℝ) ≤ (∑ i, (↑(sSup ((W i).counts z q β)) : ℝ)) + err z

/-- Sum both inequalities with J = T λ^(1/5). All the windows, their
locations, the size of the family and R may vary with n. -/
theorem SampleRate.windows {T G : ℕ → ℝ} (h : SampleRate P f δ C c)
    (hc : 0 < c) (hr : SampleRegime T G) (hβ : 0 ≤ β₀) :
    ∀ᶠ n in atTop, ∀ {k : ℕ} {a R H D : ℝ} (W : Fin k → SampleWindow n (T n) (G n) a δ R f)
      (b : (Fin n → ℝ) → ℝ),
      0 < R → 0 ≤ H → (∀ i j, i < j → (W i).U ≤ (W j).L) →
      (∀ z, 0 ≤ b z) → Integrable b (iidLaw P n) → (∫ z, b z ∂iidLaw P n) ≤ D →
      let Q := (G n/T n)^((1:ℝ)/5)
      (∀ i, let v := W i
        windowRMS P n v.cells (T n) (G n) β₀ a v.A v.B v.L v.U v.σ ≤ H * Q) →
      ∃ err, WindowComparison W β₀ b err ∧ Integrable err (iidLaw P n) ∧
        (∫ z, |err z| ∂iidLaw P n) ≤
          (windowConstant (max 1 (2*C)) c 4 * H + 1)/(2*R) * (T n * Q) + D := by
  filter_upwards [h.window hc hr hβ,hr.root,hr.fine.eventually_ge_atTop 1] with n hm ht hf
  intro k a R H D W b hR hH hsep hb hint hD Q hQ
  let e (i : Fin k) := let v := W i
    sampleBoundary n v.cells (T n) (G n) β₀ a v.A v.B v.L v.U v.σ
  have he (i : Fin k) := by
    let v := W i
    have hl : (v.cells:ℝ)-1 < T n*(v.U-v.L) :=
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (mul_nonneg ht.le
        (sub_nonneg.mpr v.ordered.le)))
    exact hm v.lower v.left v.right v.upper v.buffer v.steep v.slope
      v.start v.stop v.ordered hl (Nat.le_ceil _)
  have hq : 1 ≤ Q := Real.one_le_rpow hf (by norm_num)
  have hC := windowConstant_nonneg (max 1 (2*C)) c 4
  have hmean (i : Fin k) : (∫ z, e i z ∂iidLaw P n) ≤ windowConstant (max 1 (2*C)) c 4 * H * Q := by
    rw [mul_assoc]
    exact (he i).2.2.trans (mul_le_mul_of_nonneg_left (hQ i) hC)
  refine ⟨fun z => windowError (fun i => e i z) (b z),?_,
    windowError_scaled ht hR (mul_nonneg hC hH) hq hsep
      (fun i => (W i).lower.trans (W i).left) (fun i => (W i).right.trans (W i).upper)
      (fun i => (W i).width) (fun _ _ => sampleBoundary_nonneg _) hb
      (fun i => (he i).2.1) hint hmean hD⟩
  intro z q β x j hx hfit hrest
  exact hx.window_sum hsep (fun i => (he i).1 z q β x j (hfit i)) hrest

end OracleCount.GridCone
