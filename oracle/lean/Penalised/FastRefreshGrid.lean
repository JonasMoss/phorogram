module
public import Penalised.FastRefreshTies
public import Penalised.FastRefreshPlan
import Mathlib.Tactic

/-! Turn a redraw plan and pathwise cut tests into a quantitative bound on the finite Gaussian count derivative. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshGrid
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian RefreshFrame RefreshPilot RefreshSum RefreshPlan RefreshTies PressureGrid
open scoped Classical

variable {m : ℕ} {κ : Type}
variable (A : Grid m) (R : Rotation m) (P : Plan m κ) (L : κ → Limits m) (t : ℝ)

def inputs (x : Draw m) := t • (frame (original m) R).input x
def redraw (k : κ) := moved (shuffle (P.pilot k))

def HalfWidth (A : Grid m) : Prop :=
  ∀ D ∈ A.menu, (∀ e ∈ D, 1/2 ≤ e.2-e.1) ∧
    (∑ e ∈ D, (e.2-e.1)) ≤ m*A.step

theorem rate_bound (ha : HalfWidth A) (z : Vec m) : |PressureGrid.rate A z| ≤ 2 := by
  have h₁ := A.pos
  have h₂ := A.size
  obtain ⟨h,h'⟩ := ha _ ((winner A).mem z)
  have hi := (Finset.sum_le_sum h).trans h'
  rw [Finset.sum_const,nsmul_eq_mul] at hi
  unfold PressureGrid.rate
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith

/-- Both cut and count tests are deterministic. The miss event can be the
whole space for a coarse redraw, or empty for a discarded innovation. -/
structure Tests (k : κ) (U : Draw m → Set ℝ) : Prop where
  bad : MeasurableSet (L k).bad
  miss : MeasurableSet (L k).miss
  shift : ∀ x ∈ active (mask P k), x ∉ (L k).bad → redraw P k x ∉ (L k).bad →
    |PressureGrid.rate A (inputs R t x) - PressureGrid.rate A (inputs R t (redraw P k x))| ≤
      (L k).cap
  support : ∀ x ∈ active (mask P k), U (redraw P k x) = U x ∧
    ∀ r ∉ U x, path A (inputs R t x) r = path A (inputs R t (redraw P k x)) r
  cuts : ∀ x, x ∉ (L k).bad → x ∉ (L k).miss →
    Avoids (U x) (select A (inputs R t x))

theorem valid {k : κ} {U : Draw m → Set ℝ} (h : Tests A R P L t k U) :
    ValidFor (batch P L k)
      (observed (frame (original m) R) (PressureGrid.rate A) t) (frame (original m) R).live := by
  refine ⟨erased P L R k,h.bad,h.miss,h.shift,?_⟩
  intro x hx hb hb' hm hm'
  obtain ⟨he,hp⟩ := h.support x hx
  have hy := h.cuts (redraw P k x) hb' hm'
  rw [he] at hy
  exact RefreshTies.unchanged A hp (h.cuts _ hb hm) hy

variable [Fintype κ]

def rare := (m:ℝ) * ∑ k, (joint (Axis m)).real (L k).bad
def prediction :=
  (∑ k, (L k).cap^2) *
  ∑ k, (joint (Axis m)).real (L k).miss *
    ∫ x, ((assigned P k x).card:ℝ) ∂joint (Axis m)

theorem bound (ha : HalfWidth A)
    (h : ∀ k, ∃ U, Tests A R P L t k U) :
    PressureScore.corr (PressureGrid.rate A) t ^ 2 ≤ 8 * (16 * rare L + prediction P L) := by
  have hi := square_bound (G := batch P L) (t := t) (frame (original m) R) (statistic A)
    (rate_bound A ha) (RefreshPlan.split P L R) (fun k => (h k).elim fun _ hk => valid A R P L t hk)
  have hc : (frame (original m) R).live.card = m := by simp [frame]
  rw [hc] at hi
  unfold exposure at hi
  simp_rw [weight_eq] at hi
  unfold massBad caps batch at hi
  unfold rare prediction
  dsimp only at hi
  linarith only [hi]

end OracleCount.Penalised.Extreme.Fast.RefreshGrid
