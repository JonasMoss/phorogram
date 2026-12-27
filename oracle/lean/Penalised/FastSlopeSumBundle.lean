module
public import Penalised.FastSlopeSumPatch
import Mathlib.Tactic

/-! Joint empirical score comparison on all tiles. The competitors may use the whole coupling, and the only random variable integrated is a single sum. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumBundle
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}

def admissible (G : Finset ℝ) (f : ℝ → ℝ) (α γ h L p v : ℝ) (D : ℝ → Bins) :=
  ∀ x ∈ G, Regular f α γ h L p v x (D x)

def legal (G : Finset ℝ) (w h L : ℝ) (D : ℝ → Bins) :=
  ∀ x ∈ G, Feasible w x (x+tileWidth h L) (D x)

def total (G : Finset ℝ) (f : ℝ → ℝ) (α γ h L p v : ℝ) (Y : Fin n → ℝ) (D : ℝ → Bins) :=
  ∑ x ∈ G, scoreAt α γ f h L p v Y (D x)

def Exchange (G : Finset ℝ) (f : ℝ → ℝ) (α γ w h L p v : ℝ) (Y : Fin n → ℝ) (z : ℝ) :=
  ∃ C, legal G w h L C ∧ admissible G f α γ h L p 0 C ∧
    ∀ D, admissible G f α γ h L p v D →
      total G f α γ h L p v Y D ≤ total G f α γ h L p 0 Y C + z

theorem combine {z : ℝ → ℝ} (hp : ∀ x ∈ G, LocalBound f α γ w h L p v x Y (z x)) :
    Exchange G f α γ w h L p v Y (∑ x ∈ G, z x) := by
  unfold LocalBound at hp
  choose! C hC hc hu using hp
  refine ⟨C,hC,hc,fun D hD => ?_⟩
  unfold total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x hx => hu x hx _ (hD x hx)

def Bundle (μ : Measure Ω) (E : Set Ω) (X : Ω → Fin n → ℝ) (S : Bins)
    (G : Finset ℝ) (f : ℝ → ℝ) (α γ w h L p v : ℝ) :=
  Tiling G S (tileWidth h L) ∧
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω ∈ E, 0 ≤ Z ω) ∧
      (∀ᵐ ω ∂μ, ω ∉ E → Exchange G f α γ w h L p v (X ω) (Z ω)) ∧
      (∫ ω, Z ω ∂μ) + totalInc poolCurve f α γ L p v S ≤ SlopeSumBudget.budget S h L

theorem collect (ht : Tiling G S (tileWidth h L))
    (hq : totalInc poolCurve f α γ L p v S ≤
      (∑ x ∈ G, tileWidth h L * tiltDensity f α γ L p v x) + SlopeSumTiling.remainder S h L)
    (hp : ∀ x ∈ G, Estimate μ E X f α γ w h L p v x) :
    Bundle μ E X S G f α γ w h L p v := by
  unfold Estimate at hp
  choose! R hi hz ha hm using hp
  refine ⟨ht,fun ω => ∑ x ∈ G, R x ω,integrable_finsetSum G hi,
    fun ω he => Finset.sum_nonneg fun x hx => hz x hx ω he,?_,?_⟩
  · filter_upwards [(eventually_all_finset G).mpr ha] with ω hω hout
    exact combine fun x hx => hω x hx hout
  rw [integral_finsetSum G hi]
  have hsum := Finset.sum_le_sum hm
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at hsum
  have hu := mul_le_mul_of_nonneg_right ht.size (div_nonneg fee_pos.le (sq_nonneg L))
  unfold SlopeSumBudget.budget
  linarith only [hu,hsum,hq]

end OracleCount.Penalised.Extreme.Fast.SlopeSumBundle
