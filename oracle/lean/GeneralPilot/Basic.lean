module

public import H1Counts.Public

/-! # General pilots on [0,1]: shared definitions

A pilot is a function computed from the sample. A histogram is then fitted to the pilot, with
the empirical masses of the same sample. See `oracle/notes/general-pilots.md` for the
mathematics and `oracle/notes/general-pilots-lean.md` for the plan.

* `PilotNear g X B τ`: the partition B is within τ of the best histogram for g.
* `PilotRisk f q`: condition (R), n^{2/3} E‖q_n - f‖² → 0.
* `SlopeClose f g`: condition (D) on the slopes of the pilot.
* `hat`, `hatSum`, `nodal`: continuous linear splines on J equal intervals.
* `linPilot`, `GoodKernel`, `cvScore`: linear estimates and their cross-validation score. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

/-- Lebesgue measure on (0,1]. -/
def unitVol : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

/-- Squared L²[0,1] distance. -/
def sqDist (g f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (g x - f x) ^ 2

/-- The law of a sample of size n from the density f. -/
abbrev sampleLaw (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) := iidLaw (densLaw f) n

/-- B is a finite partition of [0,1] whose histogram is within τ of the best fit to g. -/
def PilotNear {n : ℕ} (g : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (τ : ℝ) : Prop :=
  FreePartition B ∧ ∀ C, FreePartition C → histLoss g X B ≤ histLoss g X C + τ

/-- The smallest loss at this sample, over all finite partitions of [0,1]. -/
def oracleLoss {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  ⨅ C : {C : Bins // FreePartition C}, histLoss f X C.val

/-- A pilot at sample size n: jointly measurable, and in L²[0,1] for every sample. -/
structure L2Pilot {n : ℕ} (q : (Fin n → ℝ) → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry q)
  memLp : ∀ X, MemLp (q X) 2 unitVol

/-- **Condition (R).** The pilot beats the rate of the histogram. Meant for f in L²[0,1], as every
`H1Density` is. For other f the squared distance can be a junk 0. -/
structure PilotRisk (f : ℝ → ℝ) (q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop where
  l2 : ∀ n, L2Pilot (q n)
  int : ∀ᶠ n in atTop, Integrable (fun X => sqDist (q n X) f) (sampleLaw f n)
  lim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, sqDist (q n X) f ∂sampleLaw f n) atTop (𝓝 0)

/-- **Condition (D).** The slope error has a deterministic part r, small in L¹, and a random
part ν with a measurable bound W for its supremum over windows of radius n^{-1/3}. The integral
of min(1, W) is small in probability. -/
structure SlopeBounds (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (r : ℕ → ℝ → ℝ)
    (ν W : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop where
  ac : ∀ n X, AbsolutelyContinuousOnInterval (g n X) 0 1
  r_nonneg : ∀ n x, 0 ≤ r n x
  r_int : ∀ n, IntervalIntegrable (r n) volume 0 1
  r_lim : Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x) atTop (𝓝 0)
  ν_nonneg : ∀ n X x, 0 ≤ ν n X x
  bound : ∀ᶠ n in atTop, ∀ X, ∀ᵐ x ∂unitVol, |deriv (g n X) x - deriv f x| ≤ r n x + ν n X x
  W_nonneg : ∀ n X x, 0 ≤ W n X x
  W_meas : ∀ n, Measurable (Function.uncurry (W n))
  window : ∀ᶠ n : ℕ in atTop, ∀ X, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    |y - x| ≤ (n:ℝ)^(-(1/3):ℝ) → ν n X y ≤ W n X x
  small : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (sampleLaw f n).real
    {X | ε ≤ ∫ x in (0:ℝ)..1, min 1 (W n X x)}) atTop (𝓝 0)

def SlopeClose (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∃ r ν W, SlopeBounds f g r ν W

/-! ### Continuous linear splines on J equal intervals -/

/-- The hat function at the node i/J. -/
def hat (J i : ℕ) (x : ℝ) : ℝ := max 0 (1 - |J * x - i|)

/-- The continuous linear spline with value c i at the node i/J, for i = 0, …, J. -/
def hatSum (J : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range (J+1), c i * hat J i x

/-- Interpolation of f at the nodes. -/
def nodal (J : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := hatSum J fun i => f (i / J)

theorem hat_nonneg (J i : ℕ) (x : ℝ) : 0 ≤ hat J i x := le_max_left _ _

@[fun_prop]
theorem hat_cont (J i : ℕ) : Continuous (hat J i) := by unfold hat; fun_prop

@[fun_prop]
theorem hatSum_cont (J : ℕ) (c : ℕ → ℝ) : Continuous (hatSum J c) := by unfold hatSum; fun_prop

/-- On the cell [i/J,(i+1)/J] the spline is affine. -/
theorem hatSum_cell {J i : ℕ} (hi : i < J) (c : ℕ → ℝ) {x : ℝ}
    (h1 : (i:ℝ) ≤ J * x) (h2 : J * x ≤ (i:ℝ) + 1) :
    hatSum J c x = c i + (c (i+1) - c i) * (J * x - i) := by
  have hz : ∀ k ∈ Finset.range (J+1), k ∉ ({i, i+1} : Finset ℕ) → c k * hat J k x = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have : 1 ≤ |J * x - (k:ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hk.1 with h | h
      · have : (k:ℝ) + 1 ≤ i := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
      · have : (i:ℝ) + 2 ≤ k := by exact_mod_cast (show i + 2 ≤ k by omega)
        exact le_trans (by linarith) (neg_le_abs _)
    rw [hat, max_eq_left (by linarith), mul_zero]
  have hs : ({i, i+1} : Finset ℕ) ⊆ Finset.range (J+1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact Finset.mem_range.mpr (by omega)
  rw [hatSum, ← Finset.sum_subset hs hz, Finset.sum_pair (by omega)]
  have e1 : hat J i x = 1 - (J * x - i) := by
    rw [hat, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  have e2 : hat J (i+1) x = J * x - i := by
    rw [hat, abs_of_nonpos (by push_cast; linarith), max_eq_right (by push_cast; linarith)]
    push_cast; ring
  rw [e1, e2]; ring

/-! ### Linear estimates from a kernel -/

/-- The linear estimate n⁻¹ ∑ᵢ K(x, Xᵢ). -/
def linPilot {n : ℕ} (K : ℝ → ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ := (∑ i, K x (X i)) / n

/-- The operator u ↦ ∫₀¹ K(·,t) u(t) dt. -/
def kerOp (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..1, K x t * u t

/-- K acts on L²[0,1] with squared norm at most A, as does its transpose, and every column has
squared norm at most D. -/
structure GoodKernel (A D : ℝ) (K : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry K)
  op : ∀ u : ℝ → ℝ, MemLp u 2 unitVol →
    (∫ x in (0:ℝ)..1, kerOp K u x ^ 2) ≤ A * ∫ x in (0:ℝ)..1, u x ^ 2
  adj : ∀ u : ℝ → ℝ, MemLp u 2 unitVol →
    (∫ x in (0:ℝ)..1, kerOp (fun s t => K t s) u x ^ 2) ≤ A * ∫ x in (0:ℝ)..1, u x ^ 2
  col_memLp : ∀ t ∈ Ioc (0:ℝ) 1, MemLp (fun x => K x t) 2 unitVol
  col : ∀ t ∈ Ioc (0:ℝ) 1, (∫ x in (0:ℝ)..1, K x t ^ 2) ≤ D

/-- The leave-one-out least squares score of the estimate with kernel K. -/
def cvScore {n : ℕ} (K : ℝ → ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, linPilot K X x ^ 2) -
    2 / ((n:ℝ) * (n - 1)) * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, K (X p.1) (X p.2)

/-! ### Elementary facts -/

theorem sqDist_nonneg (g f : ℝ → ℝ) : 0 ≤ sqDist g f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem sqDist_eq (g f : ℝ → ℝ) : sqDist g f = ∫ x, (g x - f x) ^ 2 ∂unitVol :=
  intervalIntegral.integral_of_le zero_le_one

theorem oracleLoss_bdd {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) :
    BddBelow (range fun C : {C : Bins // FreePartition C} => histLoss f X C.val) :=
  ⟨0, by rintro _ ⟨C, rfl⟩; exact histLoss_nonneg f X _⟩

theorem oracleLoss_le {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) {B : Bins} (hB : FreePartition B) :
    oracleLoss f X ≤ histLoss f X B := ciInf_le (oracleLoss_bdd f X) ⟨B, hB⟩

theorem oracleLoss_nonneg {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ oracleLoss f X :=
  Real.iInf_nonneg fun _ => histLoss_nonneg f X _

theorem oracleLoss_ext {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) :
    oracleLoss (ext f) X = oracleLoss f X := by
  refine congrArg iInf (funext fun C => intervalIntegral.integral_congr fun x hx => ?_)
  rw [uIcc_of_le zero_le_one] at hx
  simp only [ext_eq hx]

/-- For a density in H¹ the oracle loss is the infimum used for the counts. -/
theorem oracleLoss_eq {n : ℕ} {f : ℝ → ℝ} (h : H1Density f) (X : Fin n → ℝ) :
    oracleLoss f X = infLoss (ext f) X := by
  rw [← oracleLoss_ext]
  exact congrArg iInf (funext fun C => C.property.histLoss_cont X h.dens.cont)

end OracleCount.GeneralPilot
