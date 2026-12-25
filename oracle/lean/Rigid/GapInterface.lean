module

public import Rigid.Interface
public import CountClt.PiecesCrit
public import CountClt.Splits

/-!
# The gap between the greatest and the least number of bins: statements of the parts

See `oracle/notes/gap-smooth.md`, section 4. The part on cuts is about the Poisson model only and
says nothing on uniqueness.
-/

open MeasureTheory Set Filter OracleCount OracleCount.CLT
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

/-- A positive Lipschitz density on [0,1] with finitely many critical points of finite order. It is
strictly monotone on each interval without a critical point inside. -/
structure Arcs (g : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < g x
  lip : ∃ S : ℝ, 0 < S ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |g y - g x| ≤ S*(y - x)
  mass : (∫ x in (0:ℝ)..1, g x) = 1
  crit : ∃ Z : Finset ℝ, (∀ z ∈ Z, ∃ α, CritAt g z α) ∧
    (∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt g κ Λ (off Z ϑ)) ∧
    ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ z ∈ Z, z ∉ Ioo a b) →
      StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b)

theorem Arcs.bumpy {g : ℝ → ℝ} (h : Arcs g) : Bumpy g :=
  ⟨h.pos, h.lip, h.mass, h.crit.imp fun _ h => ⟨h.1, h.2.1⟩⟩

/-- Neighbouring cuts between which all best histograms agree: they are close, `g` is strictly
monotone between them, and there are enough observations. -/
def Easy (g : ℝ → ℝ) (n : ℕ) (δ : ℝ) (w : Batch) (a b : ℝ) : Prop :=
  b ≤ a + δ ∧ (StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b)) ∧
    3/4 * (n * ∫ x in a..b, g x) ≤ AlmostSure.cnt w a b

open scoped Classical in
/-- The sum of the greatest counts between neighbours in a list of cuts that are not easy. -/
def hardCount (g : ℝ → ℝ) (n : ℕ) (δ : ℝ) (w : Batch) : List ℝ → ℝ
  | a :: b :: K => (if Easy g n δ w a b then 0 else winHi g n a b w) + hardCount g n δ w (b :: K)
  | _ => 0

/-- A list of places from 0 to 1. Every marked minimizer has a knot at each inner place, with the
count of the observations to its left. -/
structure CutList (g : ℝ → ℝ) (n : ℕ) (w : Batch) (K : List ℝ) : Prop where
  first : K.head? = some 0
  last : K.getLast? = some 1
  chain : K.IsChain (· < ·)
  cut : ∀ τ ∈ K, 0 < τ → τ < 1 → ∃ c d, 0 ≤ c ∧ d ≤ 1 ∧ Splits g n w c d τ

/-- **Part E.** In the Poisson model there are cuts such that the intervals that are not easy hold
few bins: their sum has all moments of the order `n^(1/2-e)`. -/
def FewHard : Prop := ∀ g : ℝ → ℝ, Continuous g → Arcs g → ∃ e : ℝ, 0 < e ∧
  ∀ δ : ℝ, 0 < δ → ∀ q : ℕ, 0 < q → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ Y : Batch → ℝ,
    Measurable Y ∧ (∀ w, 0 ≤ Y w) ∧
    Integrable (fun w => Y w ^ q) (poissonSample (densLaw g) n) ∧
    ∫ w, Y w ^ q ∂poissonSample (densLaw g) n ≤ (C * (n:ℝ)^(1/2 - e : ℝ))^q ∧
    (poissonSample (densLaw g) n).real
      {w | ¬ ∃ K, CutList g n w K ∧ hardCount g n δ w K ≤ Y w} ≤ ((n:ℝ)^q)⁻¹

/-- `f'` has finitely many zeros in [0,1], and all have finite order. -/
def FiniteOrder (f f' : ℝ → ℝ) : Prop := ∃ Z : Finset ℝ, (∀ z ∈ Z, ∃ α, CritAt f z α) ∧
  ∀ x ∈ Icc (0:ℝ) 1, f' x = 0 → x ∈ Z

/-- **The gap is small.** Let `f > 0` be twice continuously differentiable on [0,1], and let `f'`
have finitely many zeros, all of finite order. Then the greatest and the least number of bins of
the best histograms differ on average by at most `n^(1/2-ε)`. -/
def SmallGap : Prop := ∀ f f' f'' : ℝ → ℝ, Smooth2 f f' f'' → FiniteOrder f f' →
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    Integrable (fun X : Fin n → ℝ => (mMax f X : ℝ) - mMin f X) (FreeCuts.sampleLaw f n) ∧
    ∫ X, ((mMax f X : ℝ) - mMin f X) ∂FreeCuts.sampleLaw f n ≤ (n:ℝ)^(1/2 - ε : ℝ)

end Rigid
