module

public import HaarRisk.KnotCost
public import HaarRisk.KnotTree
import Mathlib.Tactic

/-! # Selection from a fixed tree

See oracle/notes/knot-stein.md, equations (1)–(3). The noise law here is the
finite Gaussian white-noise experiment in an orthonormal Haar basis. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot
open MeasureTheory ProbabilityTheory

namespace Menu
variable {ι : Type} [DecidableEq ι] (M : Menu ι)

def joins : Finset (Finset ι) :=
  (M.sets.powerset.erase ∅).image fun A => A.biUnion id

theorem mem_joins (U : Finset ι) :
    U ∈ M.joins ↔ ∃ A : Finset (Finset ι), A.Nonempty ∧ A ⊆ M.sets ∧ A.biUnion id = U := by
  simp [joins, Finset.mem_image, and_assoc]

theorem joins_ne : M.joins.Nonempty :=
  ⟨_, (M.mem_joins _).mpr ⟨M.sets, M.ne, le_rfl, rfl⟩⟩

variable [Fintype ι]

theorem join_oracle (base : ℝ) (pick : (ι → ℝ) → Finset ι)
    (hp : ∀ z, M.Wins z (pick z)) :
    M.joins.inf' M.joins_ne (M.fixed base) ≤ ∫ z, M.loss base z (pick z) ∂law ι :=
  M.oracle pick hp fun A hn hs => Finset.inf'_le _ ((M.mem_joins _).mpr ⟨A,hn,hs,rfl⟩)

theorem floor_oracle (base : ℝ) (T : SplitTree ι) (δ : ℝ)
    (h : ∀ S, S ∈ M.sets ↔ T.AllowsFloor δ S)
    (pick : (ι → ℝ) → Finset ι) (hp : ∀ z, M.Wins z (pick z)) :
    M.sets.inf' M.ne (M.fixed base) ≤ ∫ z, M.loss base z (pick z) ∂law ι :=
  M.closed_oracle base pick hp fun _ hn hs =>
    (h _).mpr (SplitTree.allowsFloor_biUnion hn fun S hS => (h S).mp (hs hS))

end Menu

theorem gaussian_square : (∫ z : ℝ, z^2 ∂gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa using hv

namespace Menu
variable {ι : Type} [Fintype ι] (M : Menu ι)

/-- Independent refitting has the fixed risk used in the refinement identity. -/
theorem fixed_expectation (base : ℝ) (S : Finset ι) :
    (∫ z, M.loss base z S ∂law ι) = M.fixed base S := by
  have hi (i : ι) (_ : i ∈ S) : Integrable (fun z => z i ^ 2 - M.μ i ^ 2) (law ι) :=
    (coordinate_int i).sub (integrable_const (M.μ i ^ 2))
  unfold loss fixed
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi, integral_const, probReal_univ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have h : (∫ z : ι → ℝ, z i ^ 2 ∂law ι) = 1 := by
    change (∫ z, Function.eval i z ^ 2 ∂law ι) = 1
    rw [← integral_map he.measurable.aemeasurable (f := fun x : ℝ => x^2) (by fun_prop),
      he.map_eq, gaussian_square]
  change (∫ z, z i^2 - M.μ i^2 ∂law ι) = _
  rw [integral_sub (coordinate_int i) (integrable_const _), h, integral_const, probReal_univ, one_smul]

end Menu

namespace SplitTree
variable {ι : Type} [DecidableEq ι] (T : SplitTree ι)

/-- Total signal energy less projected energy, plus fitted noise energy.
The signal has root coefficient c and contrast vector μ. -/
def binLoss (total c : ℝ) (μ : ι → ℝ) (S : Finset ι) (x : ι → ℝ) (z : ℝ) : ℝ :=
  total - T.byBin (fun _ y => y^2) μ S c + T.byBin (fun _ y => y^2) x S z

def binCost (total c : ℝ) (μ : ι → ℝ) (S : Finset ι) : ℝ :=
  total - T.byBin (fun _ y => y^2) μ S c + T.byBin (fun _ _ => 1) μ S c

private theorem integrate_root (a : ℝ) :
    (∫ z : ℝ, a + z^2 ∂gaussianReal 0 1) = a + 1 := by
  rw [integral_add (integrable_const _) (integrable_of_integral_eq_one gaussian_square),
    gaussian_square, integral_const, probReal_univ, one_smul]

variable {T} {ν : ι → ℝ} {M : Menu ι} {S : Finset ι}

theorem cost_eq (hv : T.Valid ν) (hs : T.Allows S) (total c : ℝ) (M : Menu ι) :
    T.binCost total c M.μ S = M.fixed (total - c^2 + 1) S := by
  rw [binCost, energy hv hs, bin_count hv hs, Menu.fixed, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem loss_eq (hv : T.Valid ν) (hs : T.Allows S) (total c : ℝ) (M : Menu ι)
    (x : ι → ℝ) : (∫ z, T.binLoss total c M.μ S x z ∂gaussianReal 0 1) =
      M.loss (total - c^2 + 1) x S := by
  have he (z : ℝ) : T.binLoss total c M.μ S x z = M.loss (total - c^2) x S + z^2 := by
    rw [binLoss, energy hv hs, energy hv hs, Menu.loss, Finset.sum_sub_distrib]
    ring
  simp_rw [he, integrate_root]
  unfold Menu.loss
  ring

variable [Fintype ι]

/-- Equation (1) in bin energies. The auxiliary vector ν encodes the
widths of the tree. The signal coefficients M.μ are arbitrary. -/
theorem tree_oracle (hv : T.Valid ν) (hm : ∀ S ∈ M.sets, T.Allows S)
    (total c : ℝ) (pick : (ι → ℝ) → Finset ι) (hp : ∀ x, M.Wins x (pick x)) :
    M.joins.inf' M.joins_ne (T.binCost total c M.μ) ≤
      ∫ x, ∫ z, T.binLoss total c M.μ (pick x) x z ∂gaussianReal 0 1 ∂law ι := by
  simp_rw [fun x => loss_eq hv (hm _ (hp x).1) total c M x]
  apply M.oracle pick hp
  intro A hn hs
  have ha : T.Allows (A.biUnion id) := allows_biUnion fun S hS => hm S (hs hS)
  rw [← cost_eq hv ha]
  exact Finset.inf'_le _ ((M.mem_joins _).mpr ⟨A,hn,hs,rfl⟩)

omit [Fintype ι] in
theorem line_expectation (hv : T.Valid M.μ) (hs : T.Allows S) (x : ι → ℝ) :
    (∫ z, T.byBin (fun w y => w^3/12 + y^2) x S z ∂gaussianReal 0 1) =
      M.loss (T.width^3/12+1) x S := by
  simp_rw [line_loss hv hs]
  have hi := integrable_of_integral_eq_one gaussian_square
  rw [integral_add ((integrable_const _).fun_add hi) (integrable_const _),
    integrate_root, integral_const, probReal_univ, one_smul]
  rfl

/-- Equation (3) for actual bin lengths and fitted noise, including the
global constant. Width cost is evaluated on the winning pruning. -/
theorem tree_cubic {d : ℝ} (hv : T.Valid M.μ) (hm : ∀ S ∈ M.sets, T.Allows S)
    (hd : 0 < d) (hd3 : d^3 = 6)
    (pick : (ι → ℝ) → Finset ι) (hp : ∀ x, M.Wins x (pick x)) :
    let w := (∫ x, T.widthCost d (pick x) ∂law ι) / T.width
    w * min w 1 ^ 2 / 4096 ≤
      (∫ x, ∫ z, T.byBin (fun l y => l^3/12 + y^2) x (pick x) z
        ∂gaussianReal 0 1 ∂law ι) / T.width - 3/(2*d) := by
  let base := T.width^3/12 + 1
  let target := 3/(2*d)*T.width
  have h (A : Finset (Finset ι)) (_ : A.Nonempty) (hs : A ⊆ M.sets) :
      target ≤ M.fixed base (A.biUnion id) :=
    line_lower hv (allows_biUnion fun S hS => hm S (hs hS)) hd hd3
  have hn (S : Finset ι) (hs : S ∈ M.sets) : (S.card : ℝ) ≤ M.fixed base S := by
    rw [Menu.fixed, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold base
    linarith [bias_nonneg hv (hm S hs)]
  have ht : target ≤ T.width := mul_le_of_le_one_left hv.width_pos.le (rate_le_one hd hd3)
  have he (x : ι → ℝ) : T.widthCost d (pick x) = M.fixed base (pick x) - target :=
    widthCost_eq hv (hm _ (hp x).1) hd hd3
  have hr : target / T.width = 3/(2*d) := mul_div_cancel_right₀ _ hv.width_pos.ne'
  have hi := M.cubic pick hp h hn hv.width_pos ht
  dsimp only at hi ⊢
  rw [hr] at hi
  simp_rw [he, line_expectation hv (hm _ (hp _).1)]
  rw [integral_sub (M.fixed_int base pick hp) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  exact hi

end SplitTree
end OracleCount.Knot
