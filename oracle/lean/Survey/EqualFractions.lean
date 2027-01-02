import Survey.Lists
import CountGap.Upper

/-! # What a choice of cuts is worth

Open problem 5 of oracle/survey.md. A tree may cut each bin only at q equally spaced fractions of its width, and the best
tree for the sample is taken, with f known.

* `equal_cuts`: the excess of its constant over C is at least of order q^(-2) and at most of order q^(-1/2), up to
  logarithms. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.HaarRisk OracleCount.CountGap
variable {n : ℕ} {f : ℝ → ℝ} {l r : ℝ} {B : Bins}

/-- B comes from a tree that starts with the bin [l,r) and cuts bins at the fractions in F of their width. -/
inductive FromTree (F : Set ℝ) : ℝ → ℝ → Bins → Prop
  | stop (l r : ℝ) : FromTree F l r {(l, r)}
  | cut {l r p : ℝ} {A B : Bins} (hp : p ∈ F) (hA : FromTree F l (l + p * (r - l)) A)
      (hB : FromTree F (l + p * (r - l)) r B) : FromTree F l r (A ∪ B)

/-- The partitions of [0,1) from trees with cuts at the fractions j/(q+1), where j = 1, …, q. -/
def equalCuts (q : ℕ) : Set Bins := {B | FromTree {p | ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧ p = j / (q + 1)} 0 1 B}

/-! ## The definitions of the library -/

theorem fromTree_iff {S : Finset ℝ} (hS : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) (h : l < r) :
    FromTree S l r B ↔ ∃ T : Tree, T.Valid 0 l r ∧ T.Allowed (fractionCuts S) l r ∧ T.bins l r = B := by
  constructor
  · intro hB
    induction hB with
    | stop l r => exact ⟨.leaf, h, trivial, rfl⟩
    | @cut l r p A B hp _ _ ih1 ih2 =>
      obtain ⟨h1, h2⟩ := hS p hp
      have h3 : l < l + p * (r - l) := by nlinarith
      have h4 : l + p * (r - l) < r := by nlinarith
      obtain ⟨T, a1, a2, rfl⟩ := ih1 h3
      obtain ⟨U, b1, b2, rfl⟩ := ih2 h4
      refine ⟨.split (l + p * (r - l)) T U, ?_, ?_, rfl⟩
      · rw [Tree.Valid]; exact ⟨h3, h4, by linarith, by linarith, a1, b1⟩
      · rw [Tree.Allowed]; exact ⟨Finset.mem_image_of_mem _ hp, a2, b2⟩
  · rintro ⟨T, h1, h2, rfl⟩
    induction T generalizing l r with
    | leaf => exact .stop l r
    | split t T U ih1 ih2 =>
      rw [Tree.Valid] at h1
      rw [Tree.Allowed] at h2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2.1
      exact .cut hp (ih1 h1.1 h1.2.2.2.2.1 h2.2.1) (ih2 h1.2.1 h1.2.2.2.2.2 h2.2.2)

theorem equalCuts_eq (q : ℕ) : equalCuts q = {B | FromTree (equalFractions q) 0 1 B} := by
  have : {p : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧ p = j / (q + 1)} = equalFractions q := by
    ext p
    simp only [equalFractions, Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc, mem_ofPred_eq, and_assoc,
      eq_comm (a := p)]
  rw [equalCuts, this]

theorem equalCuts_best (hf : Density f) {q : ℕ} (X : Sample n) :
    (n:ℝ)^(2/3:ℝ) * best (equalCuts q) f X = dictLoss f X (fractionCuts (equalFractions q)) 0 := by
  have hS := equalFractions_mem (q := q)
  rw [← widthScale_sq, best, Real.mul_iInf_of_nonneg (sq_nonneg _), dictLoss, equalCuts_eq]
  let φ : {T : Tree // T.Valid 0 0 1 ∧ T.Allowed (fractionCuts (equalFractions q)) 0 1} →
      {B | FromTree (equalFractions q) 0 1 B} := fun T =>
    ⟨T.1.bins 0 1, (fromTree_iff hS one_pos).mpr ⟨T.1, T.2.1, T.2.2, rfl⟩⟩
  have hφ : Function.Surjective φ := fun ⟨B, hB⟩ => by
    obtain ⟨T, h1, h2, h3⟩ := (fromTree_iff hS one_pos).mp hB
    exact ⟨⟨T, h1, h2⟩, Subtype.ext h3⟩
  rw [← hφ.iInf_comp]
  refine iInf_congr fun T => ?_
  rw [lossOf_hist hf (isPartition_iff.mpr T.2.1.bins_free)]

/-- **What a choice of cuts is worth.** Let trees cut each bin only at the fractions j/(q+1) of its width, and take the
best tree for the sample, with f known. Its risk has a constant L for every density in H¹, as the oracle has the
constant C. The excess of L is at least a/q², and at most A (log q)⁵/√q. -/
theorem equal_cuts : ∃ a > 0, ∃ A > 0, ∀ q : ℕ, 3 ≤ q → ∃ L : ℝ,
    C + a / q^2 ≤ L ∧ L ≤ C + A * Real.log q^5 / √q ∧
    ∀ f, Density f → HasRisk f (fun _ => best (equalCuts q) f) (L * J f) := by
  obtain ⟨a, A, ha, hA, h⟩ := equal_price
  refine ⟨a, ha, A, hA, fun q hq => ?_⟩
  obtain ⟨L, h1, h2, h3⟩ := h q hq
  refine ⟨L, h1, h2, fun f hf => ⟨?_, ?_⟩⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ)^(2/3:ℝ) ≠ 0 := by positivity
    have := (dictLoss_integrable hf.h1 (fractionCuts (equalFractions q)) 0 hn).const_mul ((n:ℝ)^(2/3:ℝ))⁻¹
    rw [samples_eq]
    refine this.congr (.of_forall fun X => ?_)
    beta_reduce
    rw [← equalCuts_best hf, inv_mul_cancel_left₀ hn']
  · refine (h3 f hf.h1).2.congr fun n => ?_
    rw [empiricalRisk, samples_eq, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun X => (equalCuts_best hf X).symm)

end Survey
