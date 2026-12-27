module

public import HaarRisk.KnotTree
public import HaarRisk.KnotSlice
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Uniformity over trees in oracle/notes/knot-stein.md. Summing a
geometric weight over prunings avoids counting shapes at each size. -/
noncomputable section
@[expose] public section
namespace OracleCount.Knot
open Finset Real MeasureTheory ProbabilityTheory

variable {ι : Type} [DecidableEq ι]

namespace SplitTree

def prunings : SplitTree ι → Finset (Finset ι)
  | .leaf _ => {∅}
  | .fork i l r => insert ∅ ((l.prunings ×ˢ r.prunings).image fun p => insert i (p.1 ∪ p.2))

theorem mem_prunings {T : SplitTree ι} {S : Finset ι} : S ∈ T.prunings ↔ T.Allows S := by
  induction T generalizing S with
  | leaf =>
    simp only [prunings, mem_singleton]
    exact ⟨by rintro rfl; exact .stop _, by intro h; cases h; rfl⟩
  | fork i l r ih jh =>
    simp only [prunings, mem_insert, mem_image, Prod.exists, mem_product, ih, jh]
    constructor
    · rintro (rfl|⟨A,B,⟨ha,hb⟩,rfl⟩)
      · exact .stop _
      · exact .split ha hb
    intro h
    cases h with
    | stop => exact Or.inl rfl
    | split ha hb => exact Or.inr ⟨_,_,⟨ha,hb⟩,rfl⟩

theorem mass {T : SplitTree ι} {μ : ι → ℝ} (hv : T.Valid μ) :
    ∑ S ∈ T.prunings, (1/4 : ℝ)^S.card ≤ 2 := by
  induction hv with
  | leaf => norm_num [prunings]
  | @fork i l r hl hr hi hd _ ih jh =>
    let f := fun p : Finset ι × Finset ι => insert i (p.1 ∪ p.2)
    let w := fun S : Finset ι => (1/4 : ℝ)^S.card
    have he : ∅ ∉ (l.prunings ×ˢ r.prunings).image f := by simp [f]
    have h (A : Finset ι) (ha : A ∈ l.prunings) (B : Finset ι) (hb : B ∈ r.prunings) :
        w (f (A,B)) = (1/4) * w A * w B := by
      have a := (mem_prunings.mp ha).subset
      have b := (mem_prunings.mp hb).subset
      have hii : i ∉ A ∪ B := fun e => hi (union_subset_union a b e)
      simp only [w, f, card_insert_of_notMem hii, card_union_of_disjoint (hd.mono a b),
        pow_succ, pow_add]
      ring
    rw [prunings, sum_insert he]
    change w ∅ + ∑ S ∈ (l.prunings ×ˢ r.prunings).image f, w S ≤ _
    have hw : w ∅ = 1 := by simp [w]
    rw [hw]
    refine le_trans (add_le_add le_rfl (sum_image_le_of_nonneg (by intros; unfold w; positivity))) ?_
    rw [sum_product]
    have eq : (∑ A ∈ l.prunings, ∑ B ∈ r.prunings, w (f (A,B))) =
        1/4 * (∑ A ∈ l.prunings, w A) * (∑ B ∈ r.prunings, w B) := by
      rw [mul_sum l.prunings, sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun A ha => sum_congr rfl fun B hb => h A ha B hb
    rw [eq]
    have hp : 0 ≤ ∑ B ∈ r.prunings, w B := sum_nonneg fun _ _ => by unfold w; positivity
    change (∑ A ∈ l.prunings, w A) ≤ _ at ih
    change (∑ B ∈ r.prunings, w B) ≤ _ at jh
    nlinarith

end SplitTree

private theorem scalar_mass {a b : ℝ} (ha : 0 < 1-2*a)
    (hb : 4 * exp b ≤ √(1-2*a)) :
    Integrable (fun x => exp (a*x^2+b)) (gaussianReal 0 1) ∧
      (∫ x, exp (a*x^2+b) ∂gaussianReal 0 1) ≤ 1/4 := by
  have eq : (∫ x, exp (a*x^2+b) ∂gaussianReal 0 1) = exp b / √(1-2*a) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have h (x : ℝ) : gaussianPDFReal 0 1 x • exp (a*x^2+b) =
        ((√(2*π))⁻¹ * exp b) * exp (-((1-2*a)/2)*x^2) := by
      simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero,
        mul_assoc, ← exp_add]
      ring_nf
    simp_rw [h]
    rw [integral_const_mul, integral_gaussian, show π / ((1-2*a)/2) = 2*π/(1-2*a) by field_simp,
      sqrt_div (by positivity)]
    field_simp
  refine ⟨?_, ?_⟩
  · by_contra hn
    rw [integral_undef hn] at eq
    exact (by positivity : 0 < exp b / √(1-2*a)).ne eq
  rw [eq, div_le_iff₀ (by positivity)]
  linarith

variable [Fintype ι]

def energy (z : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, z i ^ 2

def charge (s : Finset (Finset ι)) (a b : ℝ) (z : ι → ℝ) :=
  ∑ S ∈ s, exp (a * energy z S + b * S.card)

private theorem charge_one (S : Finset ι) {a b : ℝ} (ha : 0 < 1-2*a)
    (hb : 4 * exp b ≤ √(1-2*a)) :
    Integrable (fun z => exp (a * energy z S + b * S.card)) (law ι) ∧
      (∫ z, exp (a * energy z S + b * S.card) ∂law ι) ≤ (1/4)^S.card := by
  let f (i : ι) (x : ℝ) := if i ∈ S then exp (a*x^2+b) else 1
  have eq (z : ι → ℝ) : exp (a * energy z S + b * S.card) = ∏ i, f i (z i) := by
    simp only [f, prod_ite_mem, univ_inter, ← Real.exp_sum, sum_add_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul, energy, mul_comm b]
  simp_rw [eq]
  obtain ⟨hi,hb'⟩ := scalar_mass ha hb
  constructor
  · refine Integrable.fintype_prod (f := f) fun i => ?_
    by_cases h : i ∈ S
    · simpa [f,h] using hi
    · simp [f,h]
  rw [law, integral_fintype_prod_eq_prod f]
  have e (i : ι) : (∫ x, f i x ∂gaussianReal 0 1) =
      if i ∈ S then (∫ x, exp (a*x^2+b) ∂gaussianReal 0 1) else 1 := by
    by_cases h : i ∈ S <;> simp [f,h]
  simp_rw [e]
  rw [prod_ite_mem, univ_inter, prod_const]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hb' _

theorem charge_bound {T : SplitTree ι} {μ : ι → ℝ} (hv : T.Valid μ)
    {s : Finset (Finset ι)} (hs : ∀ S ∈ s, T.Allows S) {a b : ℝ}
    (ha : 0 < 1-2*a) (hb : 4 * exp b ≤ √(1-2*a)) :
    Integrable (charge s a b) (law ι) ∧ (∫ z, charge s a b z ∂law ι) ≤ 2 := by
  have hi := fun (S : Finset ι) (_ : S ∈ s) => (charge_one S ha hb).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold charge
  rw [integral_finsetSum _ hi]
  exact (sum_le_sum fun S _ => (charge_one S ha hb).2).trans
    ((sum_le_sum_of_subset_of_nonneg (fun S h => SplitTree.mem_prunings.mpr (hs S h))
      (by intros; positivity)).trans (SplitTree.mass hv))

omit [DecidableEq ι] [Fintype ι] in
theorem charge_nonneg (s : Finset (Finset ι)) (a b : ℝ) (z : ι → ℝ) :
    0 ≤ charge s a b z := sum_nonneg fun _ _ => (exp_pos _).le

omit [DecidableEq ι] [Fintype ι] in
theorem charge_control {s : Finset (Finset ι)} {S : Finset ι} (hS : S ∈ s) (a b L : ℝ) (z : ι → ℝ) :
    a * energy z S + b * S.card ≤ L + exp (-L) * charge s a b z := by
  have h : exp (a * energy z S + b * S.card) ≤ charge s a b z :=
    single_le_sum (f := fun U => exp (a * energy z U + b * U.card)) (fun _ _ => (exp_pos _).le) hS
  have he := mul_le_mul_of_nonneg_left h (exp_pos (-L)).le
  rw [← exp_add] at he
  linarith [add_one_le_exp (-L + (a * energy z S + b * S.card))]

theorem upper_factor : 4 * exp (-4) ≤ √(1-2*(1/4)) := by
  have h : 9 ≤ exp 4 := by
    rw [show (4:ℝ) = 2 + 2 by norm_num, exp_add]
    nlinarith [add_one_le_exp 2]
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hh : 1/2 ≤ √(1-2*(1/4)) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith

theorem lower_factor : 4 * exp (1/4) ≤ √(1-2*(-32)) := by
  have h := add_one_le_exp (-(1/4))
  rw [exp_neg] at h
  have he := (le_inv_comm₀ (by norm_num) (exp_pos _)).mp h
  have hh : 8 ≤ √(1-2*(-32)) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  norm_num at he
  exact le_trans (by linarith only [he] : 4 * exp (1/4) ≤ 8) hh

end OracleCount.Knot
