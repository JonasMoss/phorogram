module

public import NoUniform.Repair
public import FrequencyRule.Basic
import Mathlib.Tactic

/-! # Replacing bins in several places, and an affine identity

`patch_sum`: the increments of a function over the bins of a patch add up.
`affine_gain`: the change of the loss under a replacement between two knots is affine in the function
that is approximated, and adding a constant to it changes nothing. `apart`: the losses of one patch
for two functions add up to at least half of the squared distance of the functions.
`swap_many`: replacements between disjoint pairs of knots can be made at the same time. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule

variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {f S : ℝ → ℝ} {p q l r w θ c : ℝ}

/-! ### Sums over a patch -/

/-- Increments add up over a patch. -/
theorem patch_sum (F : ℝ → ℝ) {allowed : ℝ → Prop} (h : Patch allowed p q C) (hpq : p ≤ q) :
    ∑ e ∈ C, (F e.2 - F e.1) = F q - F p := by
  classical
  induction hk : C.card using Nat.strong_induction_on generalizing p C with
  | _ k ih =>
    rcases hpq.eq_or_lt with rfl | hlt
    · have : C = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        obtain ⟨h1, h2, h3⟩ := h.proper e he; linarith
      simp [this]
    obtain ⟨e, he, h1, h2⟩ := h.covers p ⟨le_rfl, hlt⟩
    obtain ⟨h3, h4, h5⟩ := h.proper e he
    have h6 : e.1 = p := le_antisymm h1 h3
    have hp : Patch allowed e.2 q (C.erase e) := by
      refine ⟨fun d hd => ?_, fun d hd => h.knots d (Finset.mem_of_mem_erase hd),
        fun d hd d' hd' => h.sep d (Finset.mem_of_mem_erase hd) d' (Finset.mem_of_mem_erase hd'),
        fun t ht => ?_⟩
      · obtain ⟨hne, hd'⟩ := Finset.mem_erase.mp hd
        obtain ⟨g1, g2, g3⟩ := h.proper d hd'
        refine ⟨?_, g2, g3⟩
        rcases h.sep d hd' e he with h' | h' | h'
        · exact (hne h').elim
        · linarith
        · exact h'
      · obtain ⟨d, hd, hd'⟩ := h.covers t ⟨by linarith [ht.1], ht.2⟩
        refine ⟨d, Finset.mem_erase.mpr ⟨?_, hd⟩, hd'⟩
        rintro rfl
        exact hd'.2.not_ge ht.1
    have := ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem he) hp h5 rfl
    rw [← Finset.add_sum_erase C _ he, this, h6]; ring

theorem patch_nonneg {allowed : ℝ → Prop} (h : Patch allowed p q C) :
    0 ≤ lossOf f X C := Finset.sum_nonneg fun e he => binLossOf_nonneg (h.proper e he).2.1.le

/-! ### The affine identity -/

theorem bin_expand (hf : Continuous f) (X : Fin n → ℝ) (l r : ℝ) :
    binLossOf f X l r = (∫ x in l..r, f x ^ 2) - 2 * sampleHeight X l r * (∫ x in l..r, f x) +
      (r - l) * sampleHeight X l r ^ 2 := by
  have h1 : IntervalIntegrable (fun x => f x ^ 2) volume l r := (hf.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => 2*sampleHeight X l r*f x) volume l r :=
    (hf.const_mul _).intervalIntegrable _ _
  rw [binLossOf, ← intervalIntegral.integral_const_mul, ← smul_eq_mul (r-l),
    ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub h1 h2,
    ← intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const]
  congr 1; ext x; ring

/-- The mixture of two functions, up to a constant. -/
def mix (f S : ℝ → ℝ) (θ c x : ℝ) : ℝ := (1-θ)*f x + θ*S x + c

theorem mix_cont (hf : Continuous f) (hS : Continuous S) : Continuous (mix f S θ c) := by
  unfold mix; fun_prop

private theorem bin_affine (hf : Continuous f) (hS : Continuous S) (X : Fin n → ℝ) (h : l < r) :
    binLossOf (mix f S θ c) X l r - (1-θ)*binLossOf f X l r - θ*binLossOf S X l r =
      ((∫ x in (0:ℝ)..r, (mix f S θ c x ^ 2 - (1-θ)*f x ^ 2 - θ*S x ^ 2)) -
        2*c*leftCDF X r) -
      ((∫ x in (0:ℝ)..l, (mix f S θ c x ^ 2 - (1-θ)*f x ^ 2 - θ*S x ^ 2)) -
        2*c*leftCDF X l) := by
  have hm := mix_cont (θ := θ) (c := c) hf hS
  have hw := (sub_pos.mpr h).ne'
  have hG : Continuous fun x => mix f S θ c x ^ 2 - (1-θ)*f x ^ 2 - θ*S x ^ 2 := by fun_prop
  have e1 : (∫ x in l..r, mix f S θ c x) =
      (1-θ)*(∫ x in l..r, f x) + θ*(∫ x in l..r, S x) + c*(r-l) := by
    unfold mix
    have i1 : IntervalIntegrable (fun x => (1-θ)*f x + θ*S x) volume l r :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_add ((hf.const_mul _).intervalIntegrable _ _)
      ((hS.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have e2 : (∫ x in l..r, (mix f S θ c x ^ 2 - (1-θ)*f x ^ 2 - θ*S x ^ 2)) =
      (∫ x in l..r, mix f S θ c x ^ 2) - (1-θ)*(∫ x in l..r, f x ^ 2) -
        θ*(∫ x in l..r, S x ^ 2) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have e3 := intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable (μ := volume) 0 r)
    (hG.intervalIntegrable 0 l)
  have e4 : sampleHeight X l r*(r-l) = leftCDF X r - leftCDF X l := by
    rw [sampleHeight, div_mul_cancel₀ _ hw, sampleMass_eq X h.le]
  rw [e2] at e3
  rw [bin_expand hm, bin_expand hf, bin_expand hS, e1]
  linear_combination -e3 - 2*c*e4

/-- **The gain of a replacement is affine** in the function that is approximated. -/
theorem affine_gain (hf : Continuous f) (hS : Continuous S) (X : Fin n → ℝ) (hpq : p ≤ q)
    {a a' : ℝ → Prop} (hB : Patch a p q B) (hC : Patch a' p q C) (θ c : ℝ) :
    lossOf (mix f S θ c) X B - lossOf (mix f S θ c) X C =
      (1-θ)*(lossOf f X B - lossOf f X C) + θ*(lossOf S X B - lossOf S X C) := by
  let F (r : ℝ) := (∫ x in (0:ℝ)..r, (mix f S θ c x ^ 2 - (1-θ)*f x ^ 2 - θ*S x ^ 2)) -
    2*c*leftCDF X r
  have key {a : ℝ → Prop} {A : Bins} (hA : Patch a p q A) : lossOf (mix f S θ c) X A -
      (1-θ)*lossOf f X A - θ*lossOf S X A = F q - F p := by
    simp only [lossOf]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun e he => bin_affine hf hS X (hA.proper e he).2.1]
    exact patch_sum F hA hpq
  linarith [key hB, key hC]

/-- One histogram cannot be close to two functions that are far apart. -/
theorem apart (hf : Continuous f) (hS : Continuous S) (X : Fin n → ℝ) (hpq : p ≤ q)
    {a : ℝ → Prop} (hB : Patch a p q B) :
    (∫ x in p..q, (S x - f x)^2)/2 ≤ lossOf f X B + lossOf S X B := by
  have hG : Continuous fun x => (S x - f x)^2 := by fun_prop
  have h1 := patch_sum (fun r => ∫ x in (0:ℝ)..r, (S x - f x)^2) hB hpq
  simp only [intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable _ _)
    (hG.intervalIntegrable _ _)] at h1
  rw [← h1, Finset.sum_div, lossOf, lossOf, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hlt := (hB.proper e he).2.1
  have i1 (F : ℝ → ℝ) (hF : Continuous F) (k : ℝ) :
      IntervalIntegrable (fun x => (F x - k)^2) volume e.1 e.2 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [binLossOf, binLossOf, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add (i1 f hf _) (i1 S hS _)]
  refine intervalIntegral.integral_mono_on hlt.le (hG.div_const 2 |>.intervalIntegrable _ _)
    ((i1 f hf _).add (i1 S hS _)) fun x _ => ?_
  nlinarith [sq_nonneg (S x + f x - 2*sampleHeight X e.1 e.2)]

/-! ### Several replacements -/

theorem swap_knot {x : ℝ} (hC : Patch (fun _ => True) l r C) (hx : x ≤ l ∨ r ≤ x)
    (h : OracleCount.IsKnot B x) : OracleCount.IsKnot (swap B l r C) x := by
  intro e he hlt
  rw [swap, Finset.mem_union, Finset.mem_union] at he
  rcases he with (he | he) | he
  · exact h e (Finset.mem_filter.mp he).1 hlt
  · obtain ⟨h1, h2, h3⟩ := hC.proper e he
    rcases hx with hx | hx <;> linarith
  · exact h e (Finset.mem_filter.mp he).1 hlt

theorem swap_inside {u v : ℝ} (hB : FreePartition B) (hC : Patch (fun _ => True) l r C)
    (hx : v ≤ l ∨ r ≤ u) : insideBins (swap B l r C) u v = insideBins B u v := by
  ext e
  simp only [insideBins, swap, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨(he | he) | he, h1, h2⟩
    · exact ⟨he.1, h1, h2⟩
    · obtain ⟨h3, h4, h5⟩ := hC.proper e he
      rcases hx with hx | hx <;> linarith
    · exact ⟨he.1, h1, h2⟩
  · rintro ⟨he, h1, h2⟩
    obtain ⟨h3, h4, h5⟩ := hB.proper e he
    refine ⟨?_, h1, h2⟩
    rcases hx with hx | hx
    · exact Or.inl (Or.inl ⟨he, h3, h2.trans hx⟩)
    · exact Or.inr ⟨he, hx.trans h1, h5⟩

/-- **Replacements between disjoint pairs of knots** can be made at the same time. -/
theorem swap_many {ι : Type*} [DecidableEq ι] (I : Finset ι) (p q : ι → ℝ) (C : ι → Bins)
    (hB : Short w B) (h0 : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ q i ∧ q i ≤ 1)
    (hk : ∀ i ∈ I, OracleCount.IsKnot B (p i) ∧ OracleCount.IsKnot B (q i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → q i ≤ p j ∨ q j ≤ p i)
    (hC : ∀ i ∈ I, Patch (fun _ => True) (p i) (q i) (C i) ∧ ∀ e ∈ C i, e.2 - e.1 ≤ w) :
    ∃ B', Short w B' ∧ ∀ (f : ℝ → ℝ) (X : Fin n → ℝ), lossOf f X B' = lossOf f X B -
      ∑ i ∈ I, (lossOf f X (insideBins B (p i) (q i)) - lossOf f X (C i)) := by
  suffices h : ∃ B', Short w B' ∧ (∀ (f : ℝ → ℝ) (X : Fin n → ℝ), lossOf f X B' = lossOf f X B -
      ∑ i ∈ I, (lossOf f X (insideBins B (p i) (q i)) - lossOf f X (C i))) ∧
      (∀ x, (∀ i ∈ I, x ≤ p i ∨ q i ≤ x) → OracleCount.IsKnot B x → OracleCount.IsKnot B' x) ∧
      ∀ u v, (∀ i ∈ I, v ≤ p i ∨ q i ≤ u) → insideBins B' u v = insideBins B u v by
    obtain ⟨B', h1, h2, -⟩ := h; exact ⟨B', h1, h2⟩
  induction I using Finset.induction_on with
  | empty => exact ⟨B, hB, by simp, fun _ _ h => h, fun _ _ _ => rfl⟩
  | insert j I hj ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h0 hk hC
    obtain ⟨B', h1, h2, h3, h4⟩ := ih h0.2 hk.2
      (fun i hi k hk' => hd i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk')) hC.2
    have hne (i) (hi : i ∈ I) : i ≠ j := fun h => hj (h ▸ hi)
    have hsep (i) (hi : i ∈ I) : q i ≤ p j ∨ q j ≤ p i :=
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self _ _) (hne i hi)
    have k1 : OracleCount.IsKnot B' (p j) := h3 _ (fun i hi => by
      rcases hsep i hi with h | h
      · exact Or.inr h
      · exact Or.inl (h0.1.2.1.trans h)) hk.1.1
    have k2 : OracleCount.IsKnot B' (q j) := h3 _ (fun i hi => by
      rcases hsep i hi with h | h
      · exact Or.inr (h.trans h0.1.2.1)
      · exact Or.inl h) hk.1.2
    have k3 : insideBins B' (p j) (q j) = insideBins B (p j) (q j) :=
      h4 _ _ fun i hi => (hsep i hi).symm
    obtain ⟨s1, s2⟩ := swap_free (n := n) h1.1 h0.1.1 h0.1.2.1 h0.1.2.2 k1 k2 hC.1.1
    refine ⟨_, ⟨s1, fun e he => ?_⟩, fun f X => ?_, fun x hx hkx => ?_, fun u v huv => ?_⟩
    · rw [swap, Finset.mem_union, Finset.mem_union] at he
      rcases he with (he | he) | he
      · exact h1.2 e (Finset.mem_filter.mp he).1
      · exact hC.1.2 e he
      · exact h1.2 e (Finset.mem_filter.mp he).1
    · rw [s2, h2, k3, Finset.sum_insert hj]; ring
    · exact swap_knot hC.1.1 (hx j (Finset.mem_insert_self _ _))
        (h3 x (fun i hi => hx i (Finset.mem_insert_of_mem hi)) hkx)
    · rw [swap_inside h1.1 hC.1.1 (huv j (Finset.mem_insert_self _ _)),
        h4 u v fun i hi => huv i (Finset.mem_insert_of_mem hi)]

end OracleCount.SlopeNeeded
