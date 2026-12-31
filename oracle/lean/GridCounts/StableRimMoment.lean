module
public import GridCounts.StableRimPool
import Mathlib.Tactic

/-! # Exponential moment for contacts at either end of an arbitrary bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After revealing a contact, distances to the new left endpoint decrease. The same two end strips therefore bound the remaining Gaussian density sum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {l a b c t u A s r : ℝ} {E : Set (Path × Path)}

theorem stripKnown.rim_moment (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (hA : 0 < A) (hs : 0 < s) (hr : 0 ≤ r) (hr' : r*(32*A*√s) ≤ 1)
    (hla : l ≤ a)
    (I : Finset ℝ) (he : stripKnown l b c E) (hab : a ≤ b) (hbc : b < c)
    (hsep : ∀ z ∈ I, ∀ v ∈ I, z < v → u ≤ v-z)
    (hb : ∀ z ∈ I, u ≤ z-b) (hc : ∀ z ∈ I, u ≤ c-z)
    (hw : ∀ z ∈ I, min (z-a) (c-z) ≤ s/t^2) :
    Integrable (stripWeight a c (A/t^4) r I E) lineLaw ∧
      (∫ p, stripWeight a c (A/t^4) r I E p ∂lineLaw) ≤ 2*lineLaw.real E := by
  induction I using Finset.strongInductionOn generalizing b E with
  | _ I ih =>
    let H := A/t^4
    let J := fun z => I.filter fun v => z < v
    let F := fun z => E ∩ stripHit a c H z
    let f := fun z => stripWeight a c H r (J z) (F z)
    have h₁ (z) (hz : z ∈ I) : b < z ∧ z < c :=
      ⟨sub_pos.mp (hu.trans_le (hb z hz)),sub_pos.mp (hu.trans_le (hc z hz))⟩
    have h₂ (z) (hz : z ∈ I) :
        Integrable (f z) lineLaw ∧ (∫ p, f z p ∂lineLaw) ≤ 2*lineLaw.real (F z) := by
      have hj : J z ⊂ I := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hz)).2.false⟩
      refine ih (J z) hj (he.hit hla hab (h₁ z hz).1) (hab.trans (h₁ z hz).1.le) (h₁ z hz).2
        (fun v hv w h' => hsep v (mem_filter.mp hv).1 w (mem_filter.mp h').1) ?_
        (fun v hv => hc v (mem_filter.mp hv).1) (fun v hv => hw v (mem_filter.mp hv).1)
      intro v hv
      exact hsep z hz v (mem_filter.mp hv).1 (mem_filter.mp hv).2
    have hi := integrable_finsetSum I (fun z hz => (h₂ z hz).1)
    have hi' : Integrable (E.indicator (fun _ => (1:ℝ))) lineLaw :=
      (integrable_const _).indicator he.measurableSet
    have hsplit : stripWeight a c (A/t^4) r I E =
        fun p => E.indicator (fun _ => (1:ℝ)) p + r*∑ z ∈ I, f z p :=
      funext (stripWeight_sum a c H r I E)
    rw [hsplit]
    refine ⟨hi'.add (hi.const_mul _),?_⟩
    rw [integral_add hi' (hi.const_mul _),integral_indicator_const _ he.measurableSet,
      smul_eq_mul,mul_one,
      integral_const_mul,integral_finsetSum _ (fun z hz => (h₂ z hz).1)]
    have hm : (∑ z ∈ I, ∫ p, f z p ∂lineLaw) ≤
        2*lineLaw.real E*(16*A*√s) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (rim_sum ht hu hut hs hA hbc I hsep (fun z hz =>
          ⟨le_min (hb z hz) (hc z hz), (min_le_min (sub_le_sub_left hab _) le_rfl).trans (hw z hz)⟩))
        (by positivity : 0 ≤ 2*lineLaw.real E))
      rw [mul_sum]
      refine sum_le_sum fun z hz => (h₂ z hz).2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (he.bound hla hab (h₁ z hz).1 (h₁ z hz).2
        (show 0 ≤ A/t^4 by positivity)) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hm hr,
      mul_le_mul_of_nonneg_right hr' (measureReal_nonneg (μ:=lineLaw) (s:=E))]

end OracleCount.GridCone
