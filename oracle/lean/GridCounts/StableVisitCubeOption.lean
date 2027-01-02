module
public import GridCounts.StableVisitEntropyStep
import Mathlib.Tactic

/-! # Coupling two sets of masks with sample-dependent weights

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each side assigns a cost to each bit after seeing its entire mask.
The induction couples the first two bits, then uses the bound on
each pair of slices. Conditional averages pay the quadratic penalties.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitCubeInequality (ι : Type*) [Fintype ι] : Prop :=
  ∀ (A B : Finset (ι → Bool)) (F G : (ι → Bool) → ℝ)
    (W V : (ι → Bool) → ι → ℝ), A.Nonempty → B.Nonempty →
    (∀ f ∈ A, ∀ g ∈ B, F f + G g ≤
      ∑ i, ((if f i = g i then 0 else W f i + V g i) - (W f i)^2 - (V g i)^2)) →
    visitSlack A F + visitSlack B G ≤ 0

theorem visit_cube_option {ι : Type*} [Fintype ι] (ih : visitCubeInequality ι) :
    visitCubeInequality (Option ι) := by
  intro A B F G W V ha hb h
  let E := (Equiv.piOptionEquivProd (β:=fun _ : Option ι => Bool)).symm
  let X := fun b => visitSlack (visitSlice A b) (fun f => F (E (b,f)))
  let Y := fun c => visitSlack (visitSlice B c) (fun g => G (E (c,g)))
  let P := fun b => visitAvg (visitSlice A b) (fun f => W (E (b,f)) none)
  let Q := fun c => visitAvg (visitSlice B c) (fun g => V (E (c,g)) none)
  obtain ⟨hp,hp',hpa⟩ := visit_bit_prob ha
  obtain ⟨hq,hq',hqa⟩ := visit_bit_prob hb
  have hh : ∀ b c : Bool, 0 < (if b then visitBitProb A else 1-visitBitProb A) →
      0 < (if c then visitBitProb B else 1-visitBitProb B) →
      X b + Y c ≤ (if b = c then 0 else P b + Q c) - (P b)^2 - (Q c)^2 := by
    intro b c h₁ h₂
    have ha' := visit_slack_charge (visitSlice A b) (fun f => F (E (b,f)))
      (fun f => W (E (b,f)) none) b c
    have hb' := visit_slack_charge (visitSlice B c) (fun g => G (E (c,g)))
      (fun g => V (E (c,g)) none) b c
    have hi := ih _ _
      (fun f => F (E (b,f)) + (W (E (b,f)) none)^2 - (if b = c then 0 else W (E (b,f)) none))
      (fun g => G (E (c,g)) + (V (E (c,g)) none)^2 - (if b = c then 0 else V (E (c,g)) none))
      (fun f i => W (E (b,f)) (some i)) (fun g i => V (E (c,g)) (some i))
      (hpa b h₁) (hqa c h₂)
    have hsum : X b + (P b)^2 - (if b = c then 0 else P b) +
        (Y c + (Q c)^2 - (if b = c then 0 else Q c)) ≤ 0 := by
      refine (add_le_add ha' hb').trans (hi ?_)
      intro f hf g hg
      have he := h (E (b,f)) (mem_filter.mp hf).2 (E (c,g)) (mem_filter.mp hg).2
      rw [Fintype.sum_option] at he
      change F _ + G _ ≤ ((if b = c then 0 else W (E (b,f)) none + V (E (c,g)) none) -
        (W (E (b,f)) none)^2 - (V (E (c,g)) none)^2) +
        ∑ i, ((if f i = g i then 0 else W (E (b,f)) (some i) + V (E (c,g)) (some i)) -
        (W (E (b,f)) (some i))^2 - (V (E (c,g)) (some i))^2) at he
      split_ifs at he ⊢ <;> linarith only [he]
    split_ifs at hsum ⊢ <;> linarith only [hsum]
  have hc := visit_bit_coupling hp hp' hq hq' X Y P Q hh
  rw [visit_slack_split ha F,visit_slack_split hb G]
  dsimp only [X,Y,E] at hc ⊢
  linarith only [hc,visit_bit_loss hp hp',visit_bit_loss hq hq']

end OracleCount.GridCone
