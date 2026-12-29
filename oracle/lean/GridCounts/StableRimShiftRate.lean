module
public import GridCounts.StableRimCover
import Mathlib.Tactic

/-! # Counting all endpoint contacts by a family of shifts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the number of shifts before taking the mesh small. The constant is independent of both strip dimensions and of the number of shifts.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_rim_shifts {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ {A s : ℝ} {n : ℕ}, 0 < A → 0 < s → 0 < n →
      (exp 3-1)*(32*((1+3*(n:ℝ))*A)*√s) ≤ 1 →
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
        0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let t := (1/u)^((1:ℝ)/5)
          let S := latticeSites 0 u
          let L := (k:ℝ)*u
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
            ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
              BestPath S (fee (linePath p) id 0) x j →
              ((rimAll hu (s/t^2) (A/t^4) (linePath p) x j).card:ℝ) ≤ K*L*t/n := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨B,hB,h₁⟩ := stable_rim_budget hR hq'
  obtain ⟨C,hC,h₂⟩ := rimSource_sum hB
  let D := C/(q/3)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨1+D,by positivity,?_⟩
  intro A s n hA hs hn hsmall
  have hn' : 0 < (n:ℝ) := by positivity
  let A' := (1+3*(n:ℝ))*A
  have hA' : 0 < A' := by unfold A'; positivity
  have hsmall' : (exp 3-1)*(32*A*√s) ≤ 1 := by
    have h : A ≤ A' := le_mul_of_one_le_left hA.le (by linarith)
    have h₀ : 0 ≤ exp 3-1 := sub_nonneg.mpr (one_le_exp (by norm_num))
    refine le_trans ?_ hsmall
    change _ ≤ (exp 3-1)*(32*A'*√s)
    gcongr
  filter_upwards [h₁,h₂ A hA n hn,stable_rim_first hR hA hs
    (show 0 < 1/(n:ℝ) by positivity) hq' hsmall'] with u h₁ h₂ h₃ hu k hk hl hr
  intro t S L
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he⟩ := h₁ hu k hk hl hr A' s hA' hs hsmall
  obtain ⟨F,hF,hf⟩ := h₃ hu k hk hl hr
  let J := fun z => {p | rimSource hu (u*k) (s/t^2) (A/t^4) (A'/t^4) (B*t) z (linePath p)}
  let G := {p | D*L*t/n < ((activeSites k hu J p).card:ℝ)}
  have hG : lineLaw.real G ≤ q/3 := by
    have hm (z) : MeasurableSet (J z) := measurableSet_rimSource hu
      (W:=linePath) (fun _ _ => by unfold linePath; fun_prop) _ _ _ _ _
    refine activeSites_tail k hu (by positivity) hm ?_
    apply le_of_mul_le_mul_left _ hn'
    refine (h₂ hu k hk hl (s/t^2)).trans_eq ?_
    unfold L D t
    field_simp
  let Z := {p | ¬uniqueFirst S (fee (linePath p) id 0)}
  have hZ : lineLaw.real Z = 0 := by
    have hc : S.Countable := Set.countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hc 0),ENNReal.toReal_zero]
  refine ⟨(E ∪ F) ∪ (G ∪ Z),(measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hF))
      ((measureReal_union_le _ _).trans (add_le_add hG hZ.le))).trans_eq (by ring)),?_⟩
  intro p hp x j hx hb
  have hj : 0 < j := by
    by_contra! hj
    have h : 0 = u*k := by rw [← hx.right,show j = 0 by omega,hx.left]
    exact (show 0 < u*k by positivity).ne h
  have ha : uniqueFirst S (fee (linePath p) id 0) := by
    by_contra h
    exact hp (Or.inr (Or.inr h))
  have hcount := hx.rimAll_le (H:=A/t^4) hu ha hb
    (he p (fun h => hp (Or.inl (Or.inl h))) hx hb)
  have h₃ := hf p (fun h => hp (Or.inl (Or.inr h))) hx hj
  have h₄ : ((activeSites k hu J p).card:ℝ) ≤ D*L*t/n :=
    le_of_not_gt fun h => hp (Or.inr (Or.inl h))
  refine (Nat.cast_le.mpr hcount).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add h₃ h₄).trans ?_
  calc
    _ ≤ 1/n*t*L + D*L*t/n := add_le_add (le_mul_of_one_le_right (by positivity) hl) le_rfl
    _ = _ := by ring

end OracleCount.GridCone
