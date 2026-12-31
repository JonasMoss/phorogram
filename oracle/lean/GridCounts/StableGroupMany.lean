module
public import GridCounts.StableGroupPredict
public import GridCounts.StableGroupTest
public import GridCounts.StableSlideGentle
import Mathlib.Tactic

/-! # Groups isolated from the optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Predict the outgoing slope from the exterior. All directions and all possible group sizes are counted within the same exceptional event.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem group_many_of_slides {R A s q : ℝ} (hR : 1 ≤ R)
    (hs : 0 < s) (hq : 0 < q) {f e a : ℕ} {V : ℕ → ℕ}
    (hslides : GroupSlides R (2+4*A^2/s) (q/2) f e a V) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ C > (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        let t := (1/u)^((1:ℝ)/5)
        let D := (2:ℝ)^(8*(16*d))/t^2
        let b := 1/(2^(a*d)*t^2)
        let ρ := (64*(2+4*A^2/s)+2)/(2^(e*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃T : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (1/2^(80*d)/M*L*u) (linePath w) y m →
            BestPath T (fee (linePath w) id 0) y m →
            ((groupAlt (linePath w) D b ((V d:ℝ)*b) ρ C (A/t^4) (s/t^2) M x j y m).card:ℝ)
              ≤ K*((slideLabels C).card+1)*L*t/2^(80*d) := by
  obtain ⟨K,hK,h₁⟩ := group_test_of_slides hR hs hslides
  obtain ⟨P,hP,g,hg,h₂⟩ := stable_cell_slope hR (half_pos hq)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  refine ⟨K,hK,?_⟩
  filter_upwards [h₁,hpow.eventually_ge_atTop A,hpow.eventually_ge_atTop (1/g)] with d hd ha hg'
  let δ := 1/(2:ℝ)^(80*d)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : δ ≤ g := (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀' hg).mp (hg'.trans
      (pow_le_pow_right₀ (by norm_num) (by omega : d ≤ 80*d))))
  filter_upwards [hd,h₂,self_mem_nhdsWithin,
    stable_large_scale.eventually_ge_atTop (2^(8*(16*d))*(P+1))] with u hd h₂ hu ht C hC k hk hl hr
  change 0 < u at hu
  intro L S t D b ρ
  have ht' : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨h,hh,hlo,hhi,hD,hb,hB,h'⟩ := hd
  let l := 2^(f*d)*h
  have ha' : A ≤ (2:ℝ)^(16*d) := ha.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hH,hD₀,hD₁⟩ := slide_predict_scale hP ha' ht
  have hf := sampleSites_finite 0 0 (u*k) hu
  let v (i : ℕ) := slidePredict S (u*k) D (i*h) (i*h+l)
  obtain ⟨E,hE,he⟩ := h' k hk hl hr (slideLabels C) v (fun _ => measurable_slidePredict hf)
  obtain ⟨F,hF,hf'⟩ := h₂ k hk hl hr
  let Z := {w | ¬ uniqueFirst S (fee (linePath w) id 0)}
  have hz : lineLaw.real Z = 0 := by
    have hc : S.Countable := Set.countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hc 0),
      ENNReal.toReal_zero]
  refine ⟨(E ∪ F) ∪ Z,(measureReal_union_le _ _).trans ?_,?_⟩
  · rw [hz,add_zero]
    exact (measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q))
  intro w hw M hM x y j m T hx hbx hy ho
  have hf₀ : w ∉ Z := fun h => hw (Or.inr h)
  change ¬¬ uniqueFirst S (fee (linePath w) id 0) at hf₀
  rw [not_not] at hf₀
  have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hg' : 1/2^(80*d)/M ≤ g := (div_le_self hδ.le hM').trans hsmall
  have hlip := hf' w (fun h => hw (Or.inl (Or.inr h))) (hy.mono (by gcongr))
  have hsub := groupAlt.predict hf hf₀ hx hbx hy.1 ho hlip (show 0 < s/t^2 by positivity)
    hP hC hH hh hb (show 0 < l by unfold l; positivity) hhi hD hB hD₀ hD₁ (M:=M)
  refine ((Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)).trans ?_
  exact he w (fun h => hw (Or.inl (Or.inl h))) M hM hx hbx hy

theorem stable_group_many {R A s q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hs : 0 < s) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ C > (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        let t := (1/u)^((1:ℝ)/5)
        let D := (2:ℝ)^(8*(16*d))/t^2
        let b := 1/(2^(80*d)*t^2)
        let ρ := (64*(2+4*A^2/s)+2)/(2^(8*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃T : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (1/2^(80*d)/M*L*u) (linePath w) y m →
            BestPath T (fee (linePath w) id 0) y m →
            ((groupAlt (linePath w) D b (slideSpan (17*d)*b) ρ C (A/t^4) (s/t^2) M x j y m).card:ℝ)
              ≤ K*((slideLabels C).card+1)*L*t/2^(80*d) :=
  group_many_of_slides hR hs hq (group_slides hR (by positivity) (half_pos hq))

end OracleCount.GridCone
