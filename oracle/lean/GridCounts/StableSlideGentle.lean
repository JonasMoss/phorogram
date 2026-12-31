module
public import GridCounts.StableSlideDirections
public import GridCounts.StableSlideFamily
public import GridCounts.StableCellSlope
import Mathlib.Tactic

/-! # Bounding isolated rival knots without predicted slopes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two returns have bounded separation in time as well as bounded span on the rival. The exceptional event covers all rivals optimal on their own knots, with no slope hypothesis.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem slide_predict_scale {A t P : ℝ} {d : ℕ} (hp : 0 < P)
    (ha : A ≤ 2^d) (ht : 2^(8*d)*(P+1) ≤ t) :
    let D := (2:ℝ)^(8*d)/t^2
    A/t^4 ≤ D^2 ∧ D ≤ 1 ∧ D ≤ (1/(P+1))^2 := by
  intro D
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hpow : 1 ≤ (2:ℝ)^(8*d) := one_le_pow₀ (by norm_num)
  have hd : D ≤ (1/(P+1))^2 := by
    unfold D
    calc
      _ ≤ ((2:ℝ)^(8*d))^2/(2^(8*d)*(P+1))^2 := by
        have he : (2:ℝ)^(8*d) ≤ ((2:ℝ)^(8*d))^2 := le_self_pow₀ hpow (by decide)
        gcongr
      _ = _ := by field_simp
  refine ⟨?_,hd.trans ?_,hd⟩
  · unfold D
    rw [div_pow,← pow_mul t,show 2*2 = 4 by decide]
    exact div_le_div_of_nonneg_right (ha.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show d ≤ 8*d by omega)).trans (le_self_pow₀ hpow (by decide)))) (by positivity)
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))

private theorem slide_gentle_scale {A G t h P : ℝ} {d : ℕ} (hp : 0 < P)
    (ha : A ≤ 2^d) (hg : 3*(64*G+2) ≤ 2^d)
    (ht : 2^(8*d)*(P+1) ≤ t)
    (hl : 2^d*h ≤ (64*G+2)/(2^(6*d)*t^2)) :
    let D := (2:ℝ)^(8*d)/t^2
    A/t^4 ≤ D^2 ∧ 3*h ≤ 1/(2^(6*d)*t^2) ∧ D ≤ 1 ∧ D ≤ (1/(P+1))^2 := by
  obtain ⟨hH,hD,hD'⟩ := slide_predict_scale hp ha ht
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine ⟨hH,?_,hD,hD'⟩
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
  linarith only [(le_div_iff₀ (by positivity)).mp hl,hg]

theorem stable_isolated_many {R A s q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hs : 0 < s) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ C > (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        let t := (1/u)^((1:ℝ)/5)
        let D := (2:ℝ)^(8*d)/t^2
        let b := 1/(2^(6*d)*t^2)
        let ρ := (64*(1+4*A^2/s)+2)/(2^(6*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃T : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
            BestPath T (fee (linePath w) id 0) y m →
            ((isolatedAlt (linePath w) D b ρ C (A/t^4) (s/t^2) M x j y m).card:ℝ)
              ≤ K*((slideLabels C).card+1)*L*t/2^(5*d) := by
  obtain ⟨K,hK,h₁⟩ := stable_slide_return_many hR hA hs (half_pos hq)
  obtain ⟨P,hP,g,hg,h₂⟩ := stable_cell_slope hR (half_pos hq)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  refine ⟨K,hK,?_⟩
  filter_upwards [h₁,hpow.eventually_ge_atTop A,
    hpow.eventually_ge_atTop (3*(64*(1+4*A^2/s)+2))] with d hd ha hG
  let δ := min g (1/(2:ℝ)^(5*d))
  have hδ : 0 < δ := lt_min hg (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd,h₂,self_mem_nhdsWithin,
    stable_large_scale.eventually_ge_atTop (2^(8*d)*(P+1))] with u hd h₂ hu ht C hC k hk hl hr
  change 0 < u at hu
  intro L S t D b ρ
  have ht' : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨h,hh,hlo,hhi,hD,h'⟩ := hd
  let l := 2^d*h
  obtain ⟨hH,hb,hD₀,hD₁⟩ := slide_gentle_scale hP ha hG ht hhi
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
  have hg' : δ/M ≤ g := (div_le_self hδ.le hM').trans (min_le_left _ _)
  have hlip := hf' w (fun h => hw (Or.inl (Or.inr h))) (hy.mono (by gcongr))
  have hsub := isolatedAlt.predict hf hf₀ hx hbx hy.1 ho hlip (show 0 < s/t^2 by positivity)
    hP hC hH hh hb (show 0 < l by unfold l; positivity) hhi hD hD₀ hD₁ (M:=M)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  have hh' : δ ≤ 1/2^(5*d) := min_le_right _ _
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (he w (fun h => hw (Or.inl (Or.inl h))) M hM hx hbx (hy.mono (by gcongr)))

theorem stable_gentle_many {R A s q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hs : 0 < s) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ C > (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        let t := (1/u)^((1:ℝ)/5)
        let D := (2:ℝ)^(8*d)/t^2
        let b := 1/(2^(6*d)*t^2)
        let ρ := (64*(1+4*A^2/s)+2)/(2^(6*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃T : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
            BestPath T (fee (linePath w) id 0) y m →
            ((gentleAlt (linePath w) D b ρ C (A/t^4) (s/t^2) M x j y m).card:ℝ)
              ≤ K*((slideLabels C).card+1)*L*t/2^(5*d) := by
  obtain ⟨K,hK,h⟩ := stable_isolated_many hR hA hs hq
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with d hd
  obtain ⟨δ,hδ,hδ'⟩ := hd
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hδ'] with u hu C hC k hk hl hr
  obtain ⟨E,hE,he⟩ := hu C hC k hk hl hr
  refine ⟨E,hE,?_⟩
  intro w hw M hM x y j m T hx hb hy ho
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (he w hw M hM hx hb hy ho)

theorem stable_gentle_alt {R A s C q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hs : 0 < s) (hC : 0 < C) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        let t := (1/u)^((1:ℝ)/5)
        let D := (2:ℝ)^(8*d)/t^2
        let b := 1/(2^(6*d)*t^2)
        let ρ := (64*(1+4*A^2/s)+2)/(2^(6*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃T : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
            BestPath T (fee (linePath w) id 0) y m →
            ((gentleAlt (linePath w) D b ρ C (A/t^4) (s/t^2) M x j y m).card:ℝ)
              ≤ K*L*t/2^(5*d) := by
  obtain ⟨K,hK,h⟩ := stable_gentle_many hR hA hs hq
  refine ⟨K*((slideLabels C).card+1),by positivity,?_⟩
  filter_upwards [h] with d hd
  obtain ⟨δ,hδ,hδ'⟩ := hd
  exact ⟨δ,hδ,hδ'.mono fun _ hu => hu C hC⟩

end OracleCount.GridCone
