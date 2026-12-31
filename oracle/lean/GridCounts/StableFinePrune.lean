module
public import GridCounts.StableGroupPrune
public import GridCounts.StableNested
public import GridCounts.StableFineMatch
import Mathlib.Tactic

/-! # Cost of removing adjacent tiny bins on the fine scale

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A tolerance chosen at depth d works simultaneously at all the return spans. The pruned path is a subsequence with a small loss in count by the nested estimate.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem fine_allowance {K g : ℝ} (hg : 0 < g) :
    ∀ᶠ d : ℕ in atTop,
      let δ := 1/(2:ℝ)^(200*d)
      2*δ ≤ g ∧ 2*δ ≤ 1 ∧
      (∀ M : ℕ, 0 < M → M ≤ slideSpan (17*d) → 2*δ ≤ 1/2^(80*d)/M) ∧
      ∀ {u t L : ℝ} {j : ℕ}, 0 < t → u*t^5 = 1 → 1 ≤ L → (j:ℝ) ≤ K*t →
        (j:ℝ)*(1/(2^(173*d)*t^2))^3 ≤ δ*L*u := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [fine_length,hpow.eventually_ge_atTop (2/g),hpow.eventually_ge_atTop K,
    eventually_ge_atTop (1:ℕ)] with d hl h₁ h₂ hd
  intro δ
  have h₀ : 2*δ ≤ g := by
    unfold δ
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' hg).mp (h₁.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have h₃ : 2*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact le_self_pow₀ (by norm_num) (by omega)
  refine ⟨h₀,h₃,?_,?_⟩
  · intro M hM hMQ
    unfold δ
    rw [← mul_div_assoc,mul_one,div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hm : 2*(M:ℝ) ≤ 2^(69*d) := by
      linarith only [hl,Nat.cast_le (α:=ℝ) |>.mpr hMQ,Nat.cast_nonneg (α:=ℝ) M]
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  intro u t L j ht hut hL hj
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  have he : K*2^(200*d) ≤ ((2:ℝ)^(173*d))^3 := by
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (show 0 ≤ δ by unfold δ; positivity) hL) (by positivity))
  unfold δ
  field_simp
  exact he

theorem stable_fine_prune {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let D := (2:ℝ)^(8*(17*d))/t^2
        let F := (2:ℝ)^(8*(16*d))/t^2
        let b := 1/((2:ℝ)^(173*d)*t^2)
        let ρ := (64*(2+4*A^2/s)+2)/((2:ℝ)^(172*d)*t^2)
        let δ := 1/(2:ℝ)^(200*d)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃z : ℕ → ℝ⦄ ⦃n : ℕ⦄, turnNear S 0 (u*k) (δ*L*u) (linePath w) z n →
            ∃ y m, turnNear S 0 (u*k) (2*δ*L*u) (linePath w) y m ∧
              BestPath (y '' Iic m) (fee (linePath w) id 0) y m ∧
              (∀ i ≤ m, y i ∈ z '' Iic n) ∧ m ≤ n ∧ (n:ℝ)-m ≤ ε*L*t ∧
              ∀ M : ℕ, 0 < M → M ≤ slideSpan (17*d) →
                ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
                  BestPath S (fee (linePath w) id 0) x j →
                  ((highFailures (linePath w) D F b ρ (2^(2*d)/t^4) (A/t^4) (s/t^2)
                    (longSpan (17*d)) M x j y m).card:ℝ) ≤ ε*L*t := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨K,_,h₁⟩ := stable_near_budget hR hq'
  obtain ⟨g,hg,h₂⟩ := stable_nested hR hε hq'
  filter_upwards [fine_allowance (K:=K) hg,stable_high_match hR hA hs hε hq'] with d hd h₃
  obtain ⟨hg',hδ,hM,hc⟩ := hd
  filter_upwards [h₁,h₂,h₃,self_mem_nhdsWithin] with u h₁ h₂ h₃ hu k hk hl hr
  change 0 < u at hu
  intro L t S D F b ρ δ
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hb : 0 < b := by unfold b; positivity
  have ha : δ ≤ 2*δ := le_mul_of_one_le_left (by unfold δ; positivity) (by norm_num)
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr
  obtain ⟨F',hF,hf⟩ := h₂ k hk hl hr
  obtain ⟨G,hG,hg₁⟩ := h₃ k hk hl hr
  refine ⟨(E ∪ F') ∪ G,(measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hF)) hG).trans_eq (by ring)),?_⟩
  intro w hw z n hz
  have h₀ := he w (fun h => hw (Or.inl (Or.inl h)))
    (hz.mono (show δ*L*u ≤ L*u from mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hL.le (ha.trans hδ)) hu.le))
  have hcost := hc ht (jump_units hu rfl).1 hl ((markBudget_ge ht hz.1.inc).trans h₀)
  obtain ⟨y,m,hy,ho,hm,hsub,hgap⟩ := hz.prune_tiny hb
  have hnear : turnNear S 0 (u*k) (2*δ*L*u) (linePath w) y m := by
    apply hy.mono
    exact (add_le_add le_rfl hcost).trans_eq (show δ*L*u + δ*L*u = 2*δ*L*u by ring)
  have hle : 2*δ ≤ g := hg'
  have hle' := ha.trans hle
  have hcnt := hf w (fun h => hw (Or.inl (Or.inr h)))
    (hnear.mono (by gcongr)) (hz.mono (by gcongr)) hsub
  refine ⟨y,m,hnear,ho,hsub,hm,hcnt,?_⟩
  intro M hM₀ hM₁ x j hx hbest
  have htime : 2*δ ≤ 1/2^(80*d)/M := hM M hM₀ hM₁
  exact hg₁ w (fun h => hw (Or.inr h)) M hM₀ hM₁ hx hbest
    (hnear.mono (by gcongr)) ho hgap

end OracleCount.GridCone
