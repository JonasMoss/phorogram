module
public import GridCounts.StableSlideReturnRate
public import GridCounts.StableSlideSpan
public import GridCounts.StableLongReturn
import Mathlib.Tactic

/-! # Long edges, large turns and endpoint slides between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same exceptional set works for every span M. A missed slide is charged at each of the preceding P+1 starts, so its 2^(-5d) rate is essential.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem longExceptions_union (D : ℝ) (P : ℕ) (U V : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) :
    (longExceptions D P (U ∪ V) x j).card ≤
      (longExceptions D P U x j).card + (P+1)*V.card := by
  let I (v : ℕ) := V.image fun k => k-v
  have hs : longExceptions D P (U ∪ V) x j ⊆
      longExceptions D P U x j ∪ (range (P+1)).biUnion I := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))
    obtain ⟨hi,v,hv,hm⟩ := mem_filter.mp h
    rcases mem_union.mp hm with hu|hv'
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,v,hv,hu⟩))))
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨v,mem_range.mpr (Nat.lt_succ_of_le hv),
      mem_image.mpr ⟨i+v,hv',Nat.add_sub_cancel _ _⟩⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_sum (fun v (_ : v ∈ range (P+1)) =>
    show (I v).card ≤ V.card from card_image_le)).trans ?_)
  simp

theorem stable_long_slide {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let B := (2:ℝ)^(6*d)
      let D := (2:ℝ)^(8*d)/t^2
      let G := 1+4*A^2/s
      ∃ h > (0:ℝ),
        let l := 2^d*h
        1/(B*t^2) ≤ l ∧ l ≤ (64*G+2)/(B*t^2) ∧ l ≤ D ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let L := (k:ℝ)*u
          let S := latticeSites 0 u
          ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
              ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
                BestPath S (fee (linePath w) id 0) x j →
                turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
                let X := returnOpt (linePath w) (B/t^2) (1/(B*t^2)) (A/t^4) (s/t^2) M x j y m
                let Y := returnAlt (linePath w) (B/t^2) (1/(B*t^2)) (A/t^4) (s/t^2) M x j y m
                let U := slideOpt D h l v w (A/t^4) (s/t^2) M x j y m
                let V := slideAlt D h l v w (A/t^4) (s/t^2) M x j y m
                ((longExceptions D (longSpan d) (X ∪ U) x j).card:ℝ) +
                  (longExceptions D (longSpan d) (Y ∪ V) y m).card ≤ ε*L*t := by
  obtain ⟨K,hK,h₁⟩ := stable_slide_return_rate hR hA hs (half_pos hq)
  filter_upwards [h₁,stable_long_return hR hA hs (half_pos hε) (half_pos hq),
    slide_span (show 0 < 2*K by positivity) (half_pos hε)] with d h₁ h₂ h₃
  obtain ⟨g,hg,h₂⟩ := h₂
  let δ := min g (1/(2:ℝ)^(5*d))
  refine ⟨δ,lt_min hg (by positivity),?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with u h₁ h₂ hu
  change 0 < u at hu
  intro t B D G
  obtain ⟨h,hh,hl,hr,hD,hh'⟩ := h₁
  refine ⟨h,hh,?_⟩
  intro l
  refine ⟨hl,hr,hD,?_⟩
  intro k hk h₀ hk' L S v hv
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le h₀
  obtain ⟨E,hE,he⟩ := h₂ k hk h₀ hk'
  obtain ⟨F,hF,hf⟩ := hh' k hk h₀ hk' v hv
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro w hw M hM x y j m hx hb hy X Y U V
  have ha := he w (fun h => hw (Or.inl h)) M hM hx hb
    (hy.mono (by change δ/M*L*u ≤ g/M*L*u; gcongr; exact min_le_left _ _))
  have hc : (U.card:ℝ)+V.card ≤ K*L*t/2^(5*d) :=
    hf w (fun h => hw (Or.inr h)) M hM hx hb
      (hy.mono (by change δ/M*L*u ≤ 1/2^(5*d)/M*L*u; gcongr; exact min_le_right _ _))
  have hp : 1 ≤ (longSpan d:ℝ) := by
    exact_mod_cast (show 0 < longSpan d by unfold longSpan; positivity)
  have hcharge : ((longSpan d:ℝ)+1)*((U.card:ℝ)+V.card) ≤ ε/2*L*t := by
    calc
      _ ≤ (2*longSpan d)*(K*L*t/2^(5*d)) :=
        mul_le_mul (by linarith only [hp]) hc (by positivity) (by positivity)
      _ = ((longSpan d:ℝ)*(2*K)/2^(5*d))*L*t := by ring
      _ ≤ _ := by gcongr
  have hx' := (Nat.cast_le (α := ℝ)).mpr (longExceptions_union D (longSpan d) X U x j)
  have hy' := (Nat.cast_le (α := ℝ)).mpr (longExceptions_union D (longSpan d) Y V y m)
  push_cast at hx' hy'
  linarith only [hx',hy',ha,hcharge]

end OracleCount.GridCone
