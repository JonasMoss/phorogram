module
public import GridCounts.StableSparseLoss
public import GridCounts.StableSparsePrune
import Mathlib.Tactic

/-! # Separation at every fixed height on the rival

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the return height first. Choose the search length after the height and then lower the cost tolerance for the ordered runs. The final count refers to the unpruned path.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


private theorem sparse_span_count {d n N : ℕ} {K ε t L : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (ht : 0 < t) (hl : 1 ≤ L) (hd : K/ε ≤ d) (hn : (n:ℝ) ≤ K*t)
    (h : N * slideSpan (17*d) ≤ n * (longSpan (17*d)+1)) :
    (N:ℝ) ≤ ε*L*t := by
  have hp : (1:ℝ) ≤ longSpan (17*d) := by
    exact_mod_cast (show 0 < longSpan (17*d) by unfold longSpan; positivity)
  have hP := zero_lt_one.trans_le hp
  have hc : K*((longSpan (17*d):ℝ)+1) ≤ ε*slideSpan (17*d) := by
    have hd' := (div_le_iff₀ hε).mp hd
    unfold slideSpan
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hd' hP.le,
      mul_le_mul_of_nonneg_left hp hK.le,
      show 0 ≤ (d:ℝ)*ε*(longSpan (17*d):ℝ) by positivity,
      show 0 ≤ ε*(longSpan (17*d):ℝ) by positivity]
  have hQ : 0 < (slideSpan (17*d):ℝ) := by unfold slideSpan longSpan; positivity
  apply le_of_mul_le_mul_right _ hQ
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at h'
  refine h'.trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
  have hl' := le_mul_of_one_le_right hε.le hl
  linarith only [mul_le_mul_of_nonneg_right hc ht.le,
    mul_le_mul_of_nonneg_right hl' (mul_nonneg ht.le hQ.le)]

theorem stable_sparse_separation {R A ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let L := (k:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x w : ℕ → ℝ⦄ ⦃j n : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          turnNear S 0 (u*k) (δ*L*u) (linePath p) w n →
          ((missedKnots w n x j).card:ℝ) ≤
            (heightOff (linePath p) (A/t^4) w n x j).card + ε*L*t := by
  let e := ε/5
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/4 := by positivity
  obtain ⟨K,hK,h₀⟩ := stable_near_budget hR hq'
  obtain ⟨s,hs,b,hb,h₁⟩ := stable_rim hR hA he hq'
  obtain ⟨N,hN⟩ := exists_nat_gt (K/e)
  obtain ⟨d,h₂,hd⟩ := ((stable_sparse_prune hR hA hs he hq').and (eventually_ge_atTop N)).exists
  let M := slideSpan (17*d)
  have hM : 0 < M := by unfold M slideSpan longSpan; positivity
  obtain ⟨c,_,a,ha,h₃⟩ := stable_ordered hR hM he hq'
  let δ := min (min 1 b) (min (1/2^(200*d)) a)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₀,h₁,h₂,h₃,self_mem_nhdsWithin] with u h₀ h₁ h₂ h₃ hu k hk hl hr
  change 0 < u at hu
  intro L t S
  obtain ⟨E,hE,he'⟩ := h₀ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₁ k hk hl hr
  obtain ⟨G,hG,hg⟩ := h₂ k hk hl hr
  obtain ⟨H,hH,hh⟩ := h₃ k hk hl hr
  refine ⟨(E ∪ F) ∪ (G ∪ H), (measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hF))
      ((measureReal_union_le _ _).trans (add_le_add hG hH))).trans_eq (by ring)),?_⟩
  intro p hp x w j n hx ho hw
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hle {z : ℝ} (hz : δ ≤ z) : δ*L*u ≤ z*L*u := by gcongr
  have hlen : (n:ℝ) ≤ K*t := by
    have h : δ*L*u ≤ L*u := by simpa using hle ((min_le_left _ _).trans (min_le_left 1 b))
    exact (markBudget_ge ht hw.1.inc).trans (he' p (fun h => hp (Or.inl (Or.inl h))) (hw.mono h))
  have hrim := hf p (fun h => hp (Or.inl (Or.inr h)))
    (hx.turnNear_of_best (sampleSites_finite _ _ _ hu) ho (by positivity))
    (hw.mono (hle ((min_le_left _ _).trans (min_le_right _ _))))
  have hrim' := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hrim
  obtain ⟨y,m,hy,_,hsub,hm,hloss,hbad⟩ := hg p (fun h => hp (Or.inr (Or.inl h)))
    (hw.mono (hle ((min_le_right _ _).trans (min_le_left _ _))))
  have horder := hh p (fun h => hp (Or.inr (Or.inr h))) hx ho
    (hw.mono (hle ((min_le_right _ _).trans (min_le_right _ _))))
  have h₄ : ((orderedKnots (linePath p) (c/t^4) M x j w n).card:ℝ) ≤
      (missedKnots x j w n).card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have h₅ := hbad M hM le_rfl hx ho
  obtain ⟨g,hg',hmono,hn,hg''⟩ := hy.1.sparse_index hw.1 hsub
  generalize hB : sparseRiseBad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = B at h₅
  have hc := hx.sparse_loss (W:=linePath p) (h:=c/t^4) (M:=M) (s:=s/t^2) (A:=A/t^4)
    hw.1 hg' hmono hn B
  have hcount := (Nat.cast_le (α:=ℝ)).mpr hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_sub hm,Nat.cast_add] at hcount
  have hs' : (sparseReturns (linePath p) (c/t^4) (A/t^4) (s/t^2) M B g x j y m w n).card * M ≤
      n * (longSpan (17*d)+1) := by
    rw [← hB]
    exact hx.sparseReturns_count hy.1 (by positivity) hg' hmono hg''
  have h₆ := sparse_span_count hK he ht hl (hN.le.trans (Nat.cast_le.mpr hd)) hlen hs'
  have herr : e*L*t = ε*L*t/5 := by unfold e; ring
  linarith only [hrim',hloss,horder,h₄,h₅,hcount,h₆,herr]

end OracleCount.GridCone
