module
public import GridCounts.StableBandRuns
public import GridCounts.StableSparseSeparation
import Mathlib.Tactic

/-! # Separation at every fixed height in both directions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count low optimal knots via ordered runs and low rival knots at a larger fixed height. The rival need not be optimal on its own knots. All cutoffs and the cost tolerance are fixed before the mesh.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


private theorem band_scale {A s D X t u L ε N δ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hut : u*t^5 = 1) (hL : 0 < L)
    (hD : 4*A+s^2 ≤ D*s) (hδ : δ ≤ ε*s^3/8) :
    4*(A/t^4)+(s/t^2)^2 ≤ D/t^2*(s/t^2) ∧
    A/t^4+2*(X/t^2)^2 ≤ (A+2*X^2)/t^4 ∧
    (N*(s/t^2)*((s/t^2)^2/8) ≤ δ*L*u → N ≤ ε*L*t) := by
  refine ⟨?_,?_,fun h => ?_⟩
  · field_simp
    linarith only [hD]
  · exact le_of_eq (by ring)
  · have h' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hL.le) hu.le)
    rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut] at h'
    field_simp at h'
    linarith only [h']

theorem stable_band_both {R A ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let L := (k:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
          ((missedKnots x j y m).card:ℝ) + (missedKnots y m x j).card ≤
            ((heightOff (linePath p) (A/t^4) x j y m).card:ℝ) +
              (heightOff (linePath p) (A/t^4) y m x j).card + ε*L*t := by
  let e := ε/9
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/5 := by positivity
  obtain ⟨a,ha,η,hη,h₁⟩ := stable_delete hR he hq'
  obtain ⟨ρ,hρ,ζ,hζ,h₂⟩ := stable_rim hR hA he hq'
  let s := min (a^2) ρ
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨D,hD,P,hP,X,hX,h₃⟩ := stable_band_runs (A:=A) hR hs he hq'
  let M := 2*P
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨c,hc,α,hα,h₄⟩ := stable_ordered hR hM he hq'
  let H := A+2*X^2
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨β,hβ,h₅⟩ := stable_sparse_separation hR hH
    (show 0 < e/M by positivity) hq'
  let δ := min (min ζ α) (min β (e*s^3/8))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,h₅,self_mem_nhdsWithin] with u h₁ h₂ h₃ h₄ h₅ hu k hk hl hr
  change 0 < u at hu
  intro L t S
  obtain ⟨B,hB,hb⟩ := h₁ k hk hl hr
  obtain ⟨C,hC,hc'⟩ := h₂ k hk hl hr
  obtain ⟨E,hE,he'⟩ := h₃ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₄ k hk hl hr
  obtain ⟨G,hG,hg⟩ := h₅ k hk hl hr
  refine ⟨(B ∪ C) ∪ (E ∪ (F ∪ G)),(measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hB hC))
      ((measureReal_union_le _ _).trans (add_le_add hE ((measureReal_union_le _ _).trans
        (add_le_add hF hG))))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx ho hy
  have ht : 0 < t := by unfold t; positivity
  have hL := zero_lt_one.trans_le hl
  have hle {z : ℝ} (hz : δ ≤ z) : δ*L*u ≤ z*L*u := by gcongr
  have hf' := sampleSites_finite 0 0 (u*k) hu
  have hd := hb p (fun h => hp (Or.inl (Or.inl h)))
    (hx.turnNear_of_best hf' ho (by positivity))
  have hrim := hc' p (fun h => hp (Or.inl (Or.inr h)))
    (hy.mono (hle ((min_le_left _ _).trans (min_le_left _ _))))
    (hx.turnNear_of_best hf' ho (by positivity))
  have hrim' := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hrim
  obtain ⟨hshort,hwide⟩ := he' p (fun h => hp (Or.inr (Or.inl h))) hx ho
  have hord := hf p (fun h => hp (Or.inr (Or.inr (Or.inl h)))) hx ho
    (hy.mono (hle ((min_le_left _ _).trans (min_le_right _ _))))
  have hy' := hg p (fun h => hp (Or.inr (Or.inr (Or.inr h)))) hx ho
    (hy.mono (hle ((min_le_right _ _).trans (min_le_left _ _))))
  have hyord : ((orderedKnots (linePath p) (c/t^4) M y m x j).card:ℝ) ≤
      (missedKnots y m x j).card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hlow : ((bandEdges (linePath p) (H/t^4) x j y m).card:ℝ) ≤ e/M*L*t := by
    refine (Nat.cast_le.mpr (hx.bandEdges_le hy.1 _ _)).trans ((hy.1.lowSites_le hx _ _).trans ?_)
    linarith only [hy']
  have hmul := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg M)
  rw [show (M:ℝ)*(e/M*L*t) = e*L*t by field_simp] at hmul
  have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hyA : ((missedKnots y m x j).card:ℝ) ≤
      (heightOff (linePath p) (A/t^4) y m x j).card + e*L*t := by
    refine hy'.trans (add_le_add (Nat.cast_le.mpr (card_le_card ?_)) ?_)
    · intro i hi
      obtain ⟨hi,k,hk,h₁,h₂,h₃⟩ := mem_filter.mp hi
      have hh : A ≤ H := by unfold H; exact le_add_of_nonneg_right (by positivity)
      exact mem_filter.mpr ⟨hi,k,hk,h₁,h₂,lt_of_le_of_lt
        (div_le_div_of_nonneg_right hh (by positivity)) h₃⟩
    gcongr
    exact div_le_self he.le hM'
  obtain ⟨hD',hH',hw⟩ := band_scale (X:=X)
    (N:=(bandWide (linePath p) (A/t^4) (s/t^2) (D/t^2) x j y m).card)
    hs ht hu (jump_units hu rfl).1 hL hD
    (show δ ≤ e*s^3/8 from (min_le_right _ _).trans (min_le_right _ _))
  have hw' := hw (hy.bandWide_le hx hf' (by positivity) hD')
  have hcnt := hx.band_count (D:=D/t^2) hy.1 ho (by positivity : 0 < c/t^4) hP
    (div_le_div_of_nonneg_right (show s ≤ a^2 from min_le_left _ _) (by positivity : 0 ≤ t^2))
    (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) hH' (a/t^2)
  have hcnt' := (Nat.cast_le (α:=ℝ)).mpr hcnt
  unfold M at hmul
  rw [Nat.cast_mul,Nat.cast_ofNat] at hmul
  push_cast at hcnt'
  have herr : 9*(e*L*t) = ε*L*t := by unfold e; ring
  linarith only [hord,hyord,hyA,hcnt',hd,hrim',hw',hshort,hwide,hmul,herr]

end OracleCount.GridCone
