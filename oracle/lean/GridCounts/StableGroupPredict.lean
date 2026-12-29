module
public import GridCounts.StableGroup
public import GridCounts.StableSlideDirections
import Mathlib.Tactic

/-! # Predicting the outgoing slope after a group of rival knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The first knot locates the test cell. The last knot lies in the same
optimal bin, so we can still use its crossing slope for the prediction.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem group_bracket {S : Set ℝ} {r b ρ : ℝ} {j m i : ℕ} {x y : ℕ → ℝ}
    (hb : 0 < b) (hr : 0 < ρ) (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (hi : i+2 ≤ m) (hgap : ∀ n ≤ j, x n ∉ Set.Ioo (y (i+1)-b) (y (i+1)+ρ)) :
    ∃ k < j, x k ≤ y (i+1)-b ∧ y (i+1)+ρ ≤ x (k+1) := by
  have hmiss : i ∈ missedKnots y m x j := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),hi,?_⟩
    rintro ⟨k,hk,he⟩
    exact hgap k hk ⟨by linarith only [hb,he],by linarith only [hr,he]⟩
  obtain ⟨k,hk,hl,hu⟩ := hx.missing_bracket hy hmiss
  exact ⟨k,hk,le_of_not_gt fun h => hgap k hk.le ⟨h,by linarith only [hl,hr]⟩,
    le_of_not_gt fun h => hgap _ hk ⟨by linarith only [hu,hb],h⟩⟩

theorem groupAlt.predict {S T : Set ℝ} {r D b B ρ h L C H s P : ℝ}
    {M j m : ℕ} {w : Path × Path} {x y : ℕ → ℝ}
    (hf : (S ∩ Icc 0 r).Finite) (hu : uniqueFirst S (fee (linePath w) id 0))
    (hx : Route S 0 r x j) (hb : BestPath S (fee (linePath w) id 0) x j)
    (hy : Route S 0 r y m) (ho : BestPath T (fee (linePath w) id 0) y m)
    (hlip : ∀ i ≤ m, ∀ k ≤ m, |linePath w (y i)-linePath w (y k)| ≤ P*|y i-y k|)
    (hs : 0 < s) (hp : 0 < P) (hC : 0 < C) (hH : H ≤ D^2)
    (hh : 0 < h) (h₁ : 3*h ≤ b) (h₂ : 0 < L) (h₃ : L ≤ ρ) (h₄ : L ≤ D)
    (hB : B ≤ L/4) (hd : D ≤ 1) (hd' : D ≤ (1/(P+1))^2) :
    let v (k : ℕ) := slidePredict S r D (k*h) (k*h+L)
    groupAlt (linePath w) D b B ρ C H s M x j y m ⊆
      (slideLabels C).biUnion fun a => groupTest D h L (fun i W => v i W + a) w H s M x j y m := by
  intro v i hi
  obtain ⟨hi,k,hik,hkm,ha,hwidth,ha',hw,hgap,a,f,c,d,hpair,hc,hdm,hM,hspan⟩ := mem_filter.mp hi
  have hD := h₂.trans_le h₄
  obtain ⟨n,hn,hl,hr⟩ := group_bracket (by linarith only [hh,h₁]) (h₂.trans_le h₃)
    hx hy (by omega) hgap
  let p := y (i+1)
  let z := slideIndex h p*h
  let σ := edgeSlope (linePath w) (y (k+1)) (y (k+2))
  let τ := edgeSlope (linePath w) (x n) (x (n+1))
  have h₀ := (hy.site (show i ≤ m by omega)).2.1
  have hpos : 3*h ≤ p := by unfold p; linarith only [h₁,ha,h₀]
  have hz : p-b ≤ z ∧ z ≤ p := slideIndex_interval hh hpos h₁
  have hdir : v (slideIndex h p) (outsideTrace z (z+L) w) = ⌊8*τ/D⌋ :=
    slidePredict_eq hf hu hx hb (lt_add_of_pos_right z h₂) hn (hl.trans hz.1)
      ((add_le_add hz.2 h₃).trans hr)
  have hsec : |σ-τ| ≤ (4*C+4)*D := by
    have hle := hy.mono.monotoneOn (show i+1 ≤ m by omega) (show k+1 ≤ m by omega) (by omega)
    refine (hpair.slope_le hs hx hb hy ho (hc.trans hik) hdm hn
      (by linarith only [hl,h₁,hh,hle]) (by linarith only [hr,h₂,h₃,hwidth,hB]) hw hD).trans ?_
    have he : 2*H/D ≤ 2*D := (div_le_iff₀ hD).mpr (by linarith only [hH])
    linarith only [hspan,he,hD,mul_pos hC hD]
  have hσ : |σ| ≤ P := by
    unfold σ edgeSlope
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_pos.mpr (hy.inc (k+1) hkm)).ne')).mpr
      (hlip _ hkm _ (by omega))
  refine mem_biUnion.mpr ⟨_,mem_slideLabels hD hsec,mem_filter.mpr
    ⟨hi,k,hik,hkm,h₁.trans ha,hwidth.trans hB,ha',hw,?_,?_,a,f,c,d,hpair,hc,hdm,hM⟩⟩
  · let e := v (slideIndex h p) (outsideTrace z (z+L) w) + (⌊8*σ/D⌋ - ⌊8*τ/D⌋)
    change |slideDir D e| * √L ≤ 1 ∧ σ ∈ slideBand D e
    have he : e = ⌊8*σ/D⌋ := by unfold e; rw [hdir]; abel
    rw [he]
    exact ⟨slideDir_small hD h₄ hp hσ hd hd',slideBand_cover hD σ⟩
  intro t ht hmem
  exact hgap t ht ⟨by linarith only [h₁,hmem.1],by linarith only [h₃,hmem.2]⟩

end OracleCount.GridCone
