module
public import GridCounts.StableSlideLabels
public import GridCounts.StableSlidePredict
public import GridCounts.StableSlideSecant
import Mathlib.Tactic

/-! # Using the exact optimum to predict a rival's slope

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The optimum avoids the test cell. Its crossing edge can therefore be read from the exterior trace. Two returns at bounded distance restrict the difference of the slopes to a fixed number of rounding intervals.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem isolatedAlt.predict {S T : Set ℝ} {r D b ρ h L C H s P : ℝ}
    {M j m : ℕ} {w : Path × Path} {x y : ℕ → ℝ}
    (hf : (S ∩ Icc 0 r).Finite) (hu : uniqueFirst S (fee (linePath w) id 0))
    (hx : Route S 0 r x j) (hb : BestPath S (fee (linePath w) id 0) x j)
    (hy : Route S 0 r y m) (ho : BestPath T (fee (linePath w) id 0) y m)
    (hlip : ∀ i ≤ m, ∀ k ≤ m, |linePath w (y i)-linePath w (y k)| ≤ P*|y i-y k|)
    (hs : 0 < s) (hp : 0 < P) (hC : 0 < C) (hH : H ≤ D^2)
    (hh : 0 < h) (h₁ : 3*h ≤ b) (h₂ : 0 < L) (h₃ : L ≤ ρ) (h₄ : L ≤ D)
    (hd : D ≤ 1) (hd' : D ≤ (1/(P+1))^2) :
    let v (k : ℕ) := slidePredict S r D (k*h) (k*h+L)
    isolatedAlt (linePath w) D b ρ C H s M x j y m ⊆
      (slideLabels C).biUnion fun a => slideAlt D h L (fun i W => v i W + a) w H s M x j y m := by
  intro v i hi
  have hD := h₂.trans_le h₄
  obtain ⟨k,hk,hl,hr⟩ := isolatedAlt.bracket (by linarith only [hh,h₁]) (h₂.trans_le h₃) hx hy hi
  obtain ⟨hi,him,ha,ha',hw,hgap,a,f,c,d,hpair,hc,hdm,hM,hspan⟩ := mem_filter.mp hi
  let p := y (i+1)
  let z := slideIndex h p*h
  let σ := edgeSlope (linePath w) p (y (i+2))
  let τ := edgeSlope (linePath w) (x k) (x (k+1))
  have h₀ := (hy.site (show i ≤ m by omega)).2.1
  have hpos : 3*h ≤ p := by unfold p; linarith only [h₁,ha,h₀]
  have hz : p-b ≤ z ∧ z ≤ p := slideIndex_interval hh hpos h₁
  have hdir : v (slideIndex h p) (outsideTrace z (z+L) w) = ⌊8*τ/D⌋ :=
    slidePredict_eq hf hu hx hb (lt_add_of_pos_right z h₂) hk (hl.trans hz.1)
      ((add_le_add hz.2 h₃).trans hr)
  have hsec : |σ-τ| ≤ (4*C+4)*D := by
    refine (hpair.slope_le hs hx hb hy ho hc hdm hk
      (by linarith only [hl,h₁,hh]) (by linarith only [hr,h₂,h₃]) hw hD).trans ?_
    have he : 2*H/D ≤ 2*D := (div_le_iff₀ hD).mpr (by linarith only [hH])
    linarith only [hspan,he,hD,mul_pos hC hD]
  have hσ : |σ| ≤ P := by
    unfold σ edgeSlope p
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_pos.mpr (hy.inc (i+1) him)).ne')).mpr
      (hlip _ him _ (by omega))
  refine mem_biUnion.mpr ⟨_,mem_slideLabels hD hsec,mem_filter.mpr
    ⟨hi,him,?_,?_,a,f,c,d,hpair,hc,hdm,hM⟩⟩
  · refine ⟨h₁.trans ha,ha',hw,?_⟩
    let e := v (slideIndex h p) (outsideTrace z (z+L) w) + (⌊8*σ/D⌋ - ⌊8*τ/D⌋)
    change |slideDir D e| * √L ≤ 1 ∧ σ ∈ slideBand D e
    have he : e = ⌊8*σ/D⌋ := by unfold e; rw [hdir]; abel
    rw [he]
    exact ⟨slideDir_small hD h₄ hp hσ hd hd',slideBand_cover hD σ⟩
  intro n hn hmem
  exact hgap n hn ⟨by linarith only [h₁,hmem.1],by linarith only [h₃,hmem.2]⟩

theorem gentleAlt.predict {S T : Set ℝ} {r D b ρ h L C H s P : ℝ}
    {M j m : ℕ} {w : Path × Path} {x y : ℕ → ℝ}
    (hf : (S ∩ Icc 0 r).Finite) (hu : uniqueFirst S (fee (linePath w) id 0))
    (hx : Route S 0 r x j) (hb : BestPath S (fee (linePath w) id 0) x j)
    (hy : Route S 0 r y m) (ho : BestPath T (fee (linePath w) id 0) y m)
    (hlip : ∀ i ≤ m, ∀ k ≤ m, |linePath w (y i)-linePath w (y k)| ≤ P*|y i-y k|)
    (hs : 0 < s) (hp : 0 < P) (hC : 0 < C) (hH : H ≤ D^2)
    (hh : 0 < h) (h₁ : 3*h ≤ b) (h₂ : 0 < L) (h₃ : L ≤ ρ) (h₄ : L ≤ D)
    (hd : D ≤ 1) (hd' : D ≤ (1/(P+1))^2) :
    let v (k : ℕ) := slidePredict S r D (k*h) (k*h+L)
    gentleAlt (linePath w) D b ρ C H s M x j y m ⊆
      (slideLabels C).biUnion fun a => slideAlt D h L (fun i W => v i W + a) w H s M x j y m := by
  intro v i hi
  exact isolatedAlt.predict hf hu hx hb hy ho hlip hs hp hC hH hh h₁ h₂ h₃ h₄ hd hd'
    (mem_filter.mp hi).1

end OracleCount.GridCone
