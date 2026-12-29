module
public import GridCounts.TieEnvelope
public import GridCounts.TieValue
public import GridCounts.TieGap
import Mathlib.Tactic

/-! # Varying a single height in natural units

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
A displacement z in natural units adds z/T² to the cumulative
mass at p. The physical cutoff is w/T, giving curvature at least
1/w in the quadratic coefficient on either side.
-/

open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r p d ε w T a b : ℝ} {n : ℕ} {M q : ℝ → ℝ}

theorem tie_slice (hs : (S ∩ Icc l r).Finite) (hw : 0 < w) (hε : 0 ≤ ε)
    (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (A B D E : ℝ → ℝ)
    (haway : ∀ z, AwayEq S l r p (F z) G)
    (hl : ∀ i ∈ leftSites hs p d, 1/w ≤ A i ∧ ∀ z, F z i p = A i*z^2+B i*z+G i p)
    (hr : ∀ i ∈ rightSites hs p d, 1/w ≤ D i ∧ ∀ z, F z p i = D i*z^2+E i*z+G p i) :
    volume {z | SiteTie S l r p d ε (F z)} ≤ ENNReal.ofReal
      (2*(((leftSites hs p d).card:ℝ)+(rightSites hs p d).card)*(4*√(ε*w))) := by
  by_cases h : {z | SiteTie S l r p d ε (F z)}.Nonempty
  · obtain ⟨z₀,h₀⟩ := h
    obtain ⟨hp,hsl,hsr,hL,hR⟩ := SiteTie.sites h₀ hs
    let C i := segmentValue S l i G + G i p
    let H i := G p i + segmentValue S i r G
    refine tie_envelope hL hR A B C D E H
      (v := sInf (routeCosts S l r (avoiding p) G)) hw hε ?_ ?_
    · intro i hi j hj
      exact (show 2/w = 1/w+1/w by ring).trans_le (add_le_add (hl _ hi).1 (hr _ hj).1)
    intro z hz i hi j hj h₁ h₂
    have he₁ (u) (hu : u ∈ leftSites hs p d) :
        A u*z^2+B u*z+C u = segmentValue S l u G + F z u p := by
      rw [(hl _ hu).2]
      unfold C
      ring
    have he₂ (u) (hu : u ∈ rightSites hs p d) :
        D u*z^2+E u*z+H u = F z p u + segmentValue S u r G := by
      rw [(hr _ hu).2]
      unfold H
      ring
    have hgap := hz.2.2
    rw [(haway z).avoid,through_min (haway z) hs hsl hsr hp hi hj] at hgap
    · rwa [he₁ i hi,he₂ j hj]
    · intro u hu
      rw [← he₁ i hi,← he₁ u hu]
      exact h₁ u hu
    · intro u hu
      rw [← he₂ j hj,← he₂ u hu]
      exact h₂ u hu
  rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
  exact bot_le

private theorem tie_bin_shift (ht : 0 < T) (hn : T^3 = (n:ℝ)) (hq : Continuous q)
    (hab : a < b) {N : ℝ → ℝ} {z : ℝ} (he : N b - M b - (N a - M a) = z/T^2) :
    tieFee n N q a b = 1/(T*(b-a))*z^2 +
      2*T*(chordSlope M a b - binMean q a b)*z + tieFee n M q a b := by
  have hc := cost_bin_change M N hab hq.continuousOn
  dsimp only at hc
  rw [he] at hc
  rw [tieFee,tieFee,← hn,sub_eq_iff_eq_add.mp hc]
  have := (sub_pos.mpr hab).ne'
  field_simp
  ring

theorem tie_height_volume (hs : (S ∩ Icc l r).Finite)
    (ht : 0 < T) (hn : T^3 = (n:ℝ)) (hw : 0 < w) (hε : 0 ≤ ε)
    (hq : Continuous q) (N : ℝ → ℝ → ℝ) (M : ℝ → ℝ)
    (hN : ∀ z a, N z a = M a + if a=p then z/T^2 else 0) :
    volume {z | SiteTie S l r p (w/T) ε (tieFee n (N z) q)} ≤ ENNReal.ofReal
      (2*(((leftSites hs p (w/T)).card:ℝ)+(rightSites hs p (w/T)).card)*(4*√(ε*w))) := by
  refine tie_slice hs hw hε _ (tieFee n M q) (fun a => 1/(T*(p-a)))
    (fun a => 2*T*(chordSlope M a p - binMean q a p)) (fun b => 1/(T*(b-p)))
    (fun b => -(2*T*(chordSlope M p b - binMean q p b))) ?_ ?_ ?_
  · intro z a _ b _ _ ha hb
    simp only [tieFee,histogramFee,hN,ite_eq_right ha,ite_eq_right hb,add_zero]
  · intro a ha
    obtain ⟨_,hap,hd⟩ := Finset.mem_filter.mp ha
    refine ⟨one_div_le_one_div_of_le (mul_pos ht (sub_pos.mpr hap))
      ((le_div_iff₀' ht).mp hd),fun z => tie_bin_shift ht hn hq hap ?_⟩
    simp [hN,hap.ne]
  · intro b hb
    obtain ⟨_,hpb,hd⟩ := Finset.mem_filter.mp hb
    refine ⟨one_div_le_one_div_of_le (mul_pos ht (sub_pos.mpr hpb))
      ((le_div_iff₀' ht).mp hd),?_⟩
    intro z
    rw [tie_bin_shift (M := M) (z := -z) ht hn hq hpb (by simp [hN,hpb.ne',neg_div])]
    ring

end OracleCount.GridCone
