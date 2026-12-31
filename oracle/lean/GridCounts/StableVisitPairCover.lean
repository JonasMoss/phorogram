module
public import GridCounts.StableVisitCover
import Mathlib.Tactic

/-! # Covering visits on two samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Test the noise on the sample supplying the starts. A bound on changes
of increments transfers the drift estimate to the avoiding sample.
Its optimum only needs to predict heights at the selected starts.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem visit_pair_deep {u L D : ℝ} {x y : ℕ → ℝ} {j m i : ℕ}
    (hy : Route (latticeSites 0 u) 0 L y m) (hx : Route (latticeSites 0 u) 0 L x j)
    (hD : 0 < D) (hi : i < m) (hfar : ∀ s ≤ j, 3*D < |y i-x s|) :
    deepVisit D x j ⌊y i/D⌋₊ := by
  have hc : y i < x j := (hy.mono hi.le (le_refl m) hi).trans_eq (hy.right.trans hx.right.symm)
  have he : ∃ k, y i < x k := ⟨j,hc⟩
  have hj := Nat.find_min' he hc
  have hk := Nat.find_spec he
  generalize hf : Nat.find he = k at hj hk
  cases k with
  | zero => exact (hk.not_ge (hx.left.trans_le (hy.site hi.le).2.1)).elim
  | succ s =>
    have hl : x s ≤ y i := le_of_not_gt (Nat.find_min he (show s < Nat.find he by omega))
    have h₁ := hfar s (Nat.le_of_succ_le hj)
    have h₂ := hfar (s+1) hj
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h₁
    rw [abs_of_neg (sub_neg.mpr hk)] at h₂
    have hm := (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg (hy.site hi.le).2.1 hD.le))
    have hn := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (y i/D))
    exact ⟨s,hj,by linarith only [hn,h₁,hD],by linarith only [hm,h₂]⟩

theorem visit_pair_cover {u v L D P K η κ ε : ℝ} {p p' : Path × Path} {N l : ℕ}
    (hu : 0 < u) (hD : 0 < D) (hDu : D = l*u) (hp : P*√D ≤ 1)
    (h₁ : (κ*√u + D^2/4)^2 ≤ η/4*u) (h₂ : ((K+4)*√D)^2*(N*u) ≤ η/4*D^2)
    {y x : ℕ → ℝ} {m j : ℕ} (hy : Route (latticeSites 0 u) 0 L y m)
    (hx : Route (latticeSites 0 u) 0 L x j)
    (hb : BestPath (latticeSites 0 u) (fee (linePath p') id v) x j)
    (hslope : ∀ i ≤ j, ∀ r ≤ j, |linePath p' (x i)-linePath p' (x r)| ≤ P*|x i-x r|)
    {I : Finset ℕ} (hi : I ⊆ range m) (hfar : ∀ i ∈ I, ∀ s ≤ j, 3*D < |y i-x s|)
    (hheight : ∀ i ∈ I, |rampHeight (linePath p') x j (y i) - linePath p' (y i)| ≤
      min (κ*√u) (√D))
    (hshift : ∀ a ∈ latticeSites 0 u ∩ Icc 0 L, ∀ b ∈ latticeSites 0 u ∩ Icc 0 L,
      |(linePath p' a-linePath p' b)-(linePath p a-linePath p b)| ≤ √D)
    (hn : (((occupiedCells D y m).filter (visitCellNoise u D K (linePath p))).card:ℝ)
      ≤ ε/2/√D)
    {F : ℕ → Prop} (hc : (((range (⌊L/D⌋₊+1)).filter F).card:ℝ) ≤ ε/2/√D)
    (hdet : ∀ ⦃i : ℕ⦄ ⦃x : ℕ → ℝ⦄ ⦃j s : ℕ⦄ ⦃b : ℝ⦄, Route (latticeSites 0 u) 0 L x j →
      BestPath (latticeSites 0 u) (fee (linePath p') id v) x j → s < j →
      b ∈ latticeSites 0 u ∩ Icc 0 L → i*D ≤ b → b < i*D+D →
      x s + D ≤ i*D → i*D+2*D+D ≤ x (s+1) →
      (|splitChord (linePath p') b (x s) (x (s+1)) - linePath p' b| + D^2/4)^2 ≤ η/4*u →
      (splitChord (linePath p') (i*D+2*D) (x s) (x (s+1)) - linePath p' (i*D+2*D))^2*(N*u)
        ≤ η/4*D^2 → F i) :
    ((I.image fun i => ⌊y i/D⌋₊).card:ℝ) ≤ ε/√D := by
  let U := (occupiedCells D y m).filter (visitCellNoise u D K (linePath p))
  let V := (range (⌊L/D⌋₊+1)).filter F
  have hsub : (I.image fun i => ⌊y i/D⌋₊) ⊆ U ∪ V := by
    intro i hmem
    obtain ⟨r,hr,he⟩ := mem_image.mp hmem
    have hrm := mem_range.mp (hi hr)
    by_cases hn' : visitCellNoise u D K (linePath p) i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr
        ⟨r,mem_range.mpr (Nat.lt_succ_of_le hrm.le),he⟩,hn'⟩)
    have hsite := hy.site hrm.le
    have hleft : (i:ℝ)*D ≤ y r := by
      rw [← he]
      exact (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg hsite.2.1 hD.le))
    have hright : y r < i*D+D := by
      rw [← he]
      simpa [add_mul] using (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (y r / D))
    refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩)
    · rw [← he]
      exact Nat.floor_mono (div_le_div_of_nonneg_right hsite.2.2 hD.le)
    have hd : deepVisit D x j i := he ▸ visit_pair_deep hy hx hD hrm (hfar r hr)
    obtain ⟨s,hs,hl,hr'⟩ := hd
    have h := hheight r hr
    rw [hx.rampHeight_chord _ hs (by linarith : x s ≤ y r) (by linarith)] at h
    obtain ⟨h,h'⟩ := le_min_iff.mp h
    refine hdet hx hb hs hsite hleft hright hl hr' ?_ ?_
    · exact (pow_le_pow_left₀ (by positivity) (add_le_add_left h _) 2).trans h₁
    have hloc : i*D+2*D ∈ latticeSites 0 u ∩ Icc 0 L := by
      refine ⟨⟨((i:ℤ)+2)*l,?_⟩,by positivity,by linarith only [hr',hD,(hx.site hs).2.2]⟩
      rw [hDu]
      push_cast
      ring
    have hnoise : |linePath p (i*D+2*D) - linePath p (y r)| ≤ K*√D :=
      le_of_not_gt fun e => hn' ⟨y r,⟨hsite.1,hleft,hright⟩,e⟩
    have hnoise' : |linePath p' (i*D+2*D) - linePath p' (y r)| ≤ (K+1)*√D := by
      have hdiff := hshift _ hloc _ hsite
      rw [abs_le] at hdiff hnoise ⊢
      constructor <;> linarith only [hdiff,hnoise]
    have he' := visit_drift hD hl hr' hleft hright (hslope _ hs _ hs.le) hp h' hnoise'
    rw [show K+1+3 = K+4 by ring] at he'
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h₂
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) he' 2)
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le U V))
  rw [Nat.cast_add] at h
  exact h.trans ((add_le_add hn hc).trans_eq (by ring))

end OracleCount.GridCone
