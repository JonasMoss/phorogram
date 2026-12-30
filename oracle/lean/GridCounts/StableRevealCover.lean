module
public import GridCounts.StableRevealScale
public import GridCounts.StableVisitNoise
import Mathlib.Tactic

/-! # Routing deep crossings into exceptional cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The endpoint may depend on the reference route and retained observations.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : RevealPlan v} {p : Path × Path}

private theorem Route.reveal_bracket {p r : ℝ} (hx : Route S 0 r x j) (hl : 0 ≤ p) (hr : p < r) :
    ∃ v < j, x v ≤ p ∧ p < x (v+1) := by
  have h : p < x j := hx.right ▸ hr
  have ht : ∃ k, p < x k := ⟨j,h⟩
  have hj := Nat.find_min' ht h
  have hk := Nat.find_spec ht
  generalize he : Nat.find ht = k at hj hk
  cases k with
  | zero => exact (hk.not_ge (hx.left.trans_le hl)).elim
  | succ v => exact ⟨v,hj,le_of_not_gt (Nat.find_min ht (show v < Nat.find ht by omega)),hk⟩

def revealWindows (L D : ℝ) :=
  (range (⌊L/D⌋₊+1)).filter fun n : ℕ => 0 < (n:ℝ)*D ∧ n*D+2*D ≤ L

theorem Route.reveal_cover {D Q κ K : ℝ} {d : ℕ}
    (hu : 0 < u) (hD : 0 < D) (hQ : 2*D ≤ Q) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hN : (N:ℝ)*u ≤ η*D) (hv : v ≤ Q^3/4)
    (h₁ : (κ*√u + Q^2/4)^2 ≤ η/4*u)
    (h₂ : ((K+3)*√D)^2*(N*u) ≤ η/4*D^2)
    (hx : Route (latticeSites 0 u) 0 L x j) (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hi : i+2 ≤ d) (hd : d ≤ j)
    (hw : x (i+1)-x i ≤ s) (hw' : x (i+2)-x (i+1) ≤ s)
    (hl : 2*D ≤ x (i+1)-x i) (hr : 2*D ≤ x (i+2)-x (i+1))
    (hm : ¬ visitAvoid (latticeSites 0 u) 0 L (x (i+1)) 0 g (linePath p))
    (hrule : rule.test (latticeSites 0 u) (linePath p) (x (i+1)) (x d) x j)
    (hy : Route (latticeSites 0 u) 0 (x d) y m)
    (oy : BestPath (latticeSites 0 u) (fee (linePath p) id v) y m)
    (hnear : ∀ ⦃l : ℕ⦄, l < m → y l ≤ x (i+1) → x (i+1) ≤ y (l+1) →
        (∃ P : ℝ, |linePath p (y (l+1))-linePath p (y l)| ≤ P*|y (l+1)-y l| ∧ P*√D ≤ 1) ∧
        |splitChord (linePath p) (x (i+1)) (y l) (y (l+1)) - linePath p (x (i+1))| ≤ min (κ*√u) (√D))
    (hbad : ⌊x (i+1)/D⌋₊ ∉ (occupiedCells D x j).filter (visitCellNoise u D K (linePath p)) ∪
      (revealWindows L D).filter fun n : ℕ => p ∈ revealCell (latticeSites 0 u) L
        (n*D) (n*D+2*D) s g u (Q^2/4) η v N rule) :
    ∃ l ≤ m, |y l-x (i+1)| ≤ 2*Q := by
  have hij := hi.trans hd
  have hbj : i+1 ≤ j := by omega
  let n := ⌊x (i+1)/D⌋₊
  have hb := hx.site hbj
  have h₀ : (n:ℝ)*D ≤ x (i+1) :=
    (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg hb.2.1 hD.le))
  have h₃ : x (i+1) < n*D+D := by
    simpa [n,add_mul] using (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (x (i+1) / D))
  have h₄ : x i < n*D := by linarith only [h₃,hl,hD]
  have h₅ : n*D+2*D ≤ x (i+2) := by linarith only [h₀,hr]
  have ho : n ∈ occupiedCells D x j :=
    mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  have hn : n ∈ revealWindows L D := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hb.2.2 hD.le))),
      lt_of_le_of_lt (hx.site (show i ≤ j by omega)).2.1 h₄,h₅.trans (hx.site hij).2.2⟩
  obtain ⟨l,hk,hyl,hyr⟩ := hy.reveal_bracket hb.2.1 (hx.mono hbj hd (by omega))
  obtain ⟨⟨P,hslope,hp⟩,hclose⟩ := hnear hk hyl hyr.le
  by_contra! he
  have h₆ := he l hk.le
  have h₇ := he (l+1) hk
  rw [abs_of_nonpos (sub_nonpos.mpr hyl)] at h₆
  rw [abs_of_nonneg (sub_nonneg.mpr hyr.le)] at h₇
  apply hbad
  by_cases hnoise : visitCellNoise u D K (linePath p) n
  · exact mem_union_left _ (mem_filter.mpr ⟨ho,hnoise⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨hn,?_⟩)
  exact hx.reveal_deep hu hD hQ hη hη' hN hv h₁ h₂ ox hf hij rfl ⟨h₀,h₃⟩ h₄ h₅ hw hw' hm hrule
    (hx.site hd).2.2 hy oy hk (by linarith only [h₆,hQ]) (by linarith only [h₇,hQ])
    hslope hp hclose (le_of_not_gt fun h => hnoise ⟨_,⟨hb.1,h₀,h₃⟩,h⟩)

end OracleCount.GridCone
