module

public import GridH1.RecursiveTube
public import GridH1.FittedTube
public import GridH1.StopCell

/-! From a sparse set of visited dyadic cells to an upper bound on the
number of small-drift sites. The selected cells can depend on the fit. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {n G N : ℕ} {H E δ L C Z T lam : ℝ} {S W : Finset ℕ}
  {f g : ℝ → ℝ} {X : Fin n → ℝ} {P : Bins}

private def nextCells (N : ℕ) (W : Finset ℕ) :=
  (W ∪ W.image (fun i => i+1)).filter fun i => i < 2^N

private theorem next_nodes (N : ℕ) (W : Finset ℕ) :
    nodes N (nextCells N W) ≤ 2*nodes N W := by
  unfold nodes
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let A := W.image fun l => l/2^i
  have sub : ((nextCells N W).image fun l => l/2^i) ⊆ A ∪ A.image (fun k => k+1) := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hk).1 with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    have h0 : 0 < 2^i := by positivity
    have hj' : j/2^i ∈ A := Finset.mem_image_of_mem _ hj
    have lo : j/2^i ≤ (j+1)/2^i := Nat.div_le_div_right (Nat.le_succ j) (c := 2^i)
    have hi : (j+1)/2^i ≤ j/2^i+1 := by
      have t := Nat.div_le_div_right (show j+1 ≤ j+2^i by omega) (c := 2^i)
      rwa [Nat.add_div_right _ h0] at t
    rcases lo.eq_or_lt with h|h
    · rw [← h]; exact Finset.mem_union_left _ hj'
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hj',by omega⟩)
  rw [two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add le_rfl Finset.card_image_le))

private theorem next_cover {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x ≤ 1)
    (close : x ≤ y + width N) (mem : cellOf N y ∈ W) :
    cellOf N x ∈ nextCells N W := by
  have xp := hy.trans hyx
  refine Finset.mem_filter.mpr ⟨?_,cellOf_lt xp hx⟩
  have lo := cellOf_mono N hyx.le
  have h := mul_le_mul_of_nonneg_right close (by positivity : (0:ℝ) ≤ 2^N)
  rw [add_mul,show width N * 2^N = 1 by unfold width; rw [← mul_pow]; norm_num] at h
  have hi : (cellOf N x:ℝ) < (cellOf N y:ℝ)+1+1 := by
    linarith [(cellOf_spec (N := N) xp).1,(cellOf_spec (N := N) hy).2]
  have hi' : cellOf N x < cellOf N y+1+1 := by exact_mod_cast hi
  rcases lo.eq_or_lt with e|e
  · rw [← e]; exact Finset.mem_union_left _ mem
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,mem,by omega⟩)

/-- One deterministic reduction for edge, interior and small-denominator sites. -/
theorem recursive_sites (hf : PosDens f g lam) (ht : 0 < T) (hn : (n:ℝ) = T^3)
    (hg : 0 < G) (fit : GridFit f X G P)
    (hh : 1 ≤ H) (mesh : (n:ℝ)*(lam/G) ≤ H) (spacing : lam/G ≤ width N)
    (valid : ∀ i ∈ S, 0 < i ∧ i < G)
    (hit : ∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H)
    (budget : (n:ℝ)/H ≤ L ∨ (0 ≤ L ∧ ∀ i < G, before (times f X) (gridTime f G i+lam/G) -
      before (times f X) (gridTime f G i) ≤ H))
    (hc : 1 ≤ C)
    (tree : ∀ (v : ℝ → ℝ) (E : ℝ), HasEnergyOn v 0 1 E →
        ∀ W : Finset ℕ, (∀ l ∈ W, l < 2^N) → ∀ r : ℕ,
        ∑ i ∈ W, tubeTime n (times f X) v (3*H) (left N i) (width N) ≤
          (Z + 8*4^r*(nodes N W:ℝ) + 48*(3/4)^r*E)*(C*tubeScale n (3*H) (width N)))
    (r : ℕ) :
    let W := S.image fun i => cellOf N (gridTime f G i)
    let E := n*lossOf f X P/lam
    (S.card:ℝ)*(lam/G) ≤
      (Z + 16*4^r*(nodes N W:ℝ) + 48*(3/4)^r*E)*(C*tubeScale n (3*H) (width N)) +
        (E+L)*(lam/G) := by
  intro W E
  obtain ⟨v,ev,eq⟩ := fitted_drift_curve hf ht hn fit.1 X
  have sep := gridTime_separated hf hg (fun i hi => (valid i hi).2)
  have hits (i) (hi : i ∈ S) : |before (times f X) (gridTime f G i) -
      n*gridTime f G i - √(n:ℝ)*v (gridTime f G i)| ≤ H := by
    unfold gridTime
    rw [eq _ ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast (valid i hi).2.le)⟩]
    exact hit i hi
  have vd : ∀ i ∈ nextCells N W, i < 2^N := fun _ hi => (Finset.mem_filter.mp hi).2
  have cover : ∀ i ∈ S, ∀ x ∈ Ioc (gridTime f G i) (gridTime f G i+lam/G),
      cellOf N x ∈ nextCells N W := by
    intro i hi x hx
    have yi : 0 < gridTime f G i := by
      have ip := (valid i hi).1
      exact prim_zero.symm.le.trans_lt (hf.strict (show 0 < (i:ℝ)/G by positivity))
    exact next_cover yi hx.1 (hx.2.trans (sep.stop i hi))
      (hx.2.trans (add_le_add le_rfl spacing)) (Finset.mem_image_of_mem _ hi)
  have vol := sep.volume_budget rfl hh mesh ev hits vd cover
    (budget.imp_right fun b => ⟨b.1,fun i hi => b.2 i (valid i hi).2⟩)
  have hp : 0 < H := by linarith
  have cp : 0 < C := by linarith
  refine vol.trans (add_le_add ((tree v E ev _ vd r).trans ?_) le_rfl)
  refine mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl ?_) le_rfl)
    (by unfold tubeScale; positivity)
  have b : (nodes N (nextCells N W):ℝ) ≤ 2*(nodes N W:ℝ) := by exact_mod_cast next_nodes N W
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 4^r)]

end OracleCount.GridH1
