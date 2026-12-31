module
public import GridCounts.StableTollEdgeStarts
public import GridCounts.StableTollSweep
import Mathlib.Tactic

/-! # A large split loss marks a time cell or a costly splice

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Insert a signed minimizer into the reference. At the left endpoint
the height difference vanishes, so a local oscillation suffices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v γ H P d e : ℝ} {W : ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m a b i k K : ℕ}

def tollOverlapFails (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v P e : ℝ) :=
  (range j).filter fun a => a+K ≤ j ∧ ∃ i, a ≤ i ∧ i < a+K ∧ e ≤ x (i+1)-x i ∧
    P < tollOverlap S W x a i (a+K) v

theorem Route.toll_overlap_off (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hd : 0 < d) (hγ : 0 < γ)
    (hp : 0 < P) (hv : v ≤ P/2) (hh : 16*(4096*H)^2 ≤ P*e)
    (ha : a ∈ tollOverlapFails S W x j K v P e)
    (hw : a ∉ wideStarts d K x j) (hb : tollLocalBend S W x a (a+K) v ≤ γ) :
    a ∈ tollEdgeStarts (rampOff S r γ H d W) x j K d e := by
  obtain ⟨ha,hj,i,hai,hi,hwi,ho⟩ := mem_filter.mp ha
  have hl : x (a+K)-x a ≤ d := by
    exact le_of_not_gt fun hn => hw (mem_filter.mpr
      ⟨ha,a,a+K,by omega,by omega,by omega,hj,by omega,hn⟩)
  suffices hg : a ∈ rampStarts (rampOff S r γ H d W) d x j from
    hx.toll_edge_mem hg hl hj hai hi hwi
  by_contra hn
  have hsep (k) (hk : k ∈ rampOff S r γ H d W) : x a < k*d-d ∨ ((k:ℝ)+2)*d < x a :=
    or_iff_not_imp_right.mpr fun h => lt_of_not_ge fun h' =>
      hn (mem_filter.mpr ⟨ha,k,hk,h',le_of_not_gt h⟩)
  have ha' := mem_range.mp ha
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (hx.site ha'.le).2.1 (hx.site hj).2.2))
  obtain ⟨y,m,h₁,h₂,oy⟩ := finite_best_path (fee W id v)
    (hx.mem _ ha'.le) (hx.mem _ hj) (hx.mono ha'.le hj (hai.trans_lt hi)) hf
  have hy := oy.route h₁ h₂
  obtain ⟨z,hz,he⟩ := hx.toll_local_near hs ox (hai.trans hi.le) hj hy
    (v:=v) (H:=0) (γ:=γ) (by rw [hy.optimum_cost hf oy,add_zero]) (by simpa using hb)
  have hx' : turnNear S 0 r γ W x j :=
    ⟨hx,(hx.optimum_cost hs ox).trans_le (le_add_of_nonneg_right hγ.le)⟩
  refine ho.not_ge (hx.toll_overlap_close hs ox hai hi hj hy oy hz.1 (Nat.le_add_right ..) he
    hp hv (hh.trans (mul_le_mul_of_nonneg_left hwi hp.le)) ?_)
  intro p ht
  have hpt := (hx.mono.monotoneOn ha'.le (hi.le.trans hj) hai).trans ht.1
  have hpt' := ht.2.trans (hx.mono.monotoneOn (hi.trans_le hj) hj hi)
  have h₃ := hx'.ramp_adjacent hz hd (hx.site ha'.le).2.1 (hx.site ha'.le).2.2 hsep
    (p:=p) (q:=x a) ⟨(hx.site ha'.le).2.1.trans hpt,hpt'.trans (hx.site hj).2.2⟩
    (hx.site ha'.le).2 (by rw [abs_of_nonneg (sub_nonneg.mpr hpt)]; linarith only [hpt',hl])
    (by simpa using hd.le)
  have he' : z a = x a := by simpa using (he 0 (Nat.zero_le m)).trans h₁
  have h₄ := hz.1.rampHeight_knot W (by omega : a ≤ a+m+(j-(a+K)))
  rw [he'] at h₄
  rwa [hx.rampHeight_knot W ha'.le,h₄,sub_self,sub_zero] at h₃

theorem Route.toll_overlap_count (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hK : 0 < K)
    (hd : 0 < d) (he : 0 < e) (hγ : 0 < γ)
    (hp : 0 < P) (hv : v ≤ P/2) (hh : 16*(4096*H)^2 ≤ P*e) :
    ((tollOverlapFails S W x j K v P e).card:ℝ) ≤
      (wideStarts d K x j).card + ((rampOff S r γ H d W).card:ℝ)*(4*d/e*K) +
        tollSweepBend S W x j K v / γ := by
  let B i := tollLocalBend S W x i (min (i+K) j) v
  let I := (range j).filter fun i => γ < B i
  let J := tollEdgeStarts (rampOff S r γ H d W) x j K d e
  have hc : (I.card:ℝ) ≤ tollSweepBend S W x j K v / γ := by
    apply (le_div_iff₀ hγ).mpr
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (b:=∑ i ∈ I, B i) (sum_le_sum fun i hi => (mem_filter.mp hi).2.le) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ hi _ =>
      hx.toll_local_bend_nonneg hs ox (lt_min (Nat.lt_add_of_pos_right hK) (mem_range.mp hi))
        (min_le_right ..) _
  have hsub : tollOverlapFails S W x j K v P e ⊆ wideStarts d K x j ∪ J ∪ I := by
    intro a ha
    obtain ⟨ha',hj,_⟩ := mem_filter.mp ha
    refine mem_union.mpr (or_iff_not_imp_right.mpr fun hn => mem_union.mpr
      (or_iff_not_imp_left.mpr fun hw => hx.toll_overlap_off hs ox hd hγ hp hv hh ha hw ?_))
    have hle : B a ≤ γ := le_of_not_gt fun h => hn (mem_filter.mpr ⟨ha',h⟩)
    simpa only [B,min_eq_left hj] using hle
  have hcard := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)))
  rw [Nat.cast_add,Nat.cast_add] at hcard
  exact hcard.trans (add_le_add (add_le_add le_rfl (hx.toll_edge_starts hd he _ _)) hc)

end OracleCount.GridCone
