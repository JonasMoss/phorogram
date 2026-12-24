module
public import HaarRisk.DictBase
public import HaarRisk.Price
import Mathlib.Tactic

/-! Local coding with a buffer. Stop encoding outside the priced interval.
A short child of an encoded split is near that interval by balance, even
when the child itself misses the interval. Only boundedly many long leaves
remain. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk AlmostSure
variable {f : ℝ → ℝ} {u v d η w l r : ℝ} {T : Tree}

def shortList (w : ℝ) (B : Bins) := B.filter fun e => e.2-e.1 < w

def pricedList (u v : ℝ) (B : Bins) := B.filter fun e => u ≤ e.1 ∧ e.1 < v

private theorem self_prune (T : Tree) : Prunes T T := by
  induction T with
  | leaf => exact .stop _
  | split t _ _ ih jh => exact .keep t ih jh

private theorem trim (hv : T.Valid η l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    (buffer : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < v → u < b → η*(b-a) < w →
      ∀ x ∈ Icc a b, d ≤ f x)
    (hroot : r-l < w → ∀ x ∈ Icc l r, d ≤ f x) :
    ∃ U : Tree, Prunes U T ∧ pricedList u v (T.bins l r) ⊆ U.bins l r ∧
      shortList w (U.bins l r) ⊆ T.bins l r ∧
      ∀ e ∈ shortList w (U.bins l r), ∀ x ∈ Icc e.1 e.2, d ≤ f x := by
  induction T generalizing l r with
  | leaf =>
    refine ⟨.leaf,.stop _,Finset.filter_subset _ _,Finset.filter_subset _ _,?_⟩
    intro e he
    obtain ⟨he,h⟩ := Finset.mem_filter.mp he
    obtain rfl := Finset.mem_singleton.mp he
    exact hroot h
  | split t L R ih jh =>
    by_cases hs : r-l < w
    · refine ⟨_,self_prune _,Finset.filter_subset _ _,Finset.filter_subset _ _,?_⟩
      intro e he x hx
      obtain ⟨ha,_,hb⟩ := hv.bins_part.proper e (Finset.mem_filter.mp he).1
      exact hroot hs x ⟨ha.trans hx.1,hx.2.trans hb⟩
    by_cases h : l < v ∧ u < r
    · rw [Tree.Valid] at hv
      have hbuf := buffer l r hl hr h.1 h.2
      obtain ⟨A,hA,hPA,hSA,hLA⟩ := ih hv.2.2.2.2.1 hl (hv.2.1.le.trans hr)
        (fun hw x hx => hbuf (hv.2.2.1.trans_lt hw) x ⟨hx.1,hx.2.trans hv.2.1.le⟩)
      obtain ⟨B,hB,hPB,hSB,hLB⟩ := jh hv.2.2.2.2.2 (hl.trans hv.1.le) hr
        (fun hw x hx => hbuf (hv.2.2.2.1.trans_lt hw) x ⟨hv.1.le.trans hx.1,hx.2⟩)
      refine ⟨.split t A B,.keep _ hA hB,?_,?_,?_⟩
      · simp only [Tree.bins,pricedList,Finset.filter_union]
        exact Finset.union_subset_union hPA hPB
      · simp only [Tree.bins,shortList,Finset.filter_union]
        exact Finset.union_subset_union hSA hSB
      intro e he
      rw [shortList,Tree.bins,Finset.filter_union] at he
      exact (Finset.mem_union.mp he).elim (hLA e) (hLB e)
    refine ⟨.leaf,.stop _,?_,?_,?_⟩
    · intro e he
      obtain ⟨he,hu,hv'⟩ := Finset.mem_filter.mp he
      obtain ⟨ha,hb,hc⟩ := hv.bins_part.proper e he
      exact (h ⟨ha.trans_lt hv',hu.trans_lt (hb.trans_le hc)⟩).elim
    · intro e he
      obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
      obtain rfl := Finset.mem_singleton.mp he
      exact (hs he').elim
    · simp [shortList,Tree.bins,hs]

theorem dict_local (hf : H1Density f) (hη : 0 < η) (hu : 0 < u) (huv : u < v)
    (hv : v < 1) (hd : 0 < d) (hfd : ∀ x ∈ Icc u v, d ≤ f x) :
    ∃ w : ℝ, 0 < w ∧ ∀ T : Tree, T.Valid η 0 1 →
    ∃ U : Tree, Prunes U T ∧ pricedList u v (T.bins 0 1) ⊆ U.bins 0 1 ∧
      shortList w (U.bins 0 1) ⊆ T.bins 0 1 ∧
      ∀ e ∈ shortList w (U.bins 0 1), ∀ x ∈ Icc e.1 e.2, d/2 ≤ f x := by
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) 1)
      hf.dens.cont.continuousOn) (d/2) (by positivity)
  refine ⟨min 1 (η*ρ),by positivity,fun T hT => trim hT le_rfl le_rfl ?_ ?_⟩
  · intro a b ha hb hav hub hw x hx
    have hlen := lt_of_mul_lt_mul_left (hw.trans_le (min_le_right _ _)) hη.le
    let y := max u (min x v)
    have hy : y ∈ Icc u v := ⟨le_max_left _ _,max_le huv.le (min_le_right _ _)⟩
    have hay : a ≤ y := le_max_of_le_right (le_min hx.1 hav.le)
    have hyb : y ≤ b := max_le hub.le ((min_le_left _ _).trans hx.2)
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨ha.trans hx.1,hx.2.trans hb⟩
    have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hu.le.trans hy.1,hy.2.trans hv.le⟩
    have hxy := h y hy' x hx' (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1,hx.2])
    rw [Real.dist_eq,ext_eq hx',ext_eq hy'] at hxy
    linarith [(abs_lt.mp hxy).2,hfd y hy]
  · intro hs
    exact False.elim (by linarith [min_le_left (1:ℝ) (η*ρ)])

theorem short_count {B : Bins} (hb : FreePartition B) (hw : 0 < w) :
    (B.card:ℝ) ≤ (shortList w B).card + 1/w := by
  let U := B.filter fun e => ¬ e.2-e.1 < w
  have h1 := (hb.integrate (n := 0) (fun _ => 0) (fun _ _ => 1) fun _ => continuous_const).2
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  have hu : (U.card:ℝ)*w ≤ 1 := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine (Finset.sum_le_sum (s := U) (f := fun _ => w) (g := fun e : ℝ × ℝ => e.2-e.1)
      (fun e he => not_lt.mp (Finset.mem_filter.mp he).2)).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e he _ => sub_nonneg.mpr (hb.proper e he).2.1.le)).trans_eq h1.symm
  have hc : ((shortList w B).card:ℝ) + U.card = B.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := B) (fun e : ℝ × ℝ => e.2-e.1 < w)
  linarith [(le_div_iff₀ hw).mpr hu]

end OracleCount.HaarRisk
