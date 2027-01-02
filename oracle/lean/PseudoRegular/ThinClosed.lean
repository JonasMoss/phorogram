module

public import PseudoRegular.ThinStride
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Tactic

/-! # Closedness of finite traces of regular subdivisions -/

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Z : ℕ → Compacts ℝ} {K : Compacts ℝ}
    {x y c d : ℕ → ℝ} {X Y C D : ℝ}

private theorem stride_dense_closed (hZ : Tendsto Z atTop (𝓝 K))
    (hd : Tendsto d atTop (𝓝 D)) (t : ℝ)
    (h : ∀ᶠ i in atTop, ∃ u ∈ Z i, u ≤ t ∧ t ≤ u + d i) :
    ∃ u ∈ K, u ≤ t ∧ t ≤ u + D := by
  classical
  choose! u hu using (show ∀ i : ℕ, (∃ v ∈ Z i, v ≤ t ∧ t ≤ v + d i) →
    ∃ v ∈ Z i, v ≤ t ∧ t ≤ v + d i from fun _ hv => hv)
  have he : ∀ᶠ i in atTop, u i ∈ Z i ∧ u i ≤ t ∧ t ≤ u i + d i :=
    h.mono fun i hi => hu i hi
  have hb : ∀ᶠ i in atTop, u i ∈ Icc (t-(D+1)) t := by
    filter_upwards [he,hd.eventually_lt_const (lt_add_one D)] with i hi hi'
    exact ⟨by linarith [hi.2.2],hi.2.1⟩
  obtain ⟨w,hw,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have ht := hφ.tendsto_atTop
  have he' := ht.eventually he
  exact ⟨w,Compacts.isClosed_setOfPred_mem.mem_of_tendsto
    (hlim.prodMk_nhds (hZ.comp ht)) (he'.mono fun _ hi => hi.1),hw.2,
    le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.add (hd.comp ht))
      (he'.mono fun _ hi => hi.2.2)⟩

/-- Passage to limits preserves the dense covering condition even if the
step lengths approach zero. -/
theorem thinStride_closed (r : Bool) (hZ : Tendsto Z atTop (𝓝 K))
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (hd : Tendsto d atTop (𝓝 D))
    (h : ∀ i, ThinStride r (Z i) (x i) (y i) (d i)) :
    ThinStride r K X Y D where
  left := Compacts.isClosed_setOfPred_mem.mem_of_tendsto (hx.prodMk_nhds hZ)
    (Eventually.of_forall fun i => (h i).left)
  right := Compacts.isClosed_setOfPred_mem.mem_of_tendsto (hy.prodMk_nhds hZ)
    (Eventually.of_forall fun i => (h i).right)
  nonneg := le_of_tendsto_of_tendsto' tendsto_const_nhds hd fun i => (h i).nonneg
  bound := le_of_tendsto_of_tendsto' (hx.add hd) hy fun i => (h i).bound
  mode := fun hr => tendsto_nhds_unique_of_eventuallyEq (hx.add hd) hy
    (Eventually.of_forall fun i => (h i).mode hr)
  next := by
    intro j hj
    have hi := (hx.add (hd.const_mul (j:ℝ))).eventually_lt hy hj
    have he := hi.mono fun i hi => (h i).next j hi
    have ht := hx.add (hd.const_mul (j+1:ℝ))
    exact ⟨Compacts.isClosed_setOfPred_mem.mem_of_tendsto (ht.prodMk_nhds hZ)
      (he.mono fun _ hn => hn.1), le_of_tendsto_of_tendsto ht hy (he.mono fun _ hn => hn.2)⟩
  dense := by
    intro t hl hr
    apply stride_dense_closed hZ hd
    filter_upwards [hx.eventually_lt_const hl,hy.eventually_const_lt hr] with i h1 h2
    exact (h i).dense t h1 h2

/-- At fixed trace length, each intermediate endpoint and step remains
bounded. A common subsequence yields the first stride and the remaining
trace at the prescribed limiting cost. -/
theorem thinTrace_closed (r : Bool) (n : ℕ) (hZ : Tendsto Z atTop (𝓝 K))
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (hc : Tendsto c atTop (𝓝 C))
    (h : ∀ i, ThinTrace r (Z i) n (x i) (y i) (c i)) :
    ThinTrace r K n X Y C := by
  induction n generalizing Z x y c X Y C with
  | zero =>
    simp only [ThinTrace] at h ⊢
    exact ⟨tendsto_nhds_unique_of_eventuallyEq hx hy
      (Eventually.of_forall fun i => (h i).1),
      tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds
        (Eventually.of_forall fun i => (h i).2)⟩
  | succ n ih =>
    simp only [ThinTrace] at h ⊢
    choose z d hs ht using h
    let f := fun i => (z i,d i)
    have hb : ∀ᶠ i in atTop, f i ∈ Icc (X-1) (Y+1) ×ˢ Icc 0 (Y-X+2) := by
      filter_upwards [hx.eventually_const_lt (sub_lt_self X zero_lt_one),
        hy.eventually_lt_const (lt_add_one Y)] with i h1 h2
      have hl := (hs i).bound
      have hr := (ht i).le
      exact ⟨⟨h1.le.trans (hs i).le,hr.trans h2.le⟩,(hs i).nonneg,by linarith⟩
    obtain ⟨⟨z',d'⟩,_,φ,hφ,hlim⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hb.frequently
    have hl := hφ.tendsto_atTop
    have hz : Tendsto (z ∘ φ) atTop (𝓝 z') := hlim.fst_nhds
    have hd : Tendsto (d ∘ φ) atTop (𝓝 d') := hlim.snd_nhds
    refine ⟨z',d',thinStride_closed r (hZ.comp hl) (hx.comp hl) hz hd
      (fun i => hs (φ i)),?_⟩
    have hh := (hc.comp hl).sub (((hz.sub (hx.comp hl)).mul (hd.pow 2)).div_const 12)
    exact ih (hZ.comp hl) hz (hy.comp hl) hh fun i => ht (φ i)

end OracleCount.PseudoRegular
