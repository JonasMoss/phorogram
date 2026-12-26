module

public import PseudoRegular.ThinRecover
public import PseudoRegular.ThinClosed
public import PseudoRegular.ZeroHausdorff
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-! # Lower semicontinuity of the positively priced cubic cost -/

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

theorem eventually_nonempty_compacts {K : Compacts ℝ} (hn : (K : Set ℝ).Nonempty) :
    ∀ᶠ L : Compacts ℝ in 𝓝 K, (L : Set ℝ).Nonempty := by
  have h : K ∈ {L : Compacts ℝ | ((L : Set ℝ) ∩ univ).Nonempty} := by
    simpa only [mem_ofPred_eq,inter_univ] using hn
  filter_upwards [(Compacts.isOpen_inter_nonempty_of_isOpen isOpen_univ).eventually_mem h]
    with L hL using hL.mono inter_subset_left

private theorem continuousAt_bot_compacts (f : Compacts ℝ → ℝ) :
    ContinuousAt f ⊥ := by
  have he : ∀ᶠ L in 𝓝 (⊥ : Compacts ℝ), L = ⊥ :=
    Compacts.isClopen_singleton_bot.isOpen.eventually_mem (mem_singleton _)
  exact tendsto_const_nhds.congr' (he.mono fun L hL => congrArg f hL.symm)

/-- The empty compact is isolated, so no nonemptiness assumption is needed. -/
theorem continuous_sInf_compacts : Continuous (fun K : Compacts ℝ => sInf (K : Set ℝ)) := by
  refine continuous_iff_continuousAt.mpr fun K => ?_
  rcases (K : Set ℝ).eq_empty_or_nonempty with h|h
  · rw [Compacts.coe_eq_empty.mp h]
    exact continuousAt_bot_compacts _
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · have he : K ∈ {L : Compacts ℝ | (L : Set ℝ) ⊆ Ioi a} :=
      fun _ hx => ha.trans_le (csInf_le K.isCompact.bddBelow hx)
    filter_upwards [eventually_nonempty_compacts h,
      (Compacts.isOpen_subsets_of_isOpen isOpen_Ioi).eventually_mem he] with L hn hl
    exact hl (L.isCompact.sInf_mem hn)
  have he : K ∈ {L : Compacts ℝ | ((L : Set ℝ) ∩ Iio b).Nonempty} :=
    ⟨_,K.isCompact.sInf_mem h,hb⟩
  filter_upwards [(Compacts.isOpen_inter_nonempty_of_isOpen isOpen_Iio).eventually_mem he] with L hl
  obtain ⟨_,hx,ht⟩ := hl
  exact (csInf_le L.isCompact.bddBelow hx).trans_lt ht

theorem continuous_sSup_compacts : Continuous (fun K : Compacts ℝ => sSup (K : Set ℝ)) := by
  refine continuous_iff_continuousAt.mpr fun K => ?_
  rcases (K : Set ℝ).eq_empty_or_nonempty with h|h
  · rw [Compacts.coe_eq_empty.mp h]
    exact continuousAt_bot_compacts _
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · have he : K ∈ {L : Compacts ℝ | ((L : Set ℝ) ∩ Ioi a).Nonempty} :=
      ⟨_,K.isCompact.sSup_mem h,ha⟩
    filter_upwards [(Compacts.isOpen_inter_nonempty_of_isOpen isOpen_Ioi).eventually_mem he] with L hl
    obtain ⟨_,hx,ht⟩ := hl
    exact lt_of_lt_of_le ht (le_csSup L.isCompact.bddAbove hx)
  have he : K ∈ {L : Compacts ℝ | (L : Set ℝ) ⊆ Iio b} :=
    fun _ hx => lt_of_le_of_lt (le_csSup K.isCompact.bddAbove hx) hb
  filter_upwards [eventually_nonempty_compacts h,
    (Compacts.isOpen_subsets_of_isOpen isOpen_Iio).eventually_mem he] with L hn hl
  exact hl (L.isCompact.sSup_mem hn)

variable {r : Bool} {s v : ℝ} {K : Compacts ℝ} {Z : ℕ → Compacts ℝ}

/-- Every positive slack allows a finite trace. -/
theorem thinRaw_trace_lt (hs : 0 ≤ s) (h : thinRaw r s K < v) :
    ∃ n : ℕ, ∃ c : ℝ, ThinTrace r K n (sInf (K : Set ℝ)) (sSup (K : Set ℝ)) c ∧
      0 ≤ c ∧ c + s*n < v := by
  rcases (K : Set ℝ).eq_empty_or_nonempty with hK|hK
  · have hv := (thinRaw_nonneg hs K.isCompact).trans_lt h
    exact ⟨0,0,by simp [ThinTrace,hK],le_rfl,by simpa using hv⟩
  have := thinCover_nonempty K.isCompact
  obtain ⟨⟨B,hB⟩,hcost⟩ := exists_lt_of_ciInf_lt h
  have hle := csInf_le K.isCompact.bddBelow (K.isCompact.sSup_mem hK)
  exact ⟨_,_,(thin_decompose r hle (hB.part K.isCompact hK) hB.knots).1,
    thinCubes_nonneg hB,hcost⟩

/-- Extract a trace at the limit from a converging sequence of cost
bounds. The positive price keeps the number of strides uniformly bounded. -/
theorem thinRaw_trace_limit (hs : 0 < s) (hZ : Tendsto Z atTop (𝓝 K))
    {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 v)) (h : ∀ i, thinRaw r s (Z i) ≤ w i) :
    ∃ n : ℕ, ∃ c : ℝ, ThinTrace r K n (sInf (K : Set ℝ)) (sSup (K : Set ℝ)) c ∧
      0 ≤ c ∧ c + s*n ≤ v := by
  let b := fun i : ℕ => w i + 1/((i:ℝ)+1)
  have hb : Tendsto b atTop (𝓝 v) := by
    simpa only [add_zero] using hw.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht (i) : thinRaw r s (Z i) < b i := (h i).trans_lt (lt_add_of_pos_right _ (by positivity))
  choose n c hm hc hk using fun i => thinRaw_trace_lt hs.le (ht i)
  let N : ℕ := ⌈(v+1)/s⌉₊
  let f := fun i => (n i,c i)
  have hf : ∀ᶠ i in atTop, f i ∈ Iic N ×ˢ Icc 0 (v+1) := by
    filter_upwards [hb.eventually_lt_const (lt_add_one v)] with i hi
    have hb' := (hk i).trans hi
    have hN : (n i:ℝ) ≤ N := le_trans ((le_div_iff₀ hs).mpr (by linarith [hc i]))
      (Nat.le_ceil _)
    have hp : 0 ≤ s * n i := by positivity
    exact ⟨show n i ≤ N by exact_mod_cast hN,hc i,by linarith⟩
  obtain ⟨⟨m,a⟩,⟨_,ha,_⟩,φ,hφ,hlim⟩ :=
    ((finite_Iic N).isCompact.prod isCompact_Icc).tendsto_subseq' hf.frequently
  have hn : Tendsto (n ∘ φ) atTop (𝓝 m) := hlim.fst_nhds
  have hlim' : Tendsto (c ∘ φ) atTop (𝓝 a) := hlim.snd_nhds
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hn.eventually
    ((isOpen_discrete {m}).eventually_mem (mem_singleton m)))
  let ψ := fun i => φ (i+M)
  have he (i : ℕ) : n (ψ i) = m := hM (i+M) (Nat.le_add_left _ _)
  have hψ : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat M)
  have hz := hZ.comp hψ
  have hl : Tendsto (c ∘ ψ) atTop (𝓝 a) := hlim'.comp (tendsto_add_atTop_nat M)
  refine ⟨m,a,thinTrace_closed r m hz (continuous_sInf_compacts.continuousAt.tendsto.comp hz)
    (continuous_sSup_compacts.continuousAt.tendsto.comp hz) hl ?_,ha,?_⟩
  · intro i
    rw [← he i]
    exact hm (ψ i)
  apply le_of_tendsto_of_tendsto' (hl.add_const (s*m)) (hb.comp hψ)
  intro i
  rw [← he i]
  exact (hk (ψ i)).le

/-- The infimum is realized in the closed trace formulation. -/
theorem thinRaw_trace_eq (r : Bool) (hs : 0 < s) (K : Compacts ℝ) :
    ∃ n : ℕ, ∃ c : ℝ, ThinTrace r K n (sInf (K : Set ℝ)) (sSup (K : Set ℝ)) c ∧
      0 ≤ c ∧ thinRaw r s K = c + s*n := by
  obtain ⟨n,c,ht,hc,he⟩ := thinRaw_trace_limit (K := K) (v := thinRaw r s K)
    (r := r) hs tendsto_const_nhds tendsto_const_nhds (fun _ => le_rfl)
  exact ⟨n,c,ht,hc,le_antisymm (thinRaw_of_trace hs.le K.isCompact ht) he⟩

theorem thinRaw_sublevel_closed (r : Bool) (hs : 0 < s)
    (v : ℝ) : IsClosed {K : Compacts ℝ | thinRaw r s K ≤ v} := by
  apply IsSeqClosed.isClosed
  intro Z K h hZ
  change ∀ i, thinRaw r s (Z i) ≤ v at h
  obtain ⟨n,c,ht,_,hv⟩ := thinRaw_trace_limit hs hZ tendsto_const_nhds h
  exact (thinRaw_of_trace hs.le K.isCompact ht).trans hv

theorem thinRaw_lowerSemicontinuous (r : Bool) (hs : 0 < s) :
    LowerSemicontinuous (fun K : Compacts ℝ => thinRaw r s K) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr (thinRaw_sublevel_closed r hs)

/-- At zero price take a decreasing sequence of positive prices. Each
single finite competitor pays an amount tending to zero. -/
theorem thinRaw_zero_eq_iInf (r : Bool) {A : Set ℝ} (hc : IsCompact A) :
    thinRaw r 0 A = ⨅ n : ℕ, thinRaw r (1/((n:ℝ)+1)) A := by
  have hm (n : ℕ) : thinRaw r 0 A ≤ thinRaw r (1/((n:ℝ)+1)) A := by
    refine le_thinRaw hc fun B hB => (thinRaw_le le_rfl hB).trans ?_
    rw [zero_mul,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  refine le_antisymm (le_ciInf hm) (le_thinRaw hc fun B hB => ?_)
  have hlim := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
    (thinCount r B : ℝ)).const_add (thinCubes B)
  refine ge_of_tendsto' hlim fun n => ?_
  exact (ciInf_le (f := fun n : ℕ => thinRaw r (1/((n:ℝ)+1)) A)
    ⟨thinRaw r 0 A,by rintro _ ⟨m,rfl⟩; exact hm m⟩ n).trans
    (thinRaw_le (by positivity) hB)

theorem thinRaw_meas (r : Bool) (hs : 0 ≤ s) :
    Measurable (fun K : Compacts ℝ => thinRaw r s K) := by
  rcases hs.eq_or_lt with rfl|hp
  · simp_rw [fun K : Compacts ℝ => thinRaw_zero_eq_iInf r K.isCompact]
    exact Measurable.iInf fun n => (thinRaw_lowerSemicontinuous r (by positivity)).measurable
  exact (thinRaw_lowerSemicontinuous r hp).measurable

theorem thinCost_meas (r : Bool) (hs : 0 ≤ s) :
    Measurable (fun K : Compacts ℝ => thinCost r s K) :=
  (thinRaw_meas r hs).sub (thinRaw_meas false le_rfl)

end OracleCount.PseudoRegular
