module

public import PseudoRegular.StripMove
public import PseudoRegular.BrownianRepeat
public import PseudoRegular.BrownianPatterns
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open scoped Topology
open TopologicalSpace
local notation "I" => unitInterval
local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- All of the zero-set conditions for the thinning continuity theorem,
simultaneously at a fixed level. -/
theorem brownian_stable (h : IsBrownianReal W P) (c : ℝ) :
    ∀ᵐ ω ∂P, StableZeros (windowMk h 0 1 ω - ContinuousMap.const I c) := by
  filter_upwards [brownian_pathZerosK_continuousAt h c, brownian_repeat h c,
    brownian_patterns h c,brownian_persistence h c,windowMk_ae h 0 1,h.eval_zero_ae_eq_zero]
    with ω hcont hm hpat hp he h0
  let X := windowMk h 0 1 ω - ContinuousMap.const I c
  have hz : pathZeros X = {t ∈ Icc (0:ℝ) 1 | W t.toNNReal ω = c} := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,by simpa [X,he,h0,sub_eq_zero] using (show X u = 0 from hu)⟩
    rintro ⟨ht,h1⟩
    exact ⟨⟨t,ht⟩,by change X ⟨t,ht⟩ = 0; simp [X,he,h0,h1],rfl⟩
  change NoFour _ ∧ _ at hpat
  rw [← hz] at hpat
  obtain ⟨h4,hl,hr,_⟩ := hpat
  refine ⟨hcont,hm,h4,?_,hp⟩
  intro x hx y hy hxy hmid
  have hc := pathZeros_isCompact X
  constructor

  · apply lt_of_le_of_ne (csInf_le hc.bddBelow hx)
    intro h1
    refine hl x ⟨hx,?_⟩ ((y-x)/2) (by linarith) ?_ ?_
    · rw [← h1]; exact fun _ h => csInf_le hc.bddBelow h
    · rwa [show x+(y-x)/2 = (x+y)/2 by ring]
    rwa [show x+2*((y-x)/2) = y by ring]
  apply lt_of_le_of_ne (le_csSup hc.bddAbove hy)
  intro h1
  refine hr y ⟨hy,?_⟩ ((y-x)/2) (by linarith) ?_ ?_
  · rw [h1]; exact fun _ h => le_csSup hc.bddAbove h
  · rwa [show y-(y-x)/2 = (x+y)/2 by ring]
  rwa [show y-2*((y-x)/2) = x by ring]

variable {α : Type*} {l : Filter α} {v : α → Path} {X : Path} {s : ℝ}

theorem StableZeros.run_limit (h : StableZeros X) (hv : TendsSmall v l) (hs : 0 < s) :
    Tendsto (fun i => thinRaw true s (pathZeros (X-v i))) l (𝓝 (thinRaw true s (pathZeros X))) := by
  have hl := h.lim hv
  rcases (pathZeros X).eq_empty_or_nonempty with hz|hz
  · have hb := hl.eventually (Compacts.isClopen_singleton_bot.isOpen.eventually_mem
      (mem_singleton_iff.mpr (Compacts.coe_eq_empty.mp (show (pathZerosK X : Set ℝ) = ∅ from hz))))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb] with i hi
    rw [hz,show pathZeros (X-v i) = ∅ from Compacts.coe_eq_empty.mpr hi]
  refine tendsto_order.mpr ⟨fun b hb => hl.eventually
    (thinRaw_lowerSemicontinuous true hs (pathZerosK X) b hb),fun b hb => ?_⟩

  obtain ⟨n,c,ht,_,he⟩ := thinRaw_trace_lt (K := pathZerosK X) hs.le hb
  have hε := sub_pos.mpr he
  filter_upwards [ht.move_runs h hv ((pathZeros_isCompact X).sInf_mem hz) hε] with i hi
  obtain ⟨a,_,_,ha,m,hm,d,hd,ht'⟩ := hi
  rw [ha rfl] at ht'
  exact (thinRaw_of_trace hs.le (pathZeros_isCompact _) ht').trans_lt
    (by linarith [(abs_lt.mp hd).2,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm :
      (m:ℝ) ≤ n) hs.le])

theorem StableZeros.cost_limit (r : Bool) (h : StableZeros X) (hv : TendsSmall v l) (hs : 0 < s) :
    Tendsto (fun i => thinCost r s (pathZeros (X-v i))) l (𝓝 (thinCost r s (pathZeros X))) := by
  have hl := h.lim hv
  cases r
  · have hc := thinCost_bin_continuousAt hs.le (K := pathZerosK X) (Or.inr h.many)
    have ht := hc.tendsto.comp hl
    change Tendsto (fun i => thinCost false s (pathZerosK (X-v i))) l
      (𝓝 (thinCost false s (pathZerosK X)))
    exact ht
  have hg := (thinRaw_zero_continuous.continuousAt (x := pathZerosK X)).tendsto.comp hl
  have hg' : Tendsto (fun i => thinRaw false 0 (pathZeros (X-v i))) l
      (𝓝 (thinRaw false 0 (pathZeros X))) := hg
  exact (h.run_limit hv hs).sub hg'

end OracleCount.PseudoRegular
