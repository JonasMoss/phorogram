module

public import PseudoRegular.StripDecompose
public import PseudoRegular.ThinLower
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

variable {Z : Set ℝ} {k : ℕ} {u : Fin (k+1) → ℝ}

def stripTimes (u : Fin (k+1) → ℝ) : ChainRow k → ℝ
  | .inl i => u i
  | .inr i => (u i.castSucc + u i.succ)/2

theorem PairStrip.injective (h : PairStrip Z u) : Function.Injective (stripTimes u) := by
  have hne (i : Fin (k+1)) (j : Fin k) :
      u i ≠ (u j.castSucc + u j.succ)/2 := by
    rcases le_or_gt i j.castSucc with hl|hl
    · linarith [h.mono.monotone hl,h.step j]
    have h1 : j.succ ≤ i := hl
    linarith [h.mono.monotone h1,h.step j]
  have hm : StrictMono (fun i : Fin k => (u i.castSucc + u i.succ)/2) := by
    intro i j hij
    have h1 : i.castSucc < j.castSucc := hij
    have h2 : i.succ < j.succ := Nat.succ_lt_succ hij
    exact div_lt_div_of_pos_right (add_lt_add (h.mono h1) (h.mono h2)) (by norm_num)
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (h.mono.injective he)
  · exact (hne i j he).elim
  · exact (hne j i he.symm).elim
  exact congrArg Sum.inr (hm.injective he)

def SafeEnds (Z : Set ℝ) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, x < y → (x+y)/2 ∈ Z → sInf Z < x ∧ y < sSup Z

theorem PairStrip.interior (h : PairStrip Z u) (hs : SafeEnds Z) (hk : k ≠ 0) :
    sInf Z < u 0 ∧ u (Fin.last k) < sSup Z := by
  cases k with
  | zero => contradiction
  | succ k =>
    have hm (i : Fin (k+1)) := hs _ (h.hit _) _ (h.hit _) (h.step i) (h.mid i)
    exact ⟨(hm 0).1,(hm (Fin.last k)).2⟩

theorem PairStrip.time_hit (h : PairStrip Z u) (i : ChainRow k) :
    stripTimes u i ∈ Z := by
  cases i with
  | inl j => exact h.hit j
  | inr j => exact h.mid j

theorem PairStrip.time_range (h : PairStrip Z u) (hs : SafeEnds Z) (hk : k ≠ 0)
    (i : ChainRow k) : stripTimes u i ∈ Ioo (sInf Z) (sSup Z) := by
  obtain ⟨h1,h2⟩ := h.interior hs hk
  have hm (j : Fin (k+1)) : u j ∈ Ioo (sInf Z) (sSup Z) :=
    ⟨h1.trans_le (h.mono.monotone (Fin.zero_le _)),
      (h.mono.monotone (Fin.le_last _)).trans_lt h2⟩
  cases i with
  | inl j => exact hm j
  | inr j =>
    obtain ⟨hl,_⟩ := hm j.castSucc
    obtain ⟨_,hr⟩ := hm j.succ
    simp only [stripTimes,mem_Ioo]
    constructor <;> linarith [h.step j]

theorem stripCost_continuous (k : ℕ) : Continuous (stripCost (k := k)) := by
  unfold stripCost
  fun_prop


variable {X : Path} {ε : ℝ}

theorem PairStrip.persist (h : PairStrip (pathZeros X) u) (hk : k ≠ 0)
    (hs : SafeEnds (pathZeros X)) (hp : chainPersistence k X) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : Path, smallShift η v →
      ∃ w : Fin (k+1) → ℝ, PairStrip (pathZeros (X-v)) w ∧
        (∀ j, |w j-u j| < ε) ∧ |stripCost w - stripCost u| < ε := by
  have hc : ∀ᶠ w in 𝓝 u, (∀ i : Fin k, w i.castSucc < w i.succ) ∧
      |stripCost w - stripCost u| < ε := by
    refine Eventually.and (eventually_all.mpr fun i => ?_) ?_
    · exact (continuous_apply _).continuousAt.eventually_lt
        (continuous_apply _).continuousAt (h.step i)
    simpa only [Metric.mem_ball,Real.dist_eq] using
      (stripCost_continuous k).continuousAt.eventually (Metric.ball_mem_nhds (stripCost u) he)
  obtain ⟨δ,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hc
  choose t ht ht' using (show ∀ i, ∃ t : I, X t = 0 ∧ t.val = stripTimes u i from h.time_hit)
  have hm : midpointTimes t := by
    intro i
    rw [ht',ht',ht']
    simp only [stripTimes]
    ring
  have hi : Function.Injective t := by
    intro i j hij
    apply h.injective
    rw [← ht',← ht',hij]

  have hu (i) : (t i).val ∈ Ioo (0:ℝ) 1 := by
    rw [ht']
    have hn : (pathZeros X).Nonempty := ⟨_,h.hit 0⟩
    obtain ⟨h1,h2⟩ := h.time_range hs hk i
    exact ⟨(pathZeros_subset X ((pathZeros_isCompact X).sInf_mem hn)).1.trans_lt h1,
      h2.trans_le (pathZeros_subset X ((pathZeros_isCompact X).sSup_mem hn)).2⟩
  obtain ⟨η,hη,hr⟩ := hp t hm hi hu ht _ (lt_min he hd)
  refine ⟨η,hη,fun v hv => ?_⟩
  obtain ⟨s,hs',_,_,hm',hz⟩ := hr v hv
  let w := fun i => (s (.inl i)).val
  have hw (i) : |w i-u i| < min ε δ := by
    have := hm' (.inl i)
    rwa [ht'] at this
  have hdist : dist w u < δ := (dist_pi_lt_iff hd).mpr fun i => by
    rw [Real.dist_eq]
    exact (hw i).trans_le (min_le_right _ _)
  obtain ⟨hstep,hcost⟩ := hd' hdist
  have hz' (i) : (X-v) (s i) = 0 := sub_eq_zero.mpr (hz i)
  refine ⟨w,⟨hstep,fun i => ⟨_,hz' (.inl i),rfl⟩,?_⟩,
      fun i => (hw i).trans_le (min_le_left _ _),hcost⟩
  intro i
  refine ⟨_,hz' (.inr i),?_⟩
  unfold w
  linarith [hs' i]

end OracleCount.PseudoRegular
