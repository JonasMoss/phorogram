module
public import GridCounts.ConeLattice
public import GridCounts.ConeLocal
public import GridCounts.WindowRun
public import GridCounts.WindowChainGridSample
import Mathlib.Tactic

/-! # Detecting runs in the original histogram coordinates

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The finite
grid state space detects every run between two knots in the interval,
including empty bins. A closed fitting interval may extend beyond it.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

namespace SampleChainGrid

variable {f q : ℝ → ℝ} {n N : ℕ} {a T G m D E β β₀ : ℝ} (h : SampleChainGrid f n N a T G m)

include h in
private theorem index {x : ℝ} (hx : x ∈ latticeSites a (1/G)) (hl : a ≤ x)
    (hu : x ≤ a+N/G) : ∃ i : ℕ, i ≤ N ∧ x = a+i/G := by
  obtain ⟨k,rfl⟩ := hx
  simp only [one_div,inv_mul_eq_div] at hl hu ⊢
  have h₀ : 0 ≤ k := by
    have ht : 0 ≤ (k:ℝ)/G := by linarith only [hl]
    exact_mod_cast (show (0:ℝ) ≤ k by simpa using (le_div_iff₀ h.hG).mp ht)
  have h₁ : k ≤ N := by
    exact_mod_cast (div_le_div_iff_of_pos_right h.hG).mp (le_of_add_le_add_left hu)
  exact ⟨k.toNat,by omega,by rw [← Int.cast_natCast,Int.toNat_of_nonneg h₀]⟩

theorem records (z : Fin n → ℝ) {l u : ℝ}
    (hl : l ∈ latticeSites a (1/G)) (hu : u ∈ latticeSites a (1/G))
    (h₀ : a ≤ l) (hlu : l < u) (h₁ : u ≤ a+N/G) :
    ∃ y, h.bins.Records (draw n z) l u y := by
  obtain ⟨i,_,hi⟩ := h.index hl h₀ (hlu.le.trans h₁)
  obtain ⟨j,hj,hj'⟩ := h.index hu (h₀.trans hlu.le) h₁
  have hij : i < j := by
    rw [hi,hj'] at hlu
    exact_mod_cast (div_lt_div_iff_of_pos_right h.hG).mp (lt_of_add_lt_add_left hlu)
  have hk : countIn (Ioc l u) (draw n z) ≤ n := by
    unfold countIn draw
    exact (Finset.sum_le_sum (g := fun _ => (1:ℕ)) (fun _ _ => by split <;> omega)).trans
      (by simp)
  obtain ⟨y,hy,hy',_,hc⟩ := h.exists_label hij hj hk
  rw [← hi] at hy
  rw [← hj'] at hy'
  refine ⟨y,hy,hy',by rw [h.natural_length,hy,hy'],?_⟩
  simp only [ChainBins.hitEvent,ChainBins.region,hy,hy',hc,mem_ofPred_eq]

/-- A run of d+1 bins starting at index i, with a cutoff at each pair. -/
def RunCutoff {d : ℕ} (x : ℕ → ℝ) (i : ℕ) (T G c : ℝ) (k : Fin d → ℕ) : Prop :=
  ∀ l : Fin d, let t := i+l.val
    max (T*(x (t+1)-x t)) (T*(x (t+2)-x (t+1))) ≤
      c*(2:ℝ)^(k l)*(G/T)^(-(2:ℝ)/5)

theorem detect {z : Fin n → ℝ} {x : ℕ → ℝ} {i j d s : ℕ} {c : ℝ}
    (hx : BestPath (latticeSites a (1/G))
      (histogramFee (observedMass n (draw n z)) q (samplePrice n T G β)) x j)
    (hi : i+d+1 ≤ j) (hl : a ≤ x i) (hu : x (i+d+1) ≤ a+N/G)
    (hE : BoundedSlope a (a+N/G) E f) (hD : BoundedSlope a (a+N/G) D q) (hβ : |β| ≤ β₀)
    (k : Fin d → ℕ) (hs : ∑ l, k l ≤ s) (hcut : RunCutoff x i T G c k) :
    draw n z ∈ h.bins.runEvent c (2*D+E) (-β₀) s d := by
  refine ChainBins.runEvent_of_fit hx hi h.ha h.h1 hl hu h.hf
    (fun t ht => h.hm.le.trans (h.hl t ht)) hE hD hβ h.hT h.hG h.hn ?_ k hs hcut
  intro l
  exact h.records z (hx.mem _ (by omega)) (hx.mem _ (by omega))
    (hl.trans (hx.ordered (by omega) (by omega))) (hx.inc _ (by omega))
    ((hx.ordered (by omega) hi).trans hu)

end SampleChainGrid
end OracleCount.GridCone
