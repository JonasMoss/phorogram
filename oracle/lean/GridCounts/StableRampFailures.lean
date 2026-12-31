module
public import GridCounts.StableRampReturn
public import GridCounts.StableSlideReturnCount
import Mathlib.Tactic

/-! # Charging failures of a long bin match to excess on the rival

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A starting knot counts only once, even when many optimal paths and pairs of returns are possible. After excluding spatial exceptions, each failure costs the full allowance on the witnessing portion of the rival.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def rampFailures (S : Set ℝ) (r : ℝ) (W : ℝ → ℝ) (A s H D b : ℝ)
    (M : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => ∃ x j a v c f, Route S 0 r x j ∧ BestPath S (fee W id 0) x j ∧
    returnPair W A s x j y m a v c f ∧ c ≤ i ∧ i+2 ≤ f ∧ f-c ≤ M ∧
    ¬rampFit W H D b x j y m c f

theorem Route.rampFailures_le {S : Set ℝ} {W : ℝ → ℝ} {y : ℕ → ℝ} {m M : ℕ}
    {r A s H Z D b γ η : ℝ} (hy : Route S 0 r y m) (hf : (S ∩ Icc 0 r).Finite)
    (hb : 0 < b) (hD : 4*b ≤ D) (hH : 8*(A+4096*H) ≤ b*D) (hγ : 32*γ < b*D^2)
    (hZ : 0 < Z) (hs : 0 < s) (hγ' : 0 ≤ γ) (hη : 0 < η) (he : η+4*A^2/s ≤ γ) :
    let I := rampOff S r γ H Z W
    ((rampFailures S r W A s (A+4096*H) D b M y m).card:ℝ) ≤
      (rampStarts I Z y m).card + ((wideStarts Z M y m).card:ℝ) +
        2*(M:ℝ)*(pathCost (fee W id 0) y 0 m - segmentValue S 0 r (fee W id 0))/η := by
  intro I
  have hU := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (rampStarts I Z y m) (wideStarts Z M y m))
  rw [Nat.cast_add] at hU
  refine le_trans ?_ (add_le_add hU le_rfl)
  refine slide_charge (M:=M) (W:=W) hf hy hy hη ?_
  intro i hi hn
  obtain ⟨_,x,j,a,v,c,f,hx,ht,hp,hci,hif,hM,hbad⟩ := mem_filter.mp hi
  have hcf := hp.2.2.1
  have hfm := hp.2.2.2.1
  refine ⟨c,f,hfm,?_,?_⟩
  · intro t ht'
    obtain ⟨hl,hr⟩ := mem_Ico.mp ht'
    have hm := hr.le.trans hfm
    exact ⟨c,f,hci,hif,hfm,hM,hy.mono.monotoneOn (hcf.trans hfm) hm hl,hy.mono hm hfm hr⟩
  exact le_of_not_gt fun h => hbad (hp.rampFit hf hx ht hy hci (by omega) hM hb hD hH hγ hZ
    (fun hw => hn (mem_union.mpr (.inr hw))) (fun hg => hn (mem_union.mpr (.inl hg)))
    hs hγ' he h.le)

end OracleCount.GridCone
