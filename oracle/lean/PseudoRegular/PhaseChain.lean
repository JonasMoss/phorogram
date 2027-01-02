module

public import PseudoRegular.PhaseFinite
public import PseudoRegular.PhaseChainEvent
public import PseudoRegular.PhaseChainSum
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

variable {m j : ℕ}

/-- Replace all runs by polynomially many representatives. No mesh
parameter appears in the error or the exceptional probability. -/
theorem phase_chain {δ L B u : ℝ} (hd : 0 < δ) (hl : 1 ≤ L) (hb : 1 ≤ B)
    (hv : binRate ≤ B) (hu : 1 ≤ u) (S : ScanRun m j → Prop)
    (hS : ∀ r, S r → r.len δ ≤ 2*L ∧ r.freq δ ≤ B) :
    ∃ (T : Finset (ScanRun m j)) (E : Set (ℕ → ℝ)),
      (T.card:ℝ) ≤ phaseNetSize B L ∧ (∀ r ∈ T, S r) ∧
      MeasurableSet E ∧ gaussLaw.real E ≤ (phaseNetSize B L)^2 * exp (-u) ∧
      ∀ g ∉ E, ∀ r, S r → ∃ s ∈ T, r.distance s δ ≤ 1 ∧
        r.noise δ g ≤ s.noise δ g + 2000*u := by
  choose T p ht hs hp using phase_net hd hl hb hv S hS
  have hk : 0 < phaseNetSize B L := by
    have := zero_lt_one.trans_le hl
    have := zero_lt_one.trans_le hb
    unfold phaseNetSize
    positivity
  obtain ⟨E,hm,he,hg⟩ := phase_chain_event T hk ht hd hu
  refine ⟨T 0,E,by simpa using ht 0,hs 0,hm,he,?_⟩
  intro g h r hr
  refine ⟨p 0 r,(hp 0 r hr).1,by simpa using (hp 0 r hr).2,?_⟩
  apply phase_chain_sum r δ (fun k => p k r) hu (fun k => (hp k r hr).2) g
  intro k
  refine hg g h k _ (hp (k+1) r hr).1 _ (hp k r hr).1 ?_
  refine ((p (k+1) r).distance_triangle r (p k r) δ).trans ?_
  rw [ScanRun.distance_symm (p (k+1) r) r]
  have hh : r.distance (p (k+1) r) δ ≤ 1/(16:ℝ)^k := by
    refine (hp (k+1) r hr).2.trans ?_
    gcongr <;> norm_num
  rw [show 4/(16:ℝ)^k = 4*(1/(16:ℝ)^k) by ring]
  linarith only [hh,(hp k r hr).2]

end OracleCount.PseudoRegular
