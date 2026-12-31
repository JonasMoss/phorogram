module
public import GridCounts.StableVisitApart
public import GridCounts.StableRampChord
import Mathlib.Tactic

/-! # The candidate region follows the selected path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An optimal subpath and every point of its candidate region lie
within two squared spans of the same chord.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem Route.visit_tube_close {S : Set ℝ} {L D b K v p z : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j P r i a c : ℕ} (hx : Route S 0 L x j)
    (ox : BestPath S (fee W id v) x j) (hb : 0 < b) (hP : 0 < P) (hD : P*b ≤ D)
    (hv : K*|v| ≤ D^3) (hk : visitLoad b P r x j i ≤ K) (hs : visitSpan b P r i x j a c)
    (hz : (p,z) ∈ visitTube W D (x a) (x c)) :
    p ∈ Set.Icc 0 L ∧ |z-rampHeight W x j p| ≤ 4*D^2 := by
  obtain ⟨⟨ha,hc⟩,hz⟩ := hz
  change |z - splitChord W p (x a) (x c)| ≤ 2*D^2 at hz
  refine ⟨⟨(hx.site (hs.1.trans hs.2.1).le).2.1.trans ha,
    hc.trans (hx.site hs.2.1.le).2.2⟩,?_⟩
  obtain ⟨n,han,hnc,hn,hn',_⟩ := hx.visit_inside_block hb hs ha hc
  obtain ⟨hd,hcnt⟩ := hx.visit_span hb hP hs
  have h := hx.tube_chord hs.1 hs.2.1.le han hnc (hd.trans hD)
    ((mul_le_mul_of_nonneg_right (hcnt.trans hk) (abs_nonneg v)).trans hv)
    (ox.visit_direct hs.1 hs.2.1.le) hn hn'
  rw [hx.rampHeight_chord W (hnc.trans hs.2.1) hn hn']
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ (splitChord W p (x a) (x c)) _).trans
    ((add_le_add hz h).trans_eq (by ring))

end OracleCount.GridCone
