module
public import GridCounts.StableSiteFiber
import Mathlib.Tactic

/-! # Removing a contact by changing one unused height

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
All optimal paths must omit the site and have a nearby chord.
After a shift greater than twice the strip height, either the
site is required, or every optimum still omitting it was already
optimal and is now outside the strip. No uniqueness is assumed.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def stripNearSite (S : Set ℝ) (l r z H : ℝ) (W : ℝ → ℝ) : Prop :=
  z ∈ S ∩ Ioo l r ∧ ∀ ⦃x j⦄, Route S l r x j → BestPath S (fee W id 0) x j →
    ∃ i < j, x i < z ∧ z < x (i+1) ∧
      |W z - splitChord W z (x i) (x (i+1))| ≤ H

def raiseSite (z d : ℝ) (W : ℝ → ℝ) (p : ℝ) := W p + if p = z then d else 0

variable {S : Set ℝ} {l r z H d : ℝ} {W V : ℝ → ℝ}

theorem stripNearSite.shift (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (he : stripNearSite S l r z H W)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = raiseSite z d W a) (hd : 2*H < d)
    {x : ℕ → ℝ} {j : ℕ} (hx : Route S l r x j) (hb : BestPath S (fee V id 0) x j)
    (ho : ¬ UsesSite x j z) :
    BestPath S (fee W id 0) x j ∧ ∃ i < j, x i < z ∧ z < x (i+1) ∧
      H < |V z - splitChord V z (x i) (x (i+1))| ∧
      |V z - splitChord V z (x i) (x (i+1))| ≤ H+d := by
  obtain ⟨y,m,hy₀,hym,hy⟩ := finite_best_path (fee W id 0) hl hr
    (he.1.2.1.trans he.1.2.2) hs
  have hyr := hy.route hy₀ hym
  obtain ⟨a,ha,h₁,h₂,_⟩ := he.2 hyr hy
  have hx' : BestPath S (fee W id 0) x j := by
    refine BestPath.transfer_skip ?_ hx hb ho hyr hy (hyr.skips_site ha h₁ h₂)
    intro p hp hn
    simp [hV p hp,raiseSite,hn]
  obtain ⟨i,hi,hl',hr',hc⟩ := he.2 hx hx'
  refine ⟨hx',i,hi,hl',hr',?_⟩
  have hz : z ∈ S ∩ Icc l r := ⟨he.1.1,Ioo_subset_Icc_self he.1.2⟩
  have heq : V z - splitChord V z (x i) (x (i+1)) =
      W z - splitChord W z (x i) (x (i+1)) + d := by
    simp only [splitChord,hV z hz,hV _ (hx.site hi.le),hV _ (hx.site hi),
      raiseSite,ite_true,ite_eq_right hl'.ne,ite_eq_right hr'.ne']
    ring
  rw [heq]
  have hh := (abs_nonneg _).trans hc
  rw [abs_of_pos (by linarith only [abs_le.mp hc,hd,hh] :
    0 < W z - splitChord W z (x i) (x (i+1)) + d)]
  constructor <;> linarith only [abs_le.mp hc,hd]

theorem stripNearSite.disjoint (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (he : stripNearSite S l r z H W)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = raiseSite z d W a) (hd : 2*H < d) :
    ¬ stripNearSite S l r z H V := by
  intro hv
  obtain ⟨x,j,h₀,hj,hx⟩ := finite_best_path (fee V id 0) hl hr
    (he.1.2.1.trans he.1.2.2) hs
  have ha := hx.route h₀ hj
  obtain ⟨i,hi,h₁,h₂,hc⟩ := hv.2 ha hx
  obtain ⟨_,k,hk,h₃,h₄,ht,_⟩ := he.shift hs hl hr hV hd ha hx (ha.skips_site hi h₁ h₂)
  have ha' := (ha.mono.lt_iff_lt hk.le hi).mp (h₃.trans h₂)
  have hb' := (ha.mono.lt_iff_lt hi.le hk).mp (h₁.trans h₄)
  obtain rfl : k = i := by omega
  exact ht.not_ge hc

end OracleCount.GridCone
