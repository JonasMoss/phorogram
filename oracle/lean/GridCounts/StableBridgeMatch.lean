module
public import GridCounts.StableBridgePair
import Mathlib.Tactic

/-! # A one-sided comparison with adaptive prices and cutoff

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The negative-price route is on the first bridge, the positive-price
route on the second. Only a large excess on the first bridge counts
as failure. On a typical pair an agreement at any allowed parameters
bounds the stationary gap at all smaller positive prices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def bridgeMatch (n : ℕ) (u a d ε : ℝ) (p : (Path × Path) × (Path × Path)) : Prop :=
  let t := (1/u)^((1:ℝ)/5)
  let L := (n:ℝ)*u
  ∃ b ∈ Icc d a, ∃ c ∈ Icc d a, ∃ D ∈ Icc d a, ∃ x j y l,
    BridgeOpt n u (-b) p.1 x j ∧ BridgeOpt n u c p.2 y l ∧
      bridgeClip t D x j - bridgeClip t D y l ≤ ε*L*t

variable {n : ℕ} {u a d ε h z : ℝ} {p : (Path × Path) × (Path × Path)}

theorem bridgeMatch.rate (hp : bridgeMatch n u z d ε p)
    (hn : 0 < n) (hu : 0 < u) (hh : 0 < h) (hd : h < d) (hz : z ≤ a)
    (hf : bridgeTypical n u (-h) a ε p.1) (hg : bridgeTypical n u h a ε p.2) :
    bridgeRate u (-h) - bridgeRate u h ≤ 5*ε := by
  obtain ⟨b,hb,c,hc,D,hD,x,j,y,l,hx,hy,hxy⟩ := hp
  have hb' := hd.trans_le hb.1
  have hc' := hd.trans_le hc.1
  have hD' := hh.trans (hd.trans_le hD.1)
  have h₁ : (lineBins n u (-h) p.1:ℝ) ≤ j := Nat.cast_le.mpr
    (hx.bracket hn hu (sub_one_lt _) (neg_lt_neg hb')).1
  have h₂ : (l:ℝ) ≤ lineBins n u h p.2 := Nat.cast_le.mpr
    (hy.bracket hn hu hc' (lt_add_one _)).2
  have h₃ := (abs_le.mp (hf.2 hx (by rw [abs_neg,abs_of_pos (hh.trans hb')]; exact hb.2.trans hz)
    D hD' (hD.2.trans hz))).2
  have h₄ := (abs_le.mp (hg.2 hy (by rw [abs_of_pos (hh.trans hc')]; exact hc.2.trans hz)
    D hD' (hD.2.trans hz))).1
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)*u*(1/u)^((1:ℝ)/5) by positivity)
  linarith only [h₁,h₂,h₃,h₄,hxy,(abs_le.mp hf.1).1,(abs_le.mp hg.1).2]

theorem bridgeMatch_of_rate (hn : 0 < n) (hu : 0 < u) (hh : 0 < h)
    (hd : h ≤ z) (hz : z ≤ a) (hr : bridgeRate u (-h) - bridgeRate u h ≤ ε)
    (hf : bridgeTypical n u (-h) a ε p.1) (hg : bridgeTypical n u h a ε p.2) :
    bridgeMatch n u z h (5*ε) p := by
  obtain ⟨x,hx⟩ := bridgeOpt_attained hn hu (-h) p.1
  obtain ⟨y,hy⟩ := bridgeOpt_attained hn hu h p.2
  refine ⟨h,⟨le_rfl,hd⟩,h,⟨le_rfl,hd⟩,h,⟨le_rfl,hd⟩,x,_,y,_,hx,hy,?_⟩
  have ha := hd.trans hz
  have h₁ := (abs_le.mp (hf.2 hx (by rwa [abs_neg,abs_of_pos hh]) h hh ha)).1
  have h₂ := (abs_le.mp (hg.2 hy (by rwa [abs_of_pos hh]) h hh ha)).2
  have h₃ := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ (n:ℝ)*u*(1/u)^((1:ℝ)/5) by positivity)
  linarith only [h₁,h₂,h₃,(abs_le.mp hf.1).2,(abs_le.mp hg.1).1]

end OracleCount.GridCone
