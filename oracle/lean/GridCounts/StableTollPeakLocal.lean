module
public import GridCounts.StableTollBandShort
import Mathlib.Tactic

/-! # A maximizing endpoint near a desired right boundary

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An edge of fixed positive width and the uniform height comparison at
maximizers force recovery of the savings after trimming the left end.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}

theorem Route.toll_gain_zero (hx : Route S 0 r x j) (W : ℝ → ℝ) (v : ℝ) :
    tollGain S 0 x (fee W id v) 0 = 0 := by
  have h := hx.toll_diag W v 0 (Nat.zero_le j)
  unfold tollData tollLocal at h
  rw [hx.left] at h
  unfold tollGain
  rwa [hx.left]

/-- For any endpoint, a sufficiently steep penalty puts a maximizing
endpoint within m steps to its left. -/
theorem tollPeak.before {C : ℝ} (hm : ∀ i ≤ j, 0 ≤ U i)
    (hg : ∀ i ≤ j, U i ≤ C*m) (hC : 0 < C) (hb : b ≤ j) (h : m ≤ b) :
    ∃ i z, b-m ≤ i ∧ z ≤ b ∧ tollPeak U j C i z := by
  obtain ⟨z,hz⟩ := tollPeak.exists U C ((Nat.sub_le b m).trans hb)
  refine ⟨b-m,z,le_rfl,?_,hz⟩
  have hp := (hz.2.2 _ le_rfl ((Nat.sub_le b m).trans hb)).1
  rw [Nat.cast_sub h] at hp
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_left _ hC
  linarith only [hp,hg z hz.2.1,hm _ ((Nat.sub_le b m).trans hb)]

theorem Route.toll_peak_local {C H : ℝ} (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite)
    (hP : 0 < P) (hv : v ≤ P/2) (hH : 16*H^2 ≤ P*d)
    (hpk : tollPeak (tollGain S 0 x (fee W id v)) j C i b) (ha : a+m < b)
    (hw : ∃ f, a ≤ f ∧ f < a+m ∧ d < x (f+1)-x f)
    (hclose : ∀ ⦃y : ℕ → ℝ⦄ ⦃n : ℕ⦄, Route S 0 (x b) y n →
      BestPath S (fee W id v) y n → ∀ z ∈ Icc 0 (x b),
        |rampHeight W x j z-rampHeight W y n z| ≤ H) :
    tollGain S 0 x (fee W id v) b - tollGain S 0 x (fee W id v) (a+m) ≤
      tollData S W x v a b + P := by
  have hb := hpk.2.1
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl 0) (hx.site hb).2.2))
  obtain ⟨y,n,hl,hr,oy⟩ := finite_best_path (fee W id v) (hx.left ▸ hx.mem _ (Nat.zero_le _))
    (hx.mem _ hb) (hx.left ▸ hx.mono (Nat.zero_le _) hb (show 0 < b by omega)) hf
  obtain ⟨f,ha',hf',hd⟩ := hw
  have hy := oy.route hl hr
  by_contra! hn
  have h : tollReach S W x j a (a+m) b v P := by
    refine ⟨hP,Nat.le_add_right ..,ha,hb,?_⟩
    unfold tollGain tollData tollLocal at hn
    unfold tollGain pinToll
    linarith only [hn,pathCost_add (fee W id v) x (Nat.zero_le a) (by omega : a ≤ b)]
  obtain ⟨z,hz,hgap⟩ := h.height hx ox hs ha' hf' hy oy hv
    (hH.trans (mul_le_mul_of_nonneg_left hd.le hP.le))
  exact hgap.not_ge (hclose hy oy z ⟨(hx.site (by omega : f ≤ j)).2.1.trans hz.1,
    hz.2.trans (hx.mono.monotoneOn (by omega : f+1 ≤ j) hb (by omega))⟩)

end OracleCount.GridCone
