module

public import PseudoRegular.RoughBand
public import PseudoRegular.RoughBudget
public import PseudoRegular.RoughMoment
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


private theorem budget_sum (m : ℕ) :
    (∑ q ∈ Finset.range (m+1), (1/((q:ℝ)+1)-1/(q+2))) ≤ 1 := by
  have h := Finset.sum_range_sub' (fun q : ℕ => 1/((q:ℝ)+1)) (m+1)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,div_one,add_assoc,
    show (1:ℝ)+1 = 2 by norm_num] at h
  rw [h]
  exact sub_le_self _ (by positivity)

/-- An eighth-moment envelope over all spacings, with half of the
deterministic penalty left in reserve. -/
theorem scan_moment : ScanMoment := by
  obtain ⟨C,hC,hsl⟩ := rough_slack
  obtain ⟨D,hD,hw⟩ := rough_witness C hC
  refine ⟨D,hD,?_⟩
  filter_upwards [hsl,rough_budget,eventually_gt_atTop 1] with L hS hB hl
  intro δ hd m j _
  let I := {r : ScanRun m j // L ≤ r.len δ ∧ r.len δ ≤ 2*L}
  let X := fun g (r : I) => (r.val.noise δ g - r.val.gap δ/2) / √(L*log L)
  have hL := zero_lt_one.trans hl
  have hp : 0 < √(L*log L) := sqrt_pos.mpr (mul_pos hL (log_pos hl))
  have h : ∀ t : ℝ, 1 ≤ t → ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      gaussLaw.real E ≤ exp (-t) ∧ ∀ g ∉ E, ∀ i, X g i ≤ C*t := by
    intro t ht
    have hq (q : ℕ) := hB q t (Nat.cast_nonneg _) ht
    choose E hm he hg using fun q : ℕ => rough_band (t := t) hd hl.le q m j (hq q).1
    refine ⟨⋃ q ∈ Finset.range (m+1), E q,
      Finset.measurableSet_biUnion _ (fun q _ => hm q),?_,?_⟩
    · refine (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum (fun q _ => (he q).trans (hq q).2)).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (exp_pos _).le (budget_sum m)
    intro g hgood i
    obtain ⟨r,h1,h2⟩ := i
    have hfit := r.fit
    have hm' : r.q ≤ m := (Nat.le_mul_of_pos_right r.q r.hw).trans (by omega)
    have hne : g ∉ E r.q := fun e => hgood (Set.mem_iUnion₂.mpr
      ⟨r.q,Finset.mem_range.mpr (Nat.lt_succ_of_le hm'),e⟩)
    apply (div_le_iff₀ hp).mpr
    exact (sub_le_sub (hg r.q g hne r rfl h1 h2) (le_refl (r.gap δ/2))).trans
      (hS δ hd m j r h1 h2 t ht)
  obtain ⟨V,hi,he,hg⟩ := hw X h
  refine ⟨V,hi,he,?_⟩
  filter_upwards [hg] with g hgood
  intro r h1 h2
  exact (div_le_iff₀ hp).mp (hgood ⟨r,h1,h2⟩)

end OracleCount.PseudoRegular
