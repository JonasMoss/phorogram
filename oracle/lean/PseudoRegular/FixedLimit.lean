module

public import PseudoRegular.Subdivision
public import PseudoRegular.FineLimit
import Mathlib.Tactic

/-! The optimal deterministic constants decrease to K J. -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

def equalRegions (n : ℕ) := subdivide {(0,1)} (fun _ => n+1)

theorem equalRegions_free (n : ℕ) : FreePartition (equalRegions n) :=
  subdivide_free unit_free (fun _ _ => Nat.succ_pos _)

theorem equalRegions_eq (n : ℕ) : equalRegions n = tiles 0 (1/((n:ℝ)+1)) (n+1) := by
  simp [equalRegions,subdivide,rateWidth]

theorem equalRegions_card (n : ℕ) : (equalRegions n).card ≤ n+1 := by
  rw [equalRegions_eq,tiles]
  exact Finset.card_image_le.trans (Finset.card_range _).le

theorem equalRegions_fine : Fine equalRegions := by
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
    with n hn e he
  rw [equalRegions_eq] at he
  obtain ⟨i,_,rfl⟩ := mem_tiles.mp he
  refine lt_of_eq_of_lt ?_ hn
  simp only [tile]
  push_cast
  ring

theorem fixedC_tendsto {f : ℝ → ℝ} (h : H1Density f) :
    Tendsto (fixedC f) atTop (𝓝 (limitingC f)) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (regionSum_limit h equalRegions_free equalRegions_fine)
    (fun n => limitingC_le h (Nat.succ_pos n))
    (fun n => fixedC_le h (equalRegions_free n) (equalRegions_card n))

/-- Stage A. These are deterministic regional costs, before the sample limit. -/
theorem fixed_constants {f : ℝ → ℝ} (h : H1Density f) :
    fixedC f 1 = regularK * (∫ x in (0:ℝ)..1, deriv f x ^ 2)^(1/3:ℝ) ∧
    AntitoneOn (fixedC f) (Ici 1) ∧
    Tendsto (fixedC f) atTop
      (𝓝 (regularK * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) :=
  ⟨fixedC_one h,fun _ hk _ _ hkl => fixedC_anti h hk hkl, fixedC_tendsto h⟩

end OracleCount.PseudoRegular
