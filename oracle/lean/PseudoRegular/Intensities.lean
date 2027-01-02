module

public import PseudoRegular.FixedLimit
import Mathlib.Tactic

/-! Optimize the common scaled intensity independently on each region. -/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {f : ℝ → ℝ} {B : Bins} {k : ℕ}

def totalCharge (f : ℝ → ℝ) (B : Bins) (u : ℝ × ℝ → ℝ) :=
  ∑ e ∈ B, charge (cellInt (energy f) e) (cellInt f e) (u e)

theorem sum_le_charge (h : H1Density f) (hb : FreePartition B) {u : ℝ × ℝ → ℝ}
    (hu : ∀ e ∈ B, 0 < u e) : regionSum f B ≤ totalCharge f B u :=
  Finset.sum_le_sum fun e he => regional_le
    (cell_nonneg (g := energy f) (fun _ _ => sq_nonneg _) hb he)
    (cell_nonneg h.nonneg hb he) (hu e he)

/-- Arbitrarily close positive rates suffice even on regions of zero energy or mass. -/
theorem choose_rates (h : H1Density f) (hb : FreePartition B) {v : ℝ} (hv : regionSum f B < v) :
    ∃ u : ℝ × ℝ → ℝ, (∀ e ∈ B, 0 < u e) ∧ totalCharge f B u < v := by
  have hne : B.Nonempty := Finset.card_pos.mp ((runs_pos hb).trans_le (runs_le_card _))
  have hc : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hne
  let δ := (v - regionSum f B) / B.card
  have hd : 0 < δ := div_pos (sub_pos.mpr hv) hc
  have h1 (e) (he : e ∈ B) : ∃ u : ℝ, 0 < u ∧
      charge (cellInt (energy f) e) (cellInt f e) u <
        regional (cellInt (energy f) e) (cellInt f e) + δ := by
    have hr := regional_glb (cell_nonneg (g := energy f) (fun _ _ => sq_nonneg _) hb he)
      (cell_nonneg h.nonneg hb he)
    obtain ⟨_,⟨u,hu,rfl⟩,_,hlt⟩ := hr.exists_between (lt_add_of_pos_right _ hd)
    exact ⟨u,hu,hlt⟩
  choose! u hu using h1
  refine ⟨u,fun e he => (hu e he).1,?_⟩
  have hl := Finset.sum_lt_sum_of_nonempty hne fun e he => (hu e he).2
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    show (B.card:ℝ)*δ = v - regionSum f B from mul_div_cancel₀ _ hc.ne'] at hl
  unfold regionSum at hl
  rwa [add_sub_cancel] at hl

theorem fixedC_glb (h : H1Density f) (hk : 0 < k) :
    IsGLB {v : ℝ | ∃ B : Bins, FreePartition B ∧ B.card ≤ k ∧
      ∃ u : ℝ × ℝ → ℝ, (∀ e ∈ B, 0 < u e) ∧ totalCharge f B u = v} (fixedC f k) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨B,hb,hc,u,hu,rfl⟩
    exact (fixedC_le h hb hc).trans (sum_le_charge h hb hu)
  intro b hlow
  have := admissible hk
  by_contra! hlt
  obtain ⟨⟨B,hb,hc⟩,hv⟩ := exists_lt_of_ciInf_lt hlt
  obtain ⟨u,hu,hu'⟩ := choose_rates h hb hv
  exact hu'.not_ge (hlow ⟨B,hb,hc,u,hu,rfl⟩)

end OracleCount.PseudoRegular
