module

public import WeakTrend.Line
import SharpRisk.MassVar
import Mathlib.Tactic

/-! # The law of the cell counts for the weak line -/

open MeasureTheory Set Finset OracleCount.GeneralPilot
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n i j : ℕ} {b : ℝ}

theorem inside_ae (hb : |b| < 2) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw (wline b) n, ∀ r, X r ∈ Ioo (0:ℝ) 1 := by
  have hf := wline_h1 hb
  have h := hf.dens.reg n
  rw [hf.law_ext] at h
  filter_upwards [h] with X hX using hX.mem

theorem ext_prim {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : prim (ext f) x = prim f x := by
  refine intervalIntegral.integral_congr fun y hy => ext_eq ?_
  rw [uIcc_of_le hx.1] at hy
  exact ⟨hy.1, hy.2.trans hx.2⟩

/-- Every cell has probability 1/n. -/
theorem cell_prob (hb : |b| < 2) (hn : 0 < n) (j : Fin n) :
    (densLaw (wline b)).real (cellOf b hn ⁻¹' {j}) = 1/n := by
  have hf := wline_h1 hb
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : cellOf b hn ⁻¹' {j} =ᵐ[densLaw (wline b)] Ico (tk b n j) (tk b n (j+1)) := by
    have h2 : ∀ᵐ x ∂densLaw (wline b), x ∈ Ioo (0:ℝ) 1 := by
      have h3 : ∀ᵐ x ∂densLaw (wline b), x ∈ Ioc (0:ℝ) 1 :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
      have h4 : ∀ᵐ x ∂densLaw (wline b), x ≠ 1 := by
        have h5 : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ≠ 1 :=
          Measure.absolutelyContinuous_of_le Measure.restrict_le_self |>.ae_le
            (Measure.ae_ne volume (1:ℝ))
        exact (withDensity_absolutelyContinuous _ _).ae_le h5
      filter_upwards [h3, h4] with x h3 h4 using ⟨h3.1, lt_of_le_of_ne h3.2 h4⟩
    filter_upwards [h2] with x hx
    have a1 := cellOf_lt hb hn (i := j) j.2.le hx
    have a2 := cellOf_lt hb hn (i := j+1) j.2 hx
    change cellOf b hn x = j ↔ tk b n j ≤ x ∧ x < tk b n (j+1)
    rw [← a2, ← not_lt, ← a1, Fin.ext_iff]; omega
  rw [measureReal_congr h1, ← hf.law_ext, SharpRisk.densLaw_Ico hf.dens (tk_mem hn j.2.le).1
    (tk_lt hb hn j.2 (Nat.lt_succ_self _)).le (tk_mem hn j.2).2,
    ext_prim (tk_mem hn j.2), ext_prim (tk_mem hn j.2.le), wprim, wprim, tk_eq hn j.2,
    tk_eq hn j.2.le]
  push_cast; ring

/-- **The mean of a function of the cell counts.** -/
theorem mean_lst (hb : |b| < 2) (hn : 0 < n) (φ : List ℕ → ℝ) :
    ∫ X, φ (lst b hn X) ∂sampleLaw (wline b) n = tot n n φ / W n := by
  have := (wline_h1 hb).prob
  have h := law_counts (n := n) (cellOf_meas (b := b) hn) (cell_prob hb hn) φ
  rw [show (∫ X, φ (lst b hn X) ∂sampleLaw (wline b) n) = _ from h, W]
  have h1 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (0:ℝ) < (n:ℝ)^n := pow_pos (by exact_mod_cast hn) n
  field_simp

theorem lst_length (hn : 0 < n) (X : Fin n → ℝ) : (lst b hn X).length = n := by simp [lst, cnt]

theorem integrable_lst (hb : |b| < 2) (hn : 0 < n) (φ : List ℕ → ℝ) :
    Integrable (fun X => φ (lst b hn X)) (sampleLaw (wline b) n) := by
  have := (wline_h1 hb).prob
  have hm : Measurable fun X : Fin n → ℝ => fun r => cellOf b hn (X r) :=
    Measurable.of_eval fun r => (cellOf_meas hn).comp (measurable_pi_apply r)
  obtain ⟨C, hC⟩ := (Set.finite_range fun ω : Fin n → Fin n => |φ (cnt ω)|).bddAbove
  refine Integrable.of_bound ((Measurable.of_discrete (f := fun ω : Fin n → Fin n =>
    φ (cnt ω))).comp hm).aestronglyMeasurable C (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs]
  exact hC ⟨fun r => cellOf b hn (X r), rfl⟩

end OracleCount.WeakTrend
