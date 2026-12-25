module

public import JumpRisk.Tree.Clip

/-! # The exponentials of the selection step for a random fit

The candidates come from one sample and the score from another one. Measurability, bounds and the
mean over both samples. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M : ℝ} {f : ℝ → ℝ} {n : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem measurable_edev {Ω : Type*} [MeasurableSpace Ω] {G G₀ : Ω → ℝ → ℝ} {Z : Ω → κ → ℝ}
    (hf : Measurable f) (hG : Measurable (Function.uncurry G))
    (hG₀ : Measurable (Function.uncurry G₀)) (hZ : Measurable Z) (L : ℕ) :
    Measurable fun ω => edev M f (G ω) (G₀ ω) L (Z ω) := by
  have : SFinite (densLaw f) := by unfold densLaw; infer_instance
  have h4 : ∀ {G : Ω → ℝ → ℝ}, Measurable (Function.uncurry G) →
      Measurable fun ω => sqDist (G ω) f := fun {G} h => by
    simp only [sqDist_eq]
    have h1 : Measurable fun p : Ω × ℝ => (Function.uncurry G p - f p.2) ^ 2 := by fun_prop
    exact measurable_int (G := fun ω x => (G ω x - f x) ^ 2) _ h1
  have h5 := measurable_int (densLaw f) hG
  have h6 := measurable_int (densLaw f) hG₀
  have h7 := measurable_emp hZ hG
  have h8 := measurable_emp hZ hG₀
  have h9 := h4 hG
  have h10 := h4 hG₀
  unfold edev dev
  fun_prop

theorem edev_le (h : Box M f) (hM : 0 < M) {g g₀ : ℝ → ℝ} (hg : Cand M g) (hg₀ : Cand M g₀) (L : ℕ)
    (Y : κ → ℝ) : |edev M f g g₀ L Y| ≤ Real.exp (Fintype.card κ / (16 * M) * (8 * M)) := by
  have := h.prob
  have h1 : ∀ {g}, Cand M g → |∫ x, g x ∂densLaw f| ≤ M := fun {g} hg => by
    have h0 : ∀ x, ‖g x‖ ≤ M := hg.abs_le
    simpa using norm_integral_le_of_norm_le_const (μ := densLaw f) (ae_of_all _ h0)
  have h2 := abs_le.mp (abs_emp_le hM.le hg.abs_le Y)
  have h3 := abs_le.mp (abs_emp_le hM.le hg₀.abs_le Y)
  have h4 := abs_le.mp (h1 hg)
  have h5 := abs_le.mp (h1 hg₀)
  rw [edev, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h6 : 0 ≤ 32 * M / Fintype.card κ * L := by positivity
  unfold dev
  linarith [sqDist_nonneg g f, sqDist_nonneg g₀ f, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

variable [Nonempty κ]

theorem edev_prod (h : Box M f) (hM : 0 < M) (T T₀ : Tree) (L : ℕ) :
    Integrable (fun p : (ι → ℝ) × (κ → ℝ) => edev M f (cand M p.1 T) (cand M p.1 T₀) L p.2)
      ((Measure.pi fun _ => densLaw f).prod (Measure.pi fun _ => densLaw f)) ∧
    ∫ p : (ι → ℝ) × (κ → ℝ), edev M f (cand M p.1 T) (cand M p.1 T₀) L p.2
      ∂(Measure.pi fun _ => densLaw f).prod (Measure.pi fun _ => densLaw f) ≤
      Real.exp (-2) ^ L := by
  have := h.prob
  have hi : Integrable (fun p : (ι → ℝ) × (κ → ℝ) =>
      edev M f (cand M p.1 T) (cand M p.1 T₀) L p.2)
      ((Measure.pi fun _ => densLaw f).prod (Measure.pi fun _ => densLaw f)) :=
    integrable_bdd (measurable_edev h.meas (measurable_cand measurable_fst T)
      (measurable_cand measurable_fst T₀) measurable_snd L)
      fun p => edev_le h hM (cand_cand hM.le _ T) (cand_cand hM.le _ T₀) L p.2
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const _) fun Y =>
    dev_mean h hM (cand_cand hM.le Y T) (cand_cand hM.le Y T₀) L).trans_eq (by simp)

end OracleCount.JumpRisk
