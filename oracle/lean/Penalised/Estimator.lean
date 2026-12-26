module
public import Penalised.Rate
import Mathlib.Tactic

/-! A sample-only choice and a tail expectation bound for the scaled losses. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

/-- Select a near-maximiser without access to f. For inadmissible inputs use a
single bin. This is an existence construction, not a computational algorithm. -/
def estimator (n : ℕ) (w price δ : ℝ) : (Fin n → ℝ) → Bins :=
  if h : 0 < w ∧ w ≤ 1 ∧ 0 ≤ price ∧ 0 < δ then
    (exists_fit n h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else fun _ => {(0,1)}

theorem estimator_spec (n : ℕ) {w price δ : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hp : 0 ≤ price) (hd : 0 < δ) :
    Coded (estimator n w price δ) ∧
    ∀ X, NearMax w δ (lsScore X price) (estimator n w price δ X) := by
  rw [estimator, dite_eq_left ⟨hw,hw',hp,hd⟩]
  exact (exists_fit n hw hw' hp hd).choose_spec

/-- Every positive fixed total tolerance works for this rate. -/
theorem estimator_rate {f : ℝ → ℝ} {c price δ : ℝ} {w : ℕ → ℝ}
    (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ price) (hd : 0 < δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      RiskBounds (iidLaw (densLaw f) n)
        (scaledLoss f (estimator n (w n) price δ) ((n:ℝ)^(2/3:ℝ))) M M := by
  obtain ⟨M,hM,ha⟩ := h1_expected_rate hf hc hw (add_nonneg hp hd.le)
  refine ⟨M,hM,?_⟩
  filter_upwards [ha,width_window hc zero_lt_one hw] with n hn h
  obtain ⟨hcode,hmax⟩ := estimator_spec n h.2.1 h.2.2.1 hp hd
  exact hn price δ hp hd.le
    (add_le_add_right (mul_le_of_le_one_left hd.le h.2.2.1) _) _
    (hcode.loss_measurable hf (fun X => (hmax X).valid.1)).aestronglyMeasurable
    (Eventually.of_forall hmax)

/-- Uniformly bounded second moments give a quantitative uniform integrability
estimate, valid also on sample spaces changing with n. -/
theorem RiskBounds.tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : Ω → ℝ} {a b t : ℝ} (h : RiskBounds μ L a b) (ht : 0 < t) :
    (∫ x in {x | t < |L x|}, |L x| ∂μ) ≤ b/t := by
  let s := {x | t < |L x|}
  have hle : ∀ᵐ x ∂μ.restrict s, |L x| ≤ L x ^ 2 / t := by
    have hm : NullMeasurableSet s μ :=
      nullMeasurableSet_lt aemeasurable_const h.int.aemeasurable.norm
    filter_upwards [ae_restrict_mem₀ hm] with x hx
    rw [le_div_iff₀ ht, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (le_of_lt hx) (abs_nonneg _)
  refine (integral_mono_ae (h.int.abs.restrict) ((h.int_sq.div_const t).restrict)
    hle).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right ((setIntegral_le_integral h.int_sq
    (Eventually.of_forall fun _ => sq_nonneg _)).trans h.second) ht.le

end OracleCount.Penalised
