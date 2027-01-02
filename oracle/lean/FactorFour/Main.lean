module
public import FactorFour.Ratio
import Mathlib.Tactic

/-! Least squares. With a fixed number of fitted bins the expected gap between test and training score is
four times the extra loss caused by fitting. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HaarRisk Information
variable {k n : ℕ} {w : ℝ} {s : Fin (k+1) → ℝ} {f : ℝ → ℝ}

/-- Mean excess loss of the fit. -/
def meanRisk (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, risk f s X (T X) ∂sampleLaw f n
/-- Mean improvement of the training score. -/
def meanGain (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, gain f s X (T X) ∂sampleLaw f n

theorem risk_int (hf : Density f) (hw : 0 < w) {T : (Fin n → ℝ) → Fin (k+1) → ℝ}
    (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    Integrable (fun X => risk f s X (T X)) (sampleLaw f n) := by
  have := hf.prob
  exact (loss_int hf hw hT hm).sub (integrable_const _)

theorem gain_int (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n)
    {T : (Fin n → ℝ) → Fin (k+1) → ℝ} (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    Integrable (fun X => gain f s X (T X)) (sampleLaw f n) :=
  (reference_mean hf hw hs hn).1.sub (score_int hf hw hT hm)

theorem gap_eq (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n)
    {T : (Fin n → ℝ) → Fin (k+1) → ℝ} (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    meanGap f T = meanRisk f s T + meanGain f s T := by
  have := hf.prob
  have hgi := gain_int (s := s) hf hw hs hn hT hm
  have hri := risk_int (s := s) hf hw hT hm
  obtain ⟨h1,h2⟩ := reference_mean hf hw hs hn
  have he : ∀ X : Fin n → ℝ, test f (fitted X (T X)) - score X (fitted X (T X)) =
      (risk f s X (T X) + gain f s X (T X)) +
        (test f (average f s) - score X (average f s)) := fun X => by
    have a : loss f (fitted X (T X)) = _ := loss_step hf _ _
    have b : loss f (average f s) = _ := loss_step hf _ _
    unfold risk gain
    rw [a,b]
    unfold fitted average
    ring
  have i2 : Integrable (fun X : Fin n → ℝ => test f (average f s) - score X (average f s))
    (sampleLaw f n) := (integrable_const _).sub h1
  have i1 : Integrable (fun X => risk f s X (T X) + gain f s X (T X)) (sampleLaw f n) := hri.add hgi
  unfold meanGap meanRisk meanGain
  simp only [he]
  rw [integral_add i1 i2,integral_add hri hgi,integral_sub (integrable_const _) h1,h2,
    integral_const,probReal_univ,one_smul,sub_self,add_zero]

theorem risk_eq (hf : Density f) (hw : 0 < w)
    {T : (Fin n → ℝ) → Fin (k+1) → ℝ} (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    meanRisk f s T = meanLoss f T - loss f (average f s) := by
  have := hf.prob
  unfold meanRisk meanLoss risk
  rw [integral_sub (loss_int hf hw hT hm) (integrable_const _),integral_const,probReal_univ,one_smul]

theorem squares_scores (hf : Density f) (hw : 0 < w) (hb : BestCuts f k w s) :
    Scores (squares f s) w (fun _ X t => risk f s X t) (fun _ X t => gain f s X t) := by
  intro e he
  obtain ⟨c,hc⟩ := coercive (P := squares f s) hw (loss_regular hf hw hb) hb
  obtain ⟨K,hK,h⟩ := profit_bounds hf hw hb.mem hc he
  refine ⟨K,hK,(eventually_gt_atTop 0).mono fun n hn X δ q hq _ hG t ht => ?_⟩
  exact (h n X δ q hq hG t ht).trans (by linarith [mul_le_mul_of_nonneg_left (slack_ge hn δ) hK])

/-- The limits with the scale written as widthScale n = n^(1/3). -/
theorem square_limits (hf : Density f) (hw : 0 < w) (hk : 2 ≤ k) (hb : BestCuts f k w s) :
    ∃ C > 0, ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n => widthScale n^2 * o n) atTop (𝓝 0) → (∀ n, Fits w (o n) (T n)) →
      Tendsto (fun n => widthScale n^2 * meanRisk f s (T n)) atTop (𝓝 (C/3)) ∧
      Tendsto (fun n => widthScale n^2 * meanGain f s (T n)) atTop (𝓝 C) := by
  obtain ⟨η,hη⟩ := exists_room hw hb
  obtain ⟨C,hC,h⟩ := limits (P := squares f s) hf hw hk (loss_regular hf hw hb) hb
    (fun j h0 h1 => coef_ne hf hw hb hη h0 h1) (squares_scores hf hw hb)
  refine ⟨C,hC,fun o T ho hT => h o T ho (fun n => (hT n).mem) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨risk_int hf hw (hT n).meas (hT n).mem,gain_int hf hw hb.mem hn (hT n).meas (hT n).mem,
    ae_of_all _ fun X u hu => ?_⟩
  have : score X (fitted X (T n X)) ≤ score X (fitted X u) + o n := (hT n).near X u hu
  unfold gain
  linarith

/-- **The factor four.** Let f be a positive continuously differentiable density and let s be
the unique and well determined best cuts of k ≥ 2 bins of width at least w > 0. There is a
number m > 0 with the following property. Fit k bins to n observations by least squares, up to
an error o n with n^(2/3) o n → 0 in the training score. Then the expected loss exceeds the
smallest loss by about m n^(-2/3), and the expected gap between the test and the training score
is about 4 m n^(-2/3). -/
theorem factor_four (hf : Density f) (hw : 0 < w) (hk : 2 ≤ k) (hb : BestCuts f k w s) :
    ∃ m > 0, ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * o n) atTop (𝓝 0) → (∀ n, Fits w (o n) (T n)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (meanLoss f (T n) - loss f (average f s)))
        atTop (𝓝 m) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * meanGap f (T n)) atTop (𝓝 (4*m)) := by
  obtain ⟨C,hC,h⟩ := square_limits hf hw hk hb
  refine ⟨C/3,by positivity,fun o T ho hT => ?_⟩
  simp only [scale_sq] at ho ⊢
  obtain ⟨h1,h2⟩ := h o T ho hT
  constructor
  · simpa only [risk_eq hf hw (hT _).meas (hT _).mem] using h1
  · have h3 := h1.add h2
    rw [show C/3+C = 4*(C/3) by ring] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [gap_eq hf hw hb.mem hn (hT n).meas (hT n).mem,mul_add]

end OracleCount.FactorFour
