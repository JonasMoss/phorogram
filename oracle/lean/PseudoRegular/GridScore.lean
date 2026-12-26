module

public import PseudoRegular.BlockScore
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real SharpRisk PriceLimit SharpCount.Mesh
open scoped Topology
local notation "Path" => C(unitInterval, ℝ)
variable {δ B τ d : ℝ} {X : ℝ → Path → ℝ} {j : ℕ} {f : ℤ → (blockTimes j → ℝ) → ℝ}

def gridScore (δ τ d : ℝ) (f : ℤ → (blockTimes j → ℝ) → ℝ) (g : ℕ → ℝ) (z : ℝ) :=
  √τ * scoreGrid δ τ f (z/√τ) (sampledValues j d g)

def gridCap (B : ℝ) := B * (2*exp 3 + 3)

theorem gridCap_le (hb : 1 ≤ B) : B ≤ gridCap B := by
  unfold gridCap
  exact le_mul_of_one_le_right (zero_le_one.trans hb) (by linarith [exp_pos 3])

theorem ScoreFit.bounded (hf : ScoreFit X δ τ B f) (hb : 0 ≤ B) (x : ℝ)
    (w : blockTimes j → ℝ) : scoreGrid δ τ f x w ∈ Icc (0:ℝ) B := by
  unfold scoreGrid
  split
  · exact hf.bound _ _
  exact ⟨le_rfl,hb⟩

theorem ScoreFit.grid_meas (hf : ScoreFit X δ τ B f) (x : ℝ) :
    Measurable (scoreGrid δ τ f x) :=
  (scoreGrid_meas _ _ hf.meas).comp (measurable_const.prodMk measurable_id)

theorem ScoreFit.mean_grid (hf : ScoreFit X δ τ B f) (hd : 0 < d) (z : ℝ) :
    (∫ g, gridScore δ τ d f g z ∂gaussLaw) =
      √τ * ∫ w, scoreGrid δ τ f (z/√τ) (blockValues j w) ∂unitBrownianLaw := by
  unfold gridScore
  rw [integral_const_mul,← integral_map (sampledValues_meas j d).aemeasurable
    (hf.grid_meas (z/√τ)).aestronglyMeasurable,sampledValues_law hd,
    integral_map (blockValues_meas j).aemeasurable (hf.grid_meas _).aestronglyMeasurable]

theorem ScoreFit.mean_err (hf : ScoreFit X δ τ B f) (h : BlockScore X B)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hl : 1 ≤ lgt τ) (x : ℝ) :
    |(∫ w, scoreGrid δ τ f x (blockValues j w) ∂unitBrownianLaw) -
      ∫ w, X (scoreLevel δ x) w ∂unitBrownianLaw| ≤ 3*B*exp (-(8*lgt τ)) := by
  have hm := hf.bounded (zero_le_one.trans h.pos) x
  have hi : Integrable (fun w => scoreGrid δ τ f x (blockValues j w)) unitBrownianLaw :=
    integrable_of_le_of_le ((hf.grid_meas x).comp (blockValues_meas j)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (hm _).1) (Eventually.of_forall fun _ => (hm _).2)
      (integrable_const _) (integrable_const _)
  rw [← integral_sub hi (h.int _)]
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono (hi.sub (h.int _)).abs hf.integrable
      (scoreErr_all h hδ h1 hl f x)).trans hf.mean)

theorem ScoreFit.local_mean (hf : ScoreFit X δ τ B f) (h : BlockScore X B)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hl : 1 ≤ lgt τ) (x : ℝ) :
    (∫ w, scoreGrid δ τ f x (blockValues j w) ∂unitBrownianLaw) ≤
      gridCap B * exp (-|x|) := by
  by_cases hx : |x| ≤ 8*lgt τ
  · have h2 := (abs_le.mp (hf.mean_err h hδ h1 hl x)).2
    have h3 := h.mean ((scoreLevel_close hδ x).trans h1)
    have h4 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hx))
      (show 0 ≤ 3*B by linarith [h.pos])
    unfold gridCap
    linarith
  simp only [scoreGrid,ite_eq_right hx,integral_zero]
  exact mul_nonneg (zero_le_one.trans (h.pos.trans (gridCap_le h.pos))) (exp_pos _).le

theorem ScoreFit.local_grid (hf : ScoreFit X δ τ B f) (h : BlockScore X B)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hl : 1 ≤ lgt τ) (hd : 0 < d) (ht : (4:ℝ)^j*d = τ) :
    Local d (4^j) (gridCap B) (gridScore δ τ d f) where
  meas := by
    have h2 : Measurable (fun p : (ℕ → ℝ) × ℝ => (p.2/√τ,sampledValues j d p.1)) :=
      (measurable_snd.div_const _).prodMk ((sampledValues_meas j d).comp measurable_fst)
    exact measurable_const.mul ((scoreGrid_meas _ _ hf.meas).comp h2)
  dep := by
    intro z g g' hg
    dsimp only [gridScore]
    rw [sampledValues_dep j d hg]
  nonneg := fun _ _ => mul_nonneg (sqrt_nonneg _) (hf.bounded (zero_le_one.trans h.pos) _ _).1
  le := by
    intro g z
    have ht' : ((4^j:ℕ):ℝ)*d = τ := by exact_mod_cast ht
    rw [ht',mul_comm (gridCap B)]
    exact mul_le_mul_of_nonneg_left
      ((hf.bounded (zero_le_one.trans h.pos) _ _).2.trans (gridCap_le h.pos)) (sqrt_nonneg _)
  mean := by
    intro z
    have ht' : ((4^j:ℕ):ℝ)*d = τ := by exact_mod_cast ht
    rw [ht',hf.mean_grid hd,mul_comm (gridCap B),mul_assoc]
    have hm := hf.local_mean h hδ h1 hl (z/√τ)
    rw [abs_div,abs_of_nonneg (sqrt_nonneg τ)] at hm
    exact mul_le_mul_of_nonneg_left hm (sqrt_nonneg _)
  far := by
    intro g z hz _
    have ht' : ((4^j:ℕ):ℝ)*d = τ := by exact_mod_cast ht
    rw [ht'] at hz ⊢
    have h0 : 0 < τ := ht ▸ by positivity
    have he : 8*lgt τ < |z/√τ| := by
      rw [abs_div,abs_of_nonneg (sqrt_nonneg _),lt_div_iff₀ (sqrt_pos.mpr h0)]
      linarith
    rw [gridScore,scoreGrid,ite_eq_right he.not_ge,mul_zero]
    have : 0 ≤ gridCap B := zero_le_one.trans (h.pos.trans (gridCap_le h.pos))
    positivity

end OracleCount.PseudoRegular
