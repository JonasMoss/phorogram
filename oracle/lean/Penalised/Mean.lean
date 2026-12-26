module
public import Penalised.Wiener
public import Penalised.Value
public import Penalised.Coercive
public import Mathlib.Analysis.Subadditive
import Mathlib.Tactic

/-! The mean tilted optimum on integer horizons. Stationarity and a linear
lower bound suffice for the limit. No random argmin or ergodic theorem. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def wiener : Measure Path := exists_wiener.choose

instance : IsProbabilityMeasure wiener := exists_wiener.choose_spec.1

theorem wiener_brownian :
    IsBrownianReal (fun t : ℝ≥0 => fun W : Path => W t) wiener :=
  exists_wiener.choose_spec.2.1

theorem stationary_shift (m : ℕ) : MeasurePreserving (shift m) wiener wiener :=
  exists_wiener.choose_spec.2.2.1 m

theorem sq_integrable : Integrable (fun W => osc W ^ 2) wiener :=
  exists_wiener.choose_spec.2.2.2

def V := ∫ W, osc W ^ 2 ∂wiener

theorem V_nonneg : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _

theorem integral_shift (m : ℕ) {F : Path → ℝ} (h : Integrable F wiener) :
    (∫ W, F (shift m W) ∂wiener) = ∫ W, F W ∂wiener := by
  have hs := stationary_shift m
  have hm : AEStronglyMeasurable F (wiener.map (shift m)) := by
    rw [hs.map_eq]
    exact h.aestronglyMeasurable
  exact (integral_map hs.measurable.aemeasurable hm).symm.trans (by rw [hs.map_eq])

theorem prefix_int (n : ℕ) : Integrable (fun W => prefixSq W n) wiener :=
  integrable_finsetSum _ fun i _ =>
    (stationary_shift i).integrable_comp_of_integrable sq_integrable

theorem prefix_mean (n : ℕ) : (∫ W, prefixSq W n ∂wiener) = n * V := by
  unfold prefixSq
  rw [integral_finsetSum _ (fun i _ => show Integrable (fun W => stepOsc W i ^ 2) wiener from
    (stationary_shift i).integrable_comp_of_integrable sq_integrable)]
  have he (i : ℕ) : (∫ W, stepOsc W i ^ 2 ∂wiener) = V := integral_shift i sq_integrable
  simp only [he, Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem account_int (n : ℕ) : Integrable (fun W => account W n) wiener :=
  (prefix_int _).add (prefix_int _)

theorem account_mean (n : ℕ) : (∫ W, account W n ∂wiener) = (2*n+1)*V := by
  simp only [account,Nat.floor_natCast]
  rw [integral_add (prefix_int _) (prefix_int _),prefix_mean,prefix_mean]
  push_cast
  ring

def mean (θ p q : ℝ) (n : ℕ) := ∫ W, value θ p q n W ∂wiener

def H (θ p q : ℝ) := sInf ((fun n : ℕ => mean θ p q n / n) '' Ici 1)

variable (θ : ℝ) {p q : ℝ}

theorem value_bounds (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (n : ℕ) (W : Path) :
    -(600 * account W n) ≤ value θ p q n W ∧
    value θ p q n W ≤ θ^2 * n^3 / 6 + p*n + 600 * account W n := by
  obtain ⟨l,h,he⟩ := attained θ p q n W
  rw [he]
  have h0 : 0 ≤ account W 0 := add_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hl,hu⟩ := h.coercive le_rfl W θ hp hq
  rw [sub_zero] at hu
  constructor <;> linarith [h.risk_nonneg W θ]

theorem value_int (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (n : ℕ) :
    Integrable (value θ p q n) wiener := by
  refine ((integrable_const (θ^2*(n:ℝ)^3/6 + p*n)).add
    ((account_int n).const_mul 600)).mono' (value_measurable _ _ _ _).aestronglyMeasurable ?_
  filter_upwards with W
  rw [Real.norm_eq_abs]
  obtain ⟨h1,h2⟩ := value_bounds θ hp hq n W
  simp only [Pi.add_apply]
  exact abs_le.mpr ⟨by linarith [show 0 ≤ θ^2*(n:ℝ)^3/6 + p*n by positivity],h2⟩

theorem mean_bounds (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (n : ℕ) :
    -(600 * ((2*n+1)*V)) ≤ mean θ p q n ∧
    mean θ p q n ≤ θ^2 * n^3 / 6 + p*n + 600 * ((2*n+1)*V) := by
  have hi := (account_int n).const_mul (600:ℝ)
  have hj := value_int θ hp hq n
  have hl := integral_mono hi.neg hj (fun W => (value_bounds θ hp hq n W).1)
  have hu := integral_mono hj ((integrable_const (θ^2*(n:ℝ)^3/6 + p*n)).add hi)
    (fun W => (value_bounds θ hp hq n W).2)
  simp only [Pi.neg_apply] at hl
  simp only [Pi.add_apply] at hu
  rw [integral_neg, integral_const_mul, account_mean] at hl
  rw [integral_add (integrable_const _) hi,integral_const_mul, account_mean,
    integral_const,probReal_univ,one_smul] at hu
  exact ⟨hl,hu⟩

theorem mean_subadditive (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    Subadditive (mean θ p q) := by
  intro m n
  have hi := value_int θ hp hq
  have hj := (stationary_shift m).integrable_comp_of_integrable (hi n)
  have h := integral_mono (hi (m+n)) ((hi m).add hj) (value_join θ p q m n)
  simp only [Pi.add_apply] at h
  rw [integral_add (hi m) hj] at h
  simpa only [mean,Function.comp_def,integral_shift m (hi n)] using h

theorem mean_lower (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (n : ℕ) :
    -(1800 * V) ≤ mean θ p q n / n := by
  have hV := V_nonneg
  by_cases hn : n = 0
  · simp [hn,hV]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  refine le_trans ?_ (mean_bounds θ hp hq n).1
  nlinarith [mul_le_mul_of_nonneg_right hn' hV]

theorem mean_bdd (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    BddBelow (range fun n : ℕ => mean θ p q n / n) :=
  ⟨_, by rintro _ ⟨n,rfl⟩; exact mean_lower θ hp hq n⟩

/-- The pointwise limiting mean cost per unit length, at every tilt in the closed strip. -/
theorem mean_limit (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    Tendsto (fun n : ℕ => mean θ p q n / n) atTop (𝓝 (H θ p q)) :=
  by simpa only [H, Subadditive.lim] using (mean_subadditive θ hp hq).tendsto_lim (mean_bdd θ hp hq)

theorem H_bounds (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    -(1800 * V) ≤ H θ p q ∧ H θ p q ≤ θ^2 / 6 + p + 1800 * V := by
  refine ⟨ge_of_tendsto (mean_limit θ hp hq) (Eventually.of_forall (mean_lower θ hp hq)),?_⟩
  have h : H θ p q ≤ mean θ p q 1 / (↑(1:ℕ):ℝ) :=
    by simpa only [H, Subadditive.lim] using (mean_subadditive θ hp hq).lim_le_div (mean_bdd θ hp hq) one_ne_zero
  have h' := (mean_bounds θ hp hq 1).2
  norm_num at h h'
  linarith

end OracleCount.Penalised.Local
