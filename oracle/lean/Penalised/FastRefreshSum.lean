module
public import Penalised.FastRefreshBatch
import Mathlib.Tactic

/-! Two aggregate errors control the full Gaussian scale correlation. Local retention and massBad estimates may vary from block to block. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshSum
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {G : κ → RefreshBatch.Batch ι} {live : Finset ι}

def weight (A : RefreshBatch.Batch ι) := RefreshMask.budget A.mask
def massBad (G : κ → RefreshBatch.Batch ι) := ∑ j, (joint ι).real (G j).bad
def caps (G : κ → RefreshBatch.Batch ι) := ∑ j, (G j).cap ^ 2
def exposure (G : κ → RefreshBatch.Batch ι) := ∑ j, (joint ι).real (G j).miss * weight (G j)

theorem weight_nonneg (A : RefreshBatch.Batch ι) : 0 ≤ weight A :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem mass (hs : Splits G live) : ∑ j, weight (G j) = live.card := by
  have h (i : ι) : ∑ j, (joint ι).real ((G j).mask.keep i) =
      if i ∈ live then (1:ℝ) else 0 := by
    have hi (j : κ) : Integrable (((G j).mask.keep i).indicator (1 : (ι → ℝ) → ℝ)) (joint ι) :=
      (integrable_const _).indicator ((G j).mask.meas i)
    have he := integral_finsetSum Finset.univ (fun j _ => hi j)
    simp only [hs _ i] at he
    simp_rw [integral_indicator_one ((G _).mask.meas i)] at he
    simpa using he.symm
  simp only [weight,RefreshMask.budget]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp

theorem one (A : RefreshBatch.Batch ι) (B : ℝ) :
    RefreshBatch.cost A B ≤ 2 * ((√((joint ι).real A.bad * (2*B)^2) * √(weight A)) +
      |A.cap| * √((joint ι).real A.miss * weight A)) := by
  have hw := weight_nonneg A
  have h₁ : 0 ≤ (joint ι).real A.bad := measureReal_nonneg
  have h₂ : 0 ≤ (joint ι).real A.miss := measureReal_nonneg
  have hs (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x+y) ≤ √x + √y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity : 0 ≤ x+y)]
    nlinarith [sq_sqrt hx,sq_sqrt hy,mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]
  unfold RefreshBatch.cost
  change 2 * _ * √(weight A) ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  refine (mul_le_mul_of_nonneg_right (hs _ _ (by positivity) (by positivity))
    (sqrt_nonneg _)).trans_eq ?_
  rw [add_mul,sqrt_mul h₂,sqrt_sq_eq_abs,sqrt_mul h₂]
  ring

theorem sum_cost (hs : Splits G live) (B : ℝ) :
    (∑ j, RefreshBatch.cost (G j) B)^2 ≤
      8 * (massBad G * (2*B)^2 * live.card + caps G * exposure G) := by
  let u := fun j => √((joint ι).real (G j).bad * (2*B)^2)
  let v := fun j => √(weight (G j))
  let w := fun j => √((joint ι).real (G j).miss * weight (G j))
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |(G j).cap|) w
  have hu (j) : u j ^ 2 = (joint ι).real (G j).bad * (2*B)^2 :=
    sq_sqrt (mul_nonneg measureReal_nonneg (sq_nonneg _))
  have hv (j) : v j ^ 2 = weight (G j) := sq_sqrt (weight_nonneg _)
  have hw (j) : w j ^ 2 = (joint ι).real (G j).miss * weight (G j) :=
    sq_sqrt (mul_nonneg measureReal_nonneg (weight_nonneg _))
  simp_rw [hu,hv] at h₁
  rw [mass hs,← Finset.sum_mul] at h₁
  simp_rw [hw,sq_abs] at h₂
  have h : ∑ j, RefreshBatch.cost (G j) B ≤ ∑ j, 2 * (u j * v j + |(G j).cap| * w j) :=
    Finset.sum_le_sum fun j _ => one _ _
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  have hn : 0 ≤ ∑ j, RefreshBatch.cost (G j) B := Finset.sum_nonneg fun _ _ => by unfold RefreshBatch.cost; positivity
  unfold massBad caps exposure
  linarith only [h₁,h₂,pow_le_pow_left₀ hn h 2,
    sq_nonneg ((∑ j, u j * v j) - ∑ j, |(G j).cap| * w j)]


open PressureScore

theorem square_bound {m : ℕ} {g : Vec m → ℝ} {t B : ℝ} (A : RefreshBatch.Frame ι m)
    (hg : Statistic g) (hb : ∀ z, |g z| ≤ B) (hs : Splits G A.live)
    (hv : ∀ j, ValidFor (G j) (observed A g t) A.live) :
    (corr g t)^2 ≤
      8 * (massBad G * (2*B)^2 * A.live.card + caps G * exposure G) := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (correlation A hg hb hs hv) 2).trans (sum_cost hs B)

end OracleCount.Penalised.Extreme.Fast.RefreshSum
