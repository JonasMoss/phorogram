module
public import Penalised.FastRigidityRates
import Mathlib.Tactic

/-! Affine height scores for the phase classes. On the uniform event the true maximizer meets both the length and height restrictions. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityHeight
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalMenu SurvivalFeasible RigidityBalance RigidityTheorem
open scoped Classical

abbrev Heights := ℝ × ℝ → ℝ

def midpoint (e : ℝ × ℝ) := √6*(e.1+e.2)/2
def fitted (Y : ℝ → ℝ) : Heights := fun e => (Y e.2-Y e.1)/(e.2-e.1)
def score (Y : ℝ → ℝ) (D : Bins) (a : Heights) :=
  ∑ e ∈ D, (2*a e*(Y e.2-Y e.1)-(a e)^2*(e.2-e.1)-1)

def narrow (D : Bins) := ∀ e ∈ D, e.2-e.1 ∈ Icc (19/20:ℝ) (21/20)
def close (D : Bins) (a : Heights) := ∀ e ∈ D, |a e-midpoint e| ≤ 1/4

variable {m k d : ℕ} {G : Grid m} {z : Vec m} {M t : ℝ} {D : Bins} {a : Heights}

theorem below (hd : legal G D) (z : Vec m) (a : Heights) :
    score (path G z) D a ≤ PressureGrid.gain G z D := by
  apply Finset.sum_le_sum
  intro e he
  rw [LongResponse.Interlace.center _ (a e) (hd.1.proper _ he).2.1]
  linarith only [div_nonneg (sq_nonneg (path G z e.2-path G z e.1-a e*(e.2-e.1)))
    (sub_nonneg.mpr (hd.1.proper _ he).2.1.le)]

theorem equality (hd : legal G D) (z : Vec m) :
    score (path G z) D (fitted (path G z)) = PressureGrid.gain G z D := by
  apply Finset.sum_congr rfl
  intro e he
  rw [LongResponse.Interlace.center _ (fitted (path G z) e) (hd.1.proper _ he).2.1]
  rw [fitted,div_mul_cancel₀ _ (sub_pos.mpr (hd.1.proper _ he).2.1).ne']
  ring

theorem jumps (hn : narrow D) (ha : close D a) {e f} (he : e ∈ D) (hf : f ∈ D)
    (hs : e.2 = f.1) : a f - a e ∈ Icc (1:ℝ) 4 := by
  have hm : 19/10 ≤ f.1+f.2-(e.1+e.2) ∧ f.1+f.2-(e.1+e.2) ≤ 21/10 :=
    by constructor <;> linarith [(hn e he).1,(hn e he).2,(hn f hf).1,(hn f hf).2]
  have h₁ := mul_le_mul (show 2 ≤ √6 from (le_sqrt (by norm_num) (by norm_num)).mpr
    (by norm_num)) hm.1 (by norm_num) (sqrt_nonneg _)
  have h₂ := mul_le_mul (show √6 ≤ 3 from sqrt_le_iff.mpr (by norm_num)) hm.2
    (by linarith [hm.1]) (by norm_num)
  have hu := abs_le.mp (ha _ he)
  have hv := abs_le.mp (ha _ hf)
  unfold midpoint at hu hv
  constructor <;> linarith

theorem widths (h : Rigid G D k M) (hk : 400*303000*M^4 ≤ (k:ℝ)) : narrow D := by
  intro e he
  have hh : |e.2-e.1-1| ≤ 1/20 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ (by linarith [h.large] : (0:ℝ) < k)
    linarith only [RigidityPhase.single h he,hk]
  constructor <;> linarith [abs_le.mp hh]

theorem small (P : Params G z k d M t) (hk : 400*303000*M^4 ≤ (k:ℝ)) : t*M ≤ 1/16 := by
  have ht := P.pos
  have h₁ : M ≤ M^4 := by simpa using pow_le_pow_right₀ P.threshold (by decide : 1 ≤ 4)
  have h₂ : 64*M ≤ (k:ℝ) := by linarith [P.threshold]
  have hs : 1 ≤ √k := (le_sqrt zero_le_one (Nat.cast_nonneg _)).mpr (by linarith [P.large])
  have hb := (le_mul_of_one_le_right (by positivity : 0 ≤ k*t) hs).trans P.noise
  linarith only [mul_le_mul_of_nonneg_right h₂ ht,hb]

theorem heights (P : Params G z k d M t) (hk : 400*303000*M^4 ≤ (k:ℝ)) (hd : legal G D) :
    close D (fitted (path G (t • z))) := by
  intro e he
  have hh := hd.1.knots e he
  have hn := RigidityScore.local_noise P.good (align hh.1) (align hh.2) (hd.2 e he)
  have hs := sub_pos.mpr (hd.1.proper e he).2.1
  rw [fitted,RefreshPrune.path_eq,RefreshPrune.path_eq,div_sub' hs.ne',
    abs_div,abs_of_pos hs,div_le_iff₀ hs]
  unfold midpoint
  rw [show √6*e.2^2/2+t*RefreshPrune.noise G z e.2 -
    (√6*e.1^2/2+t*RefreshPrune.noise G z e.1) - (e.2-e.1)*(√6*(e.1+e.2)/2) =
    t*(RefreshPrune.noise G z e.2 - RefreshPrune.noise G z e.1) by ring]
  rw [abs_mul,abs_of_nonneg P.pos]
  linarith only [mul_le_mul_of_nonneg_left hn P.pos,small P hk,(hd.2 e he).1]

end OracleCount.Penalised.Extreme.Fast.RigidityHeight
