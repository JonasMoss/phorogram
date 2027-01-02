module
public import Penalised.FastRigidityRound
import Mathlib.Tactic

/-! Exact patch score decomposition into a common endpoint potential, cubic penalty, translated cross term and sum of noise squares. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityScore
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalWindow SurvivalFeasible SurvivalGrid RigidityUniform RigidityMass
open scoped Classical

variable {m k : ℕ} {G : Grid m} {z : Vec m} {M t x y : ℝ} {D : Bins}

def base (G : Grid m) (z : Vec m) (t x : ℝ) :=
  SurvivalPenalty.potential x (t * RefreshPrune.noise G z x) -
    2*√6*t*RigidityArea.area G (RefreshPrune.noise G z) x

def noiseSq (G : Grid m) (z : Vec m) (t : ℝ) (e : ℝ × ℝ) :=
  (t * (RefreshPrune.noise G z e.2 - RefreshPrune.noise G z e.1))^2 / (e.2-e.1)

theorem edge (G : Grid m) (z : Vec m) (t : ℝ) (h : x < y) :
    LongResponse.Interlace.edge (path G (t • z)) x y =
      base G z t y - base G z t x - SurvivalPenalty.loss (y-x)
        + √6*t*RigidityArea.cross G (RefreshPrune.noise G z) x y + noiseSq G z t (x,y) := by
  rw [SurvivalPenalty.identity (u := t*RefreshPrune.noise G z x) (v := t*RefreshPrune.noise G z y) h
    (by rw [RefreshPrune.path_eq,RefreshPrune.path_eq])]
  simp only [base,SurvivalPenalty.remainder,noiseSq,RigidityArea.cross]
  ring

theorem identity (z : Vec m) (t : ℝ) (hd : piece G x y D) (hs : x < y) :
    PressureGrid.gain G (t • z) D =
      base G z t y - base G z t x - SurvivalCompare.energy D +
        √6*t*RigidityChain.total G z D + ∑ e ∈ D, noiseSq G z t e := by
  unfold PressureGrid.gain SurvivalCompare.energy RigidityChain.total
  rw [← ShapePatch.sum_sub hd.1 hs (base G z t),← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ he => edge G z t (hd.1.proper _ he).2.1

theorem local_noise (H : Good G z M) (hx : aligned G x) (hy : aligned G y)
    (hs : y-x ∈ Icc (1/2:ℝ) 2) : |RefreshPrune.noise G z y - RefreshPrune.noise G z x| ≤ 2*M := by
  have hm := H.scale
  have h : |y-(x+1)| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hs.1,hs.2])
  have ha : aligned G (x+1) := by simpa using RigidityArea.shift G hx H.unit 1
  have h₁ := (RigidityLeaf.increment H ha hy h).trans (mul_le_of_le_one_right hm
    (by simpa using sqrt_le_sqrt h))
  have h₂ : |RefreshPrune.noise G z (x+1)-RefreshPrune.noise G z x| ≤ M := by simpa using RigidityTranslate.integer H hx G.size
  exact (abs_sub_le _ (RefreshPrune.noise G z (x+1)) _).trans (by linarith)

theorem noise_bounds (H : Good G z M) (hd : piece G x y D) (t : ℝ) :
    0 ≤ ∑ e ∈ D, noiseSq G z t e ∧
    (∑ e ∈ D, noiseSq G z t e) ≤ D.card * (8*t^2*M^2) := by
  have he (e) (h : e ∈ D) : 0 ≤ noiseSq G z t e ∧ noiseSq G z t e ≤ 8*t^2*M^2 := by
    have hh := hd.2 e h
    have hn := local_noise H (align (hd.1.knots _ h).1) (align (hd.1.knots _ h).2) hh
    have hp : 0 < e.2-e.1 := by linarith [hh.1]
    have hw := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs] at hw
    unfold noiseSq
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ hp,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg t),
      mul_le_mul_of_nonneg_left hh.1 (by positivity : 0 ≤ t^2*M^2)]
  exact ⟨Finset.sum_nonneg fun e h => (he e h).1,by
    simpa using Finset.sum_le_card_nsmul D _ _ fun e h => (he e h).2⟩

theorem lower (hd : piece G x y D) : squares D ≤ SurvivalCompare.energy D :=
  Finset.sum_le_sum fun _ he => SurvivalPenalty.lower (hd.2 _ he).1

theorem upper (hk : (0:ℝ) < k) (hd : piece G x y D) (hc : (D.card:ℝ) ≤ 4*k)
    (he : ∀ e ∈ D, e.2-e.1 ∈ Icc (1:ℝ) (1+5/(k:ℝ))) :
    SurvivalCompare.energy D ≤ 200/(k:ℝ) ∧ deviation D ≤ 20 := by
  have h₁ (e) (h : e ∈ D) : |e.2-e.1-1| ≤ 5/(k:ℝ) :=
    abs_le.mpr (by constructor <;> linarith [(he e h).1,(he e h).2,show (0:ℝ) ≤ 5/k by positivity])
  have h₂ (e) (h : e ∈ D) : SurvivalPenalty.loss (e.2-e.1) ≤ 2*(5/(k:ℝ))^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (h₁ e h) 2
    rw [sq_abs] at hh
    exact mul_le_mul (by linarith [(hd.2 e h).2]) hh (sq_nonneg _) (by norm_num)
  have a := Finset.sum_le_card_nsmul D _ _ h₁
  have b := Finset.sum_le_card_nsmul D _ _ h₂
  rw [nsmul_eq_mul] at a b
  constructor
  · exact b.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp; ring))
  exact a.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp; ring))

end OracleCount.Penalised.Extreme.Fast.RigidityScore
