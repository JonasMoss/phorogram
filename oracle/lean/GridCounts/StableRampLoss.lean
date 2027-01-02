module
public import GridCounts.StableRampValue
public import GridCounts.StableRampPath
public import GridCounts.ConeMinimizer
import Mathlib.Tactic

/-! # Comparing increments by opposite ramps

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The sum of the two minimum cost changes cancels the chord correction. A discrepancy between two near minimizers forces this sum to be negative. On the other intervals the quadratic coefficient of a single optimum suffices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r a b h γ : ℝ} {x y : ℕ → ℝ} {j m : ℕ} {W : ℝ → ℝ}

def rampLoss (S : Set ℝ) (r a b h : ℝ) (W : ℝ → ℝ) :=
  -rampValue S r a b h W - rampValue S r a b (-h) W

theorem turnNear.rampValue_le (hx : turnNear S 0 r γ W x j) (hf : (S ∩ Icc 0 r).Finite)
    (a b h : ℝ) : rampValue S r a b h W ≤ γ + rampScore W r a b h x j := by
  have he := (hx.1.minimum (P := fun _ _ => True) trivial hf (fee (rampTilt W a b h) id 0)).2
    (mem_routeCosts.mpr ⟨x,j,hx.1,trivial,rfl⟩)
  rw [hx.1.rampTilt_cost] at he
  unfold rampValue rampScore segmentValue
  linarith only [he,hx.2]

theorem Route.rampLoss_floor (hx : Route S 0 r x j) (ht : BestPath S (fee W id 0) x j)
    (hf : (S ∩ Icc 0 r).Finite) (a b h : ℝ) :
    0 ≤ rampLoss S r a b h W + 2*h^2*rampQuad a b x j := by
  have hz := hx.turnNear_of_best hf ht (le_refl (0:ℝ))
  have hp := hz.rampValue_le hf a b h
  have hn := hz.rampValue_le hf a b (-h)
  unfold rampScore at hp hn
  unfold rampLoss
  linarith only [hp,hn]

theorem turnNear.rampLin_compare (hx : turnNear S 0 r γ W x j) (hy : turnNear S 0 r γ W y m)
    (hf : (S ∩ Icc 0 r).Finite) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) (hh : 0 ≤ h) :
    2*h*|rampLin W a b x j - rampLin W a b y m| ≤
      2*γ + 2*h^2*(b-a) + rampLoss S r a b h W := by
  have h₁ := hx.rampValue_le hf a b h
  have h₂ := hx.rampValue_le hf a b (-h)
  have h₃ := hy.rampValue_le hf a b h
  have h₄ := hy.rampValue_le hf a b (-h)
  have h₅ := mul_le_mul_of_nonneg_left (hx.1.rampQuad_bounds ha hab hb).2 (sq_nonneg h)
  have h₆ := mul_le_mul_of_nonneg_left (hy.1.rampQuad_bounds ha hab hb).2 (sq_nonneg h)
  unfold rampScore at h₁ h₂ h₃ h₄
  unfold rampLoss
  rw [← abs_of_nonneg (show 0 ≤ 2*h by positivity),← abs_mul,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem rampValue_upper (hf : (S ∩ Icc 0 r).Finite) (h₀ : 0 ∈ S) (hr : r ∈ S)
    (hr' : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) (h : ℝ) (W : ℝ → ℝ) :
    rampValue S r a b h W ≤ 2*|h| * ((b-a)*r) + h^2*(b-a) := by
  obtain ⟨x,j,hl,hu,ht⟩ := finite_best_path (fee W id 0) h₀ hr hr' hf
  have hx := ht.route hl hu
  have hs := (hx.turnNear_of_best hf ht (le_refl (0:ℝ))).rampValue_le hf a b h
  rw [zero_add,rampScore] at hs
  refine hs.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hx.rampQuad_bounds ha hab hb).2
    (sq_nonneg h)))
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (hx.rampLin_bound ht ha hab hb) (by positivity)

theorem rampValue_reverse (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r)
    (S : Set ℝ) (W : ℝ → ℝ) (h : ℝ) :
    rampValue S r a b (-h) (rampTilt W a b h) + rampValue S r a b h W =
      2*h^2*(b-a)^2/r := by
  have he : rampTilt (rampTilt W a b h) a b (-h) = W := by
    ext v
    simp [rampTilt]
  unfold rampValue
  rw [he]
  simp only [edgeSlope,rampTilt,ramp_left ha hab,ramp_right hab hb,sub_zero]
  field_simp
  ring

theorem rampValue_bound (hf : (S ∩ Icc 0 r).Finite) (h₀ : 0 ∈ S) (hr : r ∈ S)
    (hr' : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) (h : ℝ) (W : ℝ → ℝ) :
    |rampValue S r a b h W| ≤ 2*|h| * ((b-a)*r) + h^2*(b-a) := by
  refine abs_le.mpr ⟨?_,rampValue_upper hf h₀ hr hr' ha hab hb h W⟩
  have hn := rampValue_upper hf h₀ hr hr' ha hab hb (-h) (rampTilt W a b h)
  rw [abs_neg,neg_sq] at hn
  have hp : 0 ≤ 2*h^2*(b-a)^2/r := by positivity
  linarith only [rampValue_reverse hr' ha hab hb S W h,hn,hp]

end OracleCount.GridCone
