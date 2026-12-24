module
public import HaarRisk.Tree
public import HaarRisk.Separation
public import SharpRisk.BlockBias
import Mathlib.Tactic

/-! Exact finite-sample comparison between no cut and two candidate cuts. -/
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive
open SharpRisk

variable {f : ℝ → ℝ} {l t r u : ℝ} {n : ℕ}

def cutLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (l t r : ℝ) :=
  binLossOf f X l t + binLossOf f X t r

def blockLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (l t u r : ℝ) :=
  min (binLossOf f X l r) (min (cutLoss f X l t r) (cutLoss f X l u r))

theorem cut_gain (hf : Continuous f) (X : Fin n → ℝ) (hl : l < t) (hr : t < r) :
    (n:ℝ) * cutLoss f X l t r =
      n * binLossOf f X l r - trueEnergy f n l t r + noiseEnergy f X l t r := by
  rw [cutLoss,binLossOf_bias hf X hl,binLossOf_bias hf X hr,binLossOf_bias hf X (hl.trans hr)]
  unfold trueEnergy noiseEnergy
  ring

theorem block_gain (hf : Continuous f) (X : Fin n → ℝ) (hl : l < t) (hr : t < r)
    (hu : l < u) (hv : u < r) :
    (n:ℝ) * blockLoss f X l t u r = n * binLossOf f X l r +
      min 0 (min (noiseEnergy f X l t r - trueEnergy f n l t r)
        (noiseEnergy f X l u r - trueEnergy f n l u r)) := by
  rw [blockLoss,mul_min_of_nonneg _ _ (Nat.cast_nonneg n),mul_min_of_nonneg _ _ (Nat.cast_nonneg n),
    cut_gain hf X hl hr,cut_gain hf X hu hv]
  simp only [min_def]
  split_ifs <;> linarith

def saving (n : ℕ) (a l r : ℝ) := (n:ℝ)*a^2*(r-l)^3*6/100

theorem affine_block (hf : Continuous f) (X : Fin n → ℝ) (hw : l < r)
    {a b : ℝ} (h : ∀ x ∈ Set.Icc l r, f x = b+a*x) :
    let t := l+(2/5)*(r-l)
    let u := l+(3/5)*(r-l)
    let H := saving n a l r
    (n:ℝ)*blockLoss f X l t u r =
      n * binLossOf f X l r - H + min H (min (noiseEnergy f X l t r) (noiseEnergy f X l u r)) := by
  intro t u H
  have ht : l < t := by unfold t; linarith
  have ht' : t < r := by unfold t; linarith
  have hu : l < u := by unfold u; linarith
  have hu' : u < r := by unfold u; linarith
  have eq (p q : ℝ) (hp : l ≤ p) (hq : q ≤ r) (hpq : p < q) :
      bias f p q = a^2*(q-p)^3/12 := by
    have hb := bias_near (b := b) (a := a) (e := 0) hf hpq (fun x hx => by
      rw [h x ⟨hp.trans hx.1,hx.2.trans hq⟩,sub_self,abs_zero])
    simpa [sub_eq_zero] using hb
  have e1 : trueEnergy f n l t r = H := by
    rw [trueEnergy,eq l r le_rfl le_rfl hw,eq l t le_rfl ht'.le ht,eq t r ht.le le_rfl ht']
    unfold t H saving; ring
  have e2 : trueEnergy f n l u r = H := by
    rw [trueEnergy,eq l r le_rfl le_rfl hw,eq l u le_rfl hu'.le hu,eq u r hu.le le_rfl hu']
    unfold u H saving; ring
  rw [block_gain hf X ht ht' hu hu',e1,e2]
  simp only [min_def]
  split_ifs <;> linarith

theorem saving_normalized : (53/20:ℝ)^3 * 6/100 = 446631/400000 := by norm_num
end OracleCount.HaarRisk.Adaptive
