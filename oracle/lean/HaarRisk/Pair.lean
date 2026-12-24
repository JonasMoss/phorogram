module
public import HaarRisk.Block
public import Information.Deterministic
import Mathlib.Tactic

/-! Three actions per cell and their Gaussian limiting cost. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive
open SharpRisk Information

def pairSq (p : ℝ × ℝ) := min ((Real.sqrt 5*p.1+p.2)^2/6) ((Real.sqrt 5*p.1-p.2)^2/6)
def cost (a b t : ℝ) := (b + a^2*t^3/12 - a^2*t^3*6/100 +
  ∫ p, min (a^2*t^3*6/100) (b * pairSq p) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) / t
def model (a b : ℝ) (T : ℕ) : ℝ :=
  if h : 0 < T then
    (Finset.range (T^2)).inf' (Finset.nonempty_range_iff.mpr (by positivity))
      (fun j : ℕ => cost a b ((T : ℝ) / (j+1 : ℝ)))
  else 0

def pairBlock (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N k J i : ℕ) :=
  let l := node N k J i
  let r := node N k J (i+1)
  (n:ℝ) * blockLoss f X l (l+2/5*(r-l)) (l+3/5*(r-l)) r

def pairCost (f : ℝ → ℝ) (n N J k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ∫ X, pairBlock f X N k J i ∂iidLaw (densLaw f) n

theorem pairBlock_integrable {f g : ℝ → ℝ} {n N k J i : ℕ} (hD : Dens f g)
    (hn : 0 < n) (hN : 0 < N) (hk : 0 < k) (hJ : J < N) (hi : i < k) :
    Integrable (fun X => pairBlock f X N k J i) (iidLaw (densLaw f) n) := by
  have hl := node_nonneg N k J i
  have hr := node_le_one hJ hk hi
  have hw := node_strict hN hk J (Nat.lt_succ_self i)
  have cut (t : ℝ) (ht : node N k J i < t) (ht' : t < node N k J (i+1)) :=
    (integrable_binLossOf hD hn hl ht (ht'.le.trans hr)).add
      (integrable_binLossOf hD hn (hl.trans ht.le) ht' hr)
  exact ((integrable_binLossOf hD hn hl hw hr).inf
    ((cut (node N k J i+2/5*(node N k J (i+1)-node N k J i)) (by linarith) (by linarith)).inf
    (cut (node N k J i+3/5*(node N k J (i+1)-node N k J i)) (by linarith) (by linarith)))).const_mul _
end OracleCount.HaarRisk.Adaptive
