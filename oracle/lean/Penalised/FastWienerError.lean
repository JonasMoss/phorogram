module
public import Penalised.FastWienerGrid
import Mathlib.Tactic

/-! Pay for every path, charging large mesh increments to the eighth moment. See oracle/notes/response-tubes.md, From the derivative to the pressure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerError
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor WienerPerturb WienerMove WienerGrid
open scoped Classical

variable {m : ℕ} {G : Grid m} {T δ t : ℝ} {D : Bins} {W : Path}

def error (G : Grid m) (δ : ℝ) (W : Path) :=
  2*δ*reserve (m*G.step) W + (4*(m*G.step)/δ^9)*fine G W

theorem crude (h : Fits 0 T D) (hT : 0 < T) (hd : 0 < δ) (ht : |t| ≤ 1) :
    |sumCost W t D| ≤ δ*reserve T W + 2*T/δ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ =>
    (abs_bill W e ht).trans (WienerRare.young hd _)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_sq W h) hd.le)
    (div_le_div_of_nonneg_right (WienerReserve.card h hT) hd.le)

theorem all_paths (hg : Full G) (hu : aligned G (1/2)) (hs : G.step ≤ 1/2)
    (hd : 0 < δ) (hl : G.step ≤ δ) (ht : |t| ≤ 1) (W : Path) (h : Fits 0 (m*G.step) D) :
    totalCost (pick G t) t W - error G δ W ≤ sumCost W t D := by
  have hT := mul_pos ((Nat.cast_pos.mpr G.size : (0:ℝ) < m)) G.pos
  have hr : 0 ≤ reserve (m*G.step) W :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (sum_sq W h)
  unfold totalCost error
  rcases le_total (fine G W) (δ^8) with hf|hf
  · have h₁ := WienerCost.best hg t W (WienerFloor.rounded G hu h).1
    have h₂ := WienerGrid.cost hu hs hd hl hf ht h
    have h₃ := mul_nonneg (by positivity : 0 ≤ 4*(m*G.step)/δ^9) (fine_nonneg G W)
    linarith only [h₁,h₂,h₃,mul_nonneg hd.le hr]
  have hw := WienerCost.fits (WienerCost.valid hg t W)
  have h₃ : 4*(m*G.step)/δ ≤ (4*(m*G.step)/δ^9)*fine G W := by
    refine le_trans (b := (4*(m*G.step)/δ^9)*δ^8) ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
    exact le_of_eq (by field_simp)
  rw [show 4*(m*G.step)/δ = 2 * (2*(m*G.step)/δ) by ring] at h₃
  linarith only [(abs_le.mp (crude (W := W) hw hT hd ht)).2,
    (abs_le.mp (crude (W := W) h hT hd ht)).1,h₃]

theorem expected (hT : 1 ≤ m*G.step) (hd : 0 < δ) (hf : (∫ W, fine G W ∂wiener) ≤ δ^10) :
    Integrable (error G δ) wiener ∧
    (∫ W, error G δ W ∂wiener) ≤ (m*G.step)*((2*K+4)*δ) := by
  have hi := (reserve_int (m*G.step)).const_mul (2*δ)
  have hj := (fine_int G).const_mul (4*(m*G.step)/δ^9)
  refine ⟨hi.add hj,?_⟩
  unfold error
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  have hv := zero_lt_one.trans_le hT
  have hh := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4*(m*G.step)/δ^9)
  rw [show 4*(m*G.step)/δ^9*δ^10 = 4*(m*G.step)*δ by field_simp] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (mean_le hT) (by positivity : 0 ≤ 2*δ)]

theorem lower (hg : Full G) (hu : aligned G (1/2)) (hs : G.step ≤ 1/2)
    (hd : 0 < δ) (hl : G.step ≤ δ) (ht : |t| ≤ 1) (hT : 4 ≤ m*G.step)
    (hf : (∫ W, fine G W ∂wiener) ≤ δ^10) :
    Lower t (m*G.step) ((m*G.step)*obj (tuple (m*G.step) (pick G t)) t -
      m*G.step*((2*K+4)*δ)) := by
  have ha : 1 ≤ m*G.step := by linarith
  have h := picking hg ha t
  obtain ⟨hi,hb⟩ := expected ha hd hf
  have hj := WienerAverage.integrable h t
  have h₀ : Lower t (m*G.step) ((m*G.step)*obj (tuple (m*G.step) (pick G t)) t -
      (∫ W, error G δ W ∂wiener)) := by
    refine ⟨_,hj.sub hi,?_,fun W D hD => all_paths hg hu hs hd hl ht W hD⟩
    simp only [Pi.sub_apply,integral_sub hj hi,WienerAverage.identity h,le_refl]
  exact weaken h₀ (by linarith only [hb])

theorem comparison (hg : Full G) (hu : aligned G (1/2)) (hs : G.step ≤ 1/2)
    (hd : 0 < δ) (hl : G.step ≤ δ) (ht : |t| ≤ 1) (hT : 4 ≤ m*G.step)
    (hf : (∫ W, fine G W ∂wiener) ≤ δ^10) :
    (m*G.step)*obj (tuple (m*G.step) (pick G t)) t ≤
    m*G.step*F pool t + WienerRepair.price + m*G.step*((2*K+4)*δ) := by
  have hw := WienerLimit.finite (lower hg hu hs hd hl ht hT hf) hT ht
  linarith only [hw]

end OracleCount.Penalised.Extreme.Fast.WienerError
