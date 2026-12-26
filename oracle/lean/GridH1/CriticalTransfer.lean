module

public import GridH1.LargestBand
public import GridH1.AllUpper
public import GridH1.FineLower

/-! Transfer strict-fit lower bounds at the critical grid to the least occupied
count, including the matching upper bound and the extension to H¹ densities. -/
open MeasureTheory Set Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {f g : ℝ → ℝ} {lam K : ℝ}

def CountFloor {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) (floor : ℝ) : Prop :=
  ∀ P, GridFit f X G P → Unmergeable f X P → floor ≤ (occupied X P:ℝ)

def CriticalFloor (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
    (iidLaw (densLaw f) n).real {X | ¬ CountFloor f X G (c*bandRoot n ^ 128)} ≤ ε

theorem CountFloor.le_min {n G : ℕ} {X : Fin n → ℝ} {floor : ℝ}
    (h : CountFloor f X G floor) (hf : Continuous f) (hg : 0 < G) :
    floor ≤ gridMinOf f G X := by
  obtain ⟨P,fit,eq,strict⟩ := min_strict hf X hg
  rw [eq]
  exact h P fit strict

theorem bandRoot_count (n : ℕ) : bandRoot n ^ 128 = (n:ℝ)^(8/15:ℝ) := by
  unfold bandRoot
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

private theorem critical_lower_cont (hf : Dens f g) (hk : 0 < K) (floor : CriticalFloor f K) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*(n:ℝ)^(8/15:ℝ)} ≤ ε := by
  have := hf.prob
  intro ε hp
  obtain ⟨c,hc,low⟩ := floor ε hp
  refine ⟨c,hc,?_⟩
  filter_upwards [low,eventually_gt_atTop 0] with n h hn G gl gu
  have hg : 0 < G := by exact_mod_cast (show (0:ℝ) < G from lt_of_lt_of_le (by positivity) gl)
  have prob := h G gl gu
  rw [bandRoot_count] at prob
  refine (measureReal_mono ?_).trans prob
  intro X bad good
  exact (not_lt.mpr (good.le_min hf.cont hg)) bad

theorem critical_lower_dens_of_floor (hf : PosDens f g lam) (hk : 0 < K)
    (floor : CriticalFloor f K) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*(n:ℝ)^(8/15:ℝ)} ≤ ε :=
  critical_lower_cont hf.toDens hk floor

theorem critical_lower_probability_of_floor (h : H1Density f) (hk : 0 < K)
    (floor : CriticalFloor (ext f) K) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*(n:ℝ)^(8/15:ℝ)} ≤ ε := by
  intro ε he
  obtain ⟨c,hc,low⟩ := critical_lower_cont h.dens hk floor ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [low] with n hn G gl gu
  simpa only [h.law_ext,(ext_counts f n G).1] using hn G gl gu

theorem critical_order_of_floor (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hk : 0 < K) (floor : CriticalFloor (ext f) K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
      c*(n:ℝ)^(8/15:ℝ) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
      (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(8/15:ℝ) := by
  obtain ⟨c,hc,low⟩ := critical_lower_probability_of_floor h hk floor (1/2) (by norm_num)
  obtain ⟨C,hC,up⟩ := grid_min_upper_all h h0
  refine ⟨c/2,C*K^(1/5:ℝ),by positivity,by positivity,?_⟩
  filter_upwards [low,eventually_gt_atTop 0] with n hn hp G gl gu
  have np : (0:ℝ) < n := by positivity
  constructor
  · rw [div_mul_eq_mul_div]
    exact mean_half h (by positivity) (hn G gl gu)
  refine (up n G).trans ?_
  calc
    _ ≤ C*gridOrder n G := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) hC.le
    _ ≤ C*((n:ℝ)^(4/15:ℝ)*(K*(n:ℝ)^(4/3:ℝ))^(1/5:ℝ)) := by unfold gridOrder; gcongr
    _ = _ := by
      rw [Real.mul_rpow hk.le (by positivity),← Real.rpow_mul np.le, mul_left_comm ((n:ℝ)^(4/15:ℝ)),
        ← Real.rpow_add np]
      norm_num
      ring

end OracleCount.GridH1
