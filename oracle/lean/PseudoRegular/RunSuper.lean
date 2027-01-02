module

public import PseudoRegular.Deterministic
public import PseudoRegular.RunDual
public import Budget.LimitFacts
public import AlmostSure.OracleLoss
import Mathlib.Tactic

/-! At supercritical run budgets the sharp unconstrained limit follows by
squeezing between the free oracle and each fixed positive bin budget. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot AlmostSure

variable {f : ℝ → ℝ} {K : ℕ → ℕ}

theorem bin_cap_limit (h : H1Density f) :
    Tendsto (Budget.budgetG f) atTop (𝓝 (runG f 0)) := by
  rw [runG_free,← Budget.priceG_free]
  refine tendsto_order.2 ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with l hl
    exact hy.trans_le (Budget.budgetG_ge_zero h hl)
  · have hc : Tendsto (Budget.priceG f) (𝓝[>] 0) (𝓝 (Budget.priceG f 0)) :=
      (Budget.priceG_cont h 0 le_rfl).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,hδ,hd⟩ := (hpos.and (hc.eventually_lt_const hy)).exists
    filter_upwards [eventually_gt_atTop 1,eventually_gt_atTop (Budget.budgetG f 1/δ+1)] with l hl hu
    obtain ⟨t,ht,hmax⟩ := Budget.priceG_max h (zero_lt_one.trans hl)
    rw [Budget.budgetG_eq ht hmax]
    rcases le_total t δ with h1|h1
    · exact ((sub_le_self _ (mul_nonneg (zero_le_one.trans hl.le) ht)).trans
        (Budget.priceG_mono h ht hδ.le h1)).trans_lt hd
    · have h2 := (div_lt_iff₀ hδ).mp (show Budget.budgetG f 1/δ < l-1 by linarith)
      linarith [Budget.budgetG_ge h one_pos ht,Budget.priceG_nonneg h le_rfl,
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hl.le)]

theorem runLoss_le_bins {n k m : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (hk : 0 < k) (hm : k ≤ m) :
    runLoss f X m ≤ Budget.budgetLoss f X k := by
  have := Budget.budget_nonempty hk
  exact le_ciInf fun B => runLoss_le f X B.2.1 ((runs_le_card _).trans (B.2.2.trans hm))

def Supercritical (K : ℕ → ℕ) := Tendsto (fun n => (K n:ℝ)/scale n) atTop atTop

theorem Supercritical.pos (hk : Supercritical K) : ∀ᶠ n in atTop, 0 < K n := by
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hn)

theorem supercritical_sure (h : H1Density f) (hk : Supercritical K) {ε : ℝ} (he : 0 < ε) :
    Sure f fun n X => |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - runG f 0| ≤ ε := by
  obtain ⟨l,hl,hl'⟩ := ((eventually_gt_atTop 0).and
    ((bin_cap_limit h).eventually_lt_const (lt_add_of_pos_right _ (half_pos he)))).exists
  have hu := (Budget.budget_tendsto h hl).2 _ (half_pos he)
  obtain ⟨c,hc⟩ := oracle_near h
  have he' : 0 < ε/8 := by positivity
  have hlim := SharpRisk.oracle_tendsto h
  rw [← runG_free] at hlim
  refine ((hc _ he').and hu).mono ?_
  have hsize := (scale_limit.const_mul_atTop hl).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 0,hk.pos,hk.eventually (eventually_ge_atTop l),hsize,
    mean_near h hc he',hlim.eventually_const_lt (sub_lt_self _ (half_pos he))]
    with n hn hK hkn hq hm hlow X hX
  have hq' : 0 < ⌊l * scale n⌋₊ := Nat.floor_pos.mpr hq
  have hq'' : ⌊l * scale n⌋₊ ≤ K n :=
    Nat.floor_le_of_le ((le_div_iff₀ (scale_pos hn)).mp hkn)
  have h1 : oracleLoss f X ≤ runLoss f X (K n) := by
    have := feasible hK
    exact le_ciInf fun B => oracleLoss_le f X B.2.1
  have h2 := runLoss_le_bins f X hq' hq''
  have h3 : |n * oracleLoss f X - (∫ Y, oracleLoss f Y ∂sampleLaw f n) *
      (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ)| ≤ ε/2 * (n:ℝ)^(1/3:ℝ) := by
    rw [mul_assoc,← Real.rpow_add (by positivity : 0 < (n:ℝ)),show (2/3+1/3:ℝ) = 1 by norm_num,
      Real.rpow_one,abs_le]
    have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
    constructor <;> linarith [(abs_le.mp hX.1).1,(abs_le.mp hX.1).2,
      (abs_le.mp hm).1,(abs_le.mp hm).2,mul_pos he (scale_pos hn)]
  have h4 := Budget.scale_two_thirds hn _ _ h3
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp h4).1,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)]
  · unfold scale at h2
    linarith [(abs_le.mp hX.2).2,mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)]

theorem run_sure_deviation (h : H1Density f) {C : ℝ} {φ : ℝ → ℝ}
    (hmφ : Measurable φ) (hnφ : ∀ x, 0 ≤ φ x) (hbφ : ∀ x, φ x ≤ |x|)
    (hk : ∀ᶠ n in atTop, 0 < K n)
    (hs : ∀ ε : ℝ, 0 < ε → Sure f fun n X => φ ((n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - C) ≤ ε) :
    Tendsto (fun n : ℕ => ∫ X, φ ((n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - C)
      ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨D,hD0,hD⟩ := Budget.budgetLoss_bdd h
  let Z (n : ℕ) (X : Fin n → ℝ) :=
    scale n * φ ((n:ℝ)^(2/3:ℝ) * runLoss f X (max (K n) 1) - C)
  have hnn (n : ℕ) (X : Fin n → ℝ) : 0 ≤ Z n X := mul_nonneg (by unfold scale; positivity) (hnφ _)
  have hm (n : ℕ) (_ : 0 < n) : Measurable (Z n) := by
    have hme : Measurable (fun X : Fin n → ℝ => runLoss f X (max (K n) 1)) := by
      have he (X : Fin n → ℝ) : runLoss f X (max (K n) 1) =
          runLoss (ext f) X (max (K n) 1) := by simp only [runLoss,histLoss_ext]
      simp_rw [he]
      exact measurable_runLoss h.dens.cont (by omega)
    exact (hmφ.comp ((hme.const_mul ((n:ℝ)^(2/3:ℝ))).sub_const C)).const_mul _
  have hb (n : ℕ) (hn : 0 < n) (X : Fin n → ℝ) : Z n X ≤ (D+|C|)*n := by
    have ht : scale n ≤ (n:ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
    have hL := runLoss_nonneg f X (max (K n) 1)
    have hle := (runLoss_le_bins f X one_pos (le_max_right (K n) 1)).trans (hD n hn X _)
    unfold Z
    refine (mul_le_mul_of_nonneg_left ((hbφ _).trans (abs_sub _ _)) (scale_pos hn).le).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ) * runLoss f X (max (K n) 1)),
      mul_add,← mul_assoc,← scale_sq,← pow_succ',scale_cube]
    linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right ht (abs_nonneg C)]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/4 := by positivity
  have hc : Sure f fun n X => |Z n X - 0| ≤ ε/4 * (n:ℝ)^(1/3:ℝ) := by
    refine (hs _ he').mono ?_
    filter_upwards [hk] with n hn X hX
    rw [sub_zero,abs_of_nonneg (hnn n X)]
    unfold Z
    rw [max_eq_left hn,mul_comm]
    exact mul_le_mul_of_nonneg_right hX (by unfold scale; positivity)
  have hlim := Budget.mean_of_sure h (Z := Z) (by positivity) hm hnn hb (c := fun _ => 0) he' hc
  filter_upwards [hlim,hk,eventually_gt_atTop 0] with n hl hn hn'
  rw [sub_zero,abs_of_nonneg (integral_nonneg (hnn n))] at hl
  unfold Z at hl
  rw [max_eq_left hn,integral_const_mul,mul_comm] at hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => hnφ _)]
  exact (le_of_mul_le_mul_right hl (scale_pos hn')).trans_lt (by linarith)

theorem run_sure_l1 (h : H1Density f) {C : ℝ} (hk : ∀ᶠ n in atTop, 0 < K n)
    (hs : ∀ ε : ℝ, 0 < ε → Sure f fun n X => |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - C| ≤ ε) :
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - C|
      ∂sampleLaw f n) atTop (𝓝 0) :=
  run_sure_deviation h continuous_abs.measurable abs_nonneg (fun _ => le_rfl) hk hs

theorem supercritical_l1 (h : H1Density f) (hk : Supercritical K) :
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - runG f 0|
      ∂sampleLaw f n) atTop (𝓝 0) :=
  run_sure_l1 h hk.pos (fun _ he => supercritical_sure h hk he)

theorem run_mean_of_l1 (h : H1Density f) {C : ℝ} (hk : ∀ᶠ n in atTop, 0 < K n)
    (ht : Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - C|
      ∂sampleLaw f n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, runLoss f X (K n) ∂sampleLaw f n)
      atTop (𝓝 C) := by
  have := h.prob
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ht.eventually_lt_const he,hk,eventually_gt_atTop 0] with n hn hp hn'
  have hi := (runLoss_int h hn' hp).const_mul ((n:ℝ)^(2/3:ℝ))
  have hu := abs_integral_le_integral_abs.trans_lt hn
  rw [integral_sub hi (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at hu
  rwa [Real.dist_eq]

theorem supercritical_mean (h : H1Density f) (hk : Supercritical K) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, runLoss f X (K n) ∂sampleLaw f n)
      atTop (𝓝 (runG f 0)) :=
  run_mean_of_l1 h hk.pos (supercritical_l1 h hk)

theorem supercritical_ae (h : H1Density f) (hk : Supercritical K) :
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (first n ω) (K n))
      atTop (𝓝 (runG f 0)) := by
  have hall : ∀ᵐ ω ∂seqLaw f, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)^(2/3:ℝ) * runLoss f (first n ω) (K n) - runG f 0| ≤ 1/((j:ℝ)+1) :=
    ae_all_iff.mpr fun j => Sure.ae h (supercritical_sure h hk (by positivity))
  filter_upwards [hall] with ω hw
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt he
  filter_upwards [hw j] with n hn
  rw [Real.dist_eq]
  exact hn.trans_lt hj

end OracleCount.PseudoRegular
