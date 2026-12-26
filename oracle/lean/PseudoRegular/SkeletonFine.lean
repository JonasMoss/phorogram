module

public import PseudoRegular.SegmentMoment
public import PseudoRegular.SkeletonTail
import Mathlib.Tactic

/-! # Uniform rounding at a much finer mesh than the skeleton -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


local notation "Path" => C(unitInterval, ℝ)
open scoped Real

/-- Single-window eighth moment bound at the fourth-root threshold. -/
private theorem fine_markov (h : IsBrownianReal W P)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    P.real {ω | r ≤ ‖windowMk h a (r^4) ω‖} ≤
      r^8 * ∫ x : Path, ‖x‖^8 ∂P.map (brownianWindow W 0 1) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hi : Integrable (fun ω => ‖windowMk h a (r^4) ω‖^8) P :=
    (windowMk_memLp h ha (by positivity) (8:ℕ) (by simp)).integrable_norm_pow'
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hi (r^8)
  have hm := measureReal_mono (μ := P) (show {ω | r ≤ ‖windowMk h a (r^4) ω‖} ⊆
      {ω | r^8 ≤ ‖windowMk h a (r^4) ω‖^8} from
      fun _ hw => pow_le_pow_left₀ hr.le hw 8)
  have he : ∫ ω, ‖windowMk h a (r^4) ω‖^8 ∂P =
      r^16 * ∫ x : Path, ‖x‖^8 ∂P.map (brownianWindow W 0 1) := by
    rw [← integral_map (windowMk_meas h a (r^4)).aemeasurable
      (f := fun x : Path => ‖x‖^8) (μ := P) (by fun_prop),
      windowMk_law h ha (by positivity),integral_map (by fun_prop) (by fun_prop)]
    have hr4 : √(r^4) = r^2 := by
      rw [show r^4 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
    simp only [hr4,norm_smul,Real.norm_of_nonneg (sq_nonneg r),mul_pow,← pow_mul,
      integral_const_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^8)
  exact ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ r^8)).trans hb).trans_eq
    (he.trans (by ring))

def skeletonSite (n : ℕ) (q : Fin (256^n)) := (q.val:ℝ) * ((1/4:ℝ)^n)^4

private theorem uniform_fine (h : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ q : Fin (256^n),
      ‖windowMk h (skeletonSite n q) (((1/4:ℝ)^n)^4) ω‖ < (1/4:ℝ)^n := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let E := fun n (q : Fin (256^n)) => {ω | (1/4:ℝ)^n ≤
    ‖windowMk h (skeletonSite n q) (((1/4:ℝ)^n)^4) ω‖}
  let C := ∫ x : Path, ‖x‖^8 ∂P.map (brownianWindow W 0 1)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/256)
    (by norm_num)).mul_right C
  have hb (n : ℕ) : P.real (⋃ q, E n q) ≤ (1/256:ℝ)^n * C := by
    refine (measureReal_iUnion_fintype_le (E n)).trans ?_
    refine (Finset.sum_le_sum fun q _ => fine_markov h
      (a := skeletonSite n q) (r := (1/4:ℝ)^n)
      (by unfold skeletonSite; positivity) (by positivity)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_pow,
      ← mul_assoc,pow_right_comm (1/4:ℝ),← mul_pow]
    norm_num [C]
  have hv : (∑' n, P (⋃ q, E n q)) ≠ ⊤ := by
    have hne : ∀ n, 0 ≤ P.real (⋃ q, E n q) := fun _ => measureReal_nonneg
    have hh := ENNReal.ofReal_tsum_of_nonneg hne (hs.of_nonneg_of_le hne hb)
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hh
    rw [← hh]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hv] with ω hω
  filter_upwards [hω] with n hn q
  exact lt_of_not_ge (fun hb => hn (mem_iUnion.mpr ⟨q,hb⟩))

theorem skeleton_rounding (h : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ q : Fin (256^n),
      ∀ x : ℝ, x ∈ Icc (skeletonSite n q) (skeletonSite n q + ((1/4:ℝ)^n)^4) →
      |W x.toNNReal ω - W (skeletonSite n q).toNNReal ω| < (1/4:ℝ)^n := by
  have hm := ae_all_iff.mpr fun (n : ℕ) => ae_all_iff.mpr fun (q : Fin (256^n)) =>
    windowMk_ae h (skeletonSite n q) (((1/4:ℝ)^n)^4)
  filter_upwards [hm,uniform_fine h] with ω hw hω
  filter_upwards [hω] with n hn q x hx
  let r := ((1/4:ℝ)^n)^4
  have hr : 0 < r := by unfold r; positivity
  let u : unitInterval := ⟨(x-skeletonSite n q)/r,
    div_nonneg (sub_nonneg.mpr hx.1) hr.le, (div_le_iff₀ hr).mpr (by
      unfold r; linarith [hx.2])⟩
  have hu : skeletonSite n q + r * u.val = x := by simp [u, mul_div_cancel₀ _ hr.ne']
  have hv := (ContinuousMap.norm_coe_le_norm _ u).trans_lt (hn q)
  rw [hw n q u,hu,Real.norm_eq_abs] at hv
  exact hv

theorem skeleton_floor (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ q : Fin (256^n), x ∈ Icc (skeletonSite n q)
      (skeletonSite n q + ((1/4:ℝ)^n)^4) := by
  let r := ((1/4:ℝ)^n)^4
  have hr : 0 < r := by unfold r; positivity
  have hm : (↑(256^n:ℕ):ℝ) * r = 1 := by
    unfold r
    rw [Nat.cast_pow,pow_right_comm (1/4:ℝ), ← mul_pow]; norm_num
  have hs : ⌊x/r⌋₊ < 256^n := by
    rw [Nat.floor_lt (div_nonneg hx.1 hr.le),div_lt_iff₀ hr, hm]
    exact hx.2
  refine ⟨⟨_,hs⟩,?_⟩
  change x ∈ Icc ((⌊x/r⌋₊:ℝ)*r) ((⌊x/r⌋₊:ℝ)*r+r)
  refine ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hx.1 hr.le)),?_⟩
  exact ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (x/r))).le.trans_eq (by ring)

theorem skeletonScale_bounds (n : ℕ) (i : Fin n) :
    (1/4:ℝ)^n ≤ skeletonScale n i.val ∧
    ((1/4:ℝ)^n)^4 ≤ skeletonScale n i.val ^ 2 := by
  have hr : (1/4:ℝ)^n ≤ skeletonScale n i.val := by
    rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num,←pow_mul,skeletonScale]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact ⟨hr,(pow_le_pow_of_le_one (by positivity)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)) (by norm_num : 2 ≤ 4)).trans
      (pow_le_pow_left₀ (by positivity) hr _)⟩

end OracleCount.PseudoRegular
