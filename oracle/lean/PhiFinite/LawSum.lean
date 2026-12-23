module

public import PhiFinite.WindowDefs
public import MeshExcess.UpperMain
public import MeshExcess.LowerMain
public import GridGeneral.BestStrict
public import ScoreWeight.Defs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # From one halving of the mesh to the excess over free knots

Section 3 of `oracle/notes/phi-law-finite.md`. D(r) = √r (φ(r) - φ(2r)) is `dgap`.

* `dgap_cont`, `dgap_nonneg`, `dgap_bound`: D is continuous, and 0 ≤ D ≤ K on [1,∞).
* `phi_sum`: √r (φ(r) - C) is the sum of 2^(-j/2) D(2^j r).
* `law_of_gap`: if D(r) → b, then √r (φ(r) - C) → b/(1 - 2^(-1/2)).
* `law_pos`: this limit is positive.
* `gap_cauchy`, `gap_limit`: if D(r) and D(r') are close for all large r, r' with a rational
  ratio, then D has a limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

theorem dgap_cont : ContinuousOn dgap (Ioi 0) := by
  have h2 : ContinuousOn (fun r : ℝ => GridGeneral.phi (2*r)) (Ioi 0) :=
    GridGeneral.phi_cont.comp (by fun_prop) fun r hr => mul_pos two_pos (mem_Ioi.1 hr)
  exact Real.continuous_sqrt.continuousOn.mul (GridGeneral.phi_cont.sub h2)

theorem dgap_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ dgap r := by
  have := GridGeneral.phi_refine hr two_pos
  rw [Nat.cast_ofNat] at this
  exact mul_nonneg (Real.sqrt_nonneg r) (by linarith)

theorem dgap_bound : ∃ K : ℝ, ∀ r : ℝ, 1 ≤ r → dgap r ≤ K := by
  obtain ⟨K, hK⟩ := mesh_excess_upper
  refine ⟨K, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hq : 0 < √r := Real.sqrt_pos.2 hr0
  have h1 := hK r hr
  have h2 := GridGeneral.sharpC_le_phi (mul_pos two_pos hr0)
  rw [le_div_iff₀ hq] at h1
  calc dgap r ≤ √r * (GridGeneral.phi r - sharpC) :=
        mul_le_mul_of_nonneg_left (by linarith) hq.le
    _ ≤ K := by linarith

/-- One halving after the other. -/
theorem phi_sum {r : ℝ} (hr : 1 ≤ r) :
    HasSum (fun j : ℕ => (1/√2)^j * dgap (2^j * r)) (√r * (GridGeneral.phi r - sharpC)) := by
  have hr0 : 0 < r := by linarith
  have hq : 0 < √(2:ℝ) := Real.sqrt_pos.2 two_pos
  have e (j : ℕ) : (1/√2)^j * dgap (2^j * r) =
      √r * (GridGeneral.phi (2^j * r) - GridGeneral.phi (2^(j+1) * r)) := by
    have h0 : √((2:ℝ)^j) = √2^j := by
      rw [← Real.sqrt_sq (pow_nonneg hq.le j), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt two_pos.le]
    have h1 : √((2:ℝ)^j * r) = √2^j * √r := by rw [Real.sqrt_mul (by positivity), h0]
    rw [dgap, h1, ← mul_assoc (2:ℝ), ← pow_succ', one_div, inv_pow]
    field_simp
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j => ?_) _).2 ?_
  · exact mul_nonneg (by positivity) (dgap_nonneg (by positivity))
  have h1 (n : ℕ) : ∑ j ∈ Finset.range n, (1/√2)^j * dgap (2^j * r) =
      √r * (GridGeneral.phi r - GridGeneral.phi (2^n * r)) := by
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_range_sub' fun j => GridGeneral.phi (2^j * r)]
    simp
  simp only [h1]
  refine Tendsto.const_mul _ (tendsto_const_nhds.sub ?_)
  have h2 : Tendsto (fun n : ℕ => (2:ℝ)^n * r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hr0
  have h3 : Tendsto GridGeneral.phi atTop (𝓝 sharpC) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact ha.trans_le (GridGeneral.sharpC_le_phi hs)
    · obtain ⟨R, hR⟩ := phi_large (half_pos (sub_pos.2 ha))
      filter_upwards [eventually_ge_atTop R] with s hs
      linarith [hR s hs]
  exact h3.comp h2

theorem law_of_gap {b : ℝ} (h : Tendsto dgap atTop (𝓝 b)) :
    ScoreWeight.PhiLaw (b / (1 - 1/√2)) := by
  obtain ⟨K, hK⟩ := dgap_bound
  have hq : 0 < √(2:ℝ) := Real.sqrt_pos.2 two_pos
  have h0 : (0:ℝ) ≤ 1/√2 := by positivity
  have h1 : 1/√2 < (1:ℝ) := by
    rw [div_lt_one hq]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs := summable_geometric_of_lt_one h0 h1
  have h2 : Tendsto (fun r : ℝ => ∑' j : ℕ, (1/√2)^j * dgap (2^j * r)) atTop
      (𝓝 (∑' j : ℕ, (1/√2)^j * b)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ => (1/√2)^j * K)
      (hs.mul_right K) (fun j => ?_) ?_
    · exact (h.comp (tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < 2^j))).const_mul _
    · filter_upwards [eventually_ge_atTop 1] with r hr j
      have h3 : (1:ℝ) ≤ 2^j * r := by nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := j)]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (dgap_nonneg (by linarith)))]
      exact mul_le_mul_of_nonneg_left (hK _ h3) (by positivity)
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, ← div_eq_inv_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (phi_sum hr).tsum_eq

/-- The limit is positive, by `mesh_excess_lower`. -/
theorem law_pos {c : ℝ} (h : ScoreWeight.PhiLaw c) : 0 < c := by
  obtain ⟨c₀, hc₀, H⟩ := mesh_excess_lower
  refine hc₀.trans_le (ge_of_tendsto h ?_)
  filter_upwards [eventually_ge_atTop 1] with r hr
  have h1 := H r hr
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))] at h1
  linarith

/-- All pairs, by continuity. -/
theorem gap_cauchy (H : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ (r r' : ℝ) (a a' : ℕ), R ≤ r → R ≤ r' → 0 < a → 0 < a' → r * a = r' * a' →
      |dgap r - dgap r'| ≤ ε) : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ r r' : ℝ, R ≤ r → R ≤ r' → |dgap r - dgap r'| ≤ ε := by
  intro ε hε
  obtain ⟨R, hR, h⟩ := H (ε/2) (half_pos hε)
  refine ⟨R, hR, fun r r' hr hr' => ?_⟩
  have hr0 : 0 < r := hR.trans_le hr
  have hr0' : 0 < r' := hR.trans_le hr'
  have hc : ContinuousAt dgap r := dgap_cont.continuousAt (Ioi_mem_nhds hr0)
  obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 hc (ε/2) (half_pos hε)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (div_lt_div_of_pos_right (lt_add_of_pos_right r hη) hr0')
  rw [div_lt_iff₀ hr0'] at hq1
  rw [lt_div_iff₀ hr0'] at hq2
  have hq0 : 0 < q := by
    have : (0:ℝ) < q := pos_of_mul_pos_left (hr0.trans hq1) hr0'.le
    exact_mod_cast this
  have h2 := h1 (x := q*r') (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq] at h2
  have hn : 0 < q.num.toNat := by have := Rat.num_pos.2 hq0; omega
  have h3 : (q.num.toNat : ℝ) = q * q.den := by
    have h4 : ((q.num.toNat : ℤ) : ℚ) = q * q.den := by
      rw [Int.toNat_of_nonneg (Rat.num_pos.2 hq0).le, Rat.mul_den_eq_num]
    exact_mod_cast h4
  have h4 := h (q*r') r' q.den q.num.toNat (by linarith) hr' q.den_pos hn (by rw [h3]; ring)
  rw [abs_le] at h4 ⊢
  rw [abs_lt] at h2
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

theorem gap_limit (H : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ r r' : ℝ, R ≤ r → R ≤ r' → |dgap r - dgap r'| ≤ ε) :
    ∃ b : ℝ, Tendsto dgap atTop (𝓝 b) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨R, -, h⟩ := H (ε/2) (half_pos hε)
  refine ⟨R, fun r hr r' hr' => ?_⟩
  rw [Real.dist_eq]
  exact (h r r' hr hr').trans_lt (half_lt_self hε)

end OracleCount.PhiFinite
