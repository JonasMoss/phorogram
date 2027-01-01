module

public import BrownianC.Main
public import PseudoRegular.BinGridLimit
public import GridGeneral.BestPhi
public import GridGeneral.GridConstant
import Mathlib.Tactic

/-! # The menu curve φ and the price curve P as Brownian limits

`grid_opt`: the recursion `opt` is the least cost over all partitions with their edges on a grid.
`phi_tendsto`: φ(r) is the limit of the least mean cost per unit of length, if the edges are on the grid
of mesh 1/r. `priceP_tendsto`: P(s) is the limit, if each bin costs s more. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianC
open AlmostSure SharpRisk PseudoRegular

/-- The edges are multiples of 1/r. -/
def OnGrid (r : ℝ) (B : Bins) : Prop := ∀ e ∈ B, ∃ i j : ℕ, e = (i/r, j/r)

variable {r : ℝ} {m : ℕ} {c : ℝ × ℝ → ℝ}

/-- Some partition on the grid has the cost `opt`. -/
theorem grid_attain (hr : 0 < r) (c : ℝ × ℝ → ℝ) (m : ℕ) : ∃ B, PartOn 0 (m/r) B ∧ OnGrid r B ∧
    ∑ e ∈ B, c e = opt (fun i j => c (i/r, j/r)) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨∅, ⟨by simp, by simp, fun t ht => by simp at ht⟩, by simp [OnGrid], by simp [opt_zero]⟩
    obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c (i/r, j/r)) hm
    obtain ⟨B, hB, hg, hs⟩ := ih i hi
    have hlt : (i:ℝ)/r < m/r := div_lt_div_of_pos_right (by exact_mod_cast hi) hr
    have h0 : 0 ≤ (i:ℝ)/r := by positivity
    have hn : ((i:ℝ)/r, (m:ℝ)/r) ∉ B := fun h => (hB.proper _ h).2.2.not_gt hlt
    refine ⟨insert ((i:ℝ)/r, (m:ℝ)/r) B, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro e h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨h0, hlt, le_rfl⟩
      · exact ⟨(hB.proper e h).1, (hB.proper e h).2.1, (hB.proper e h).2.2.trans hlt.le⟩
    · intro e h d h'
      rcases Finset.mem_insert.mp h with rfl | h <;> rcases Finset.mem_insert.mp h' with rfl | h'
      · exact .inl rfl
      · exact .inr (.inr (hB.proper d h').2.2)
      · exact .inr (.inl (hB.proper e h).2.2)
      · exact hB.sep e h d h'
    · intro t ht
      rcases lt_or_ge t (i/r) with h | h
      · obtain ⟨e, he, h1⟩ := hB.covers t ⟨ht.1, h⟩
        exact ⟨e, Finset.mem_insert_of_mem he, h1⟩
      · exact ⟨_, Finset.mem_insert_self _ _, h, ht.2⟩
    · intro e h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨i, m, rfl⟩
      · exact hg e h
    · rw [Finset.sum_insert hn, hs, he, add_comm]

/-- No partition on the grid costs less. -/
theorem grid_le (hr : 0 < r) (c : ℝ × ℝ → ℝ) (m : ℕ) {B : Bins} (hB : PartOn 0 (m/r) B) (hg : OnGrid r B) :
    opt (fun i j => c (i/r, j/r)) m ≤ ∑ e ∈ B, c e := by
  induction m using Nat.strong_induction_on generalizing B with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : B = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        have := hB.proper e he
        simp only [Nat.cast_zero, zero_div] at this
        linarith
      simp [this, opt_zero]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have h1 : ((m-1:ℕ):ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    obtain ⟨e, he, ht⟩ := hB.covers (((m-1:ℕ):ℝ)/r)
      ⟨by positivity, div_lt_div_of_pos_right (by rw [h1]; linarith) hr⟩
    obtain ⟨i, j, rfl⟩ := hg e he
    obtain ⟨-, hij, hj⟩ := hB.proper _ he
    have hij' : i < j := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hr).mp hij
    have hjm : j = m := by
      have a1 : j ≤ m := by exact_mod_cast (div_le_div_iff_of_pos_right hr).mp hj
      have a2 : m - 1 < j := by exact_mod_cast (div_lt_div_iff_of_pos_right hr).mp ht.2
      omega
    subst hjm
    have hp : PartOn 0 (i/r) (B.erase ((i:ℝ)/r, (j:ℝ)/r)) := by
      refine ⟨fun d hd => ?_, fun d hd d' hd' =>
        hB.sep d (Finset.mem_of_mem_erase hd) d' (Finset.mem_of_mem_erase hd'), fun t ht => ?_⟩
      · have hd' := Finset.mem_of_mem_erase hd
        obtain ⟨b1, b2, b3⟩ := hB.proper d hd'
        refine ⟨b1, b2, ?_⟩
        rcases hB.sep d hd' _ he with h | h | h
        · exact absurd h (Finset.ne_of_mem_erase hd)
        · exact h
        · exact absurd (b2.trans_le b3) (not_lt.mpr h)
      · obtain ⟨d, hd, h⟩ := hB.covers t ⟨ht.1, ht.2.trans hij⟩
        refine ⟨d, Finset.mem_erase.mpr ⟨?_, hd⟩, h⟩
        rintro rfl
        exact ht.2.not_ge h.1
    rw [← Finset.add_sum_erase _ _ he, add_comm]
    exact (opt_le _ hij').trans (add_le_add_left
      (ih i hij' hp fun d hd => hg d (Finset.mem_of_mem_erase hd)) _)

/-- **The recursion is a minimum over partitions.** -/
theorem grid_opt (hr : 0 < r) (c : ℝ × ℝ → ℝ) (m : ℕ) :
    ⨅ B : {B : Bins // PartOn 0 (m/r) B ∧ OnGrid r B}, ∑ e ∈ B.1, c e = opt (fun i j => c (i/r, j/r)) m := by
  obtain ⟨B, h1, h2, h3⟩ := grid_attain hr c m
  have : Nonempty {B : Bins // PartOn 0 (m/r) B ∧ OnGrid r B} := ⟨⟨B, h1, h2⟩⟩
  refine le_antisymm ?_ (le_ciInf fun D => grid_le hr c m D.2.1 D.2.2)
  rw [← h3]
  exact ciInf_le (f := fun B : {B : Bins // PartOn 0 (m/r) B ∧ OnGrid r B} => ∑ e ∈ B.1, c e)
    ⟨_, forall_mem_range.2 fun D => grid_le hr c m D.2.1 D.2.2⟩ ⟨B, h1, h2⟩

/-- Least cost over the partitions of [0,T) with their edges on the grid. -/
def gridOpt (r T : ℝ) (w : ℝ → ℝ) : ℝ :=
  ⨅ B : {B : Bins // PartOn 0 T B ∧ OnGrid r B}, ∑ e ∈ B.1, pinCost w e

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem gridOpt_mean (h : IsBrownianReal W P) (hr : 0 < r) (hm : 0 < m) :
    Integrable (fun ω => gridOpt r (m/r) (path W ω)) P ∧
      ∫ ω, gridOpt r (m/r) (path W ω) ∂P = modelRisk 1 1 (1/r) m := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL : 0 < (m:ℝ)/r := by positivity
  have e (w : ℝ → ℝ) : gridOpt r (m/r) w = binGrid 0 (m/r) m (pathRescale (m/r) w) := by
    rw [gridOpt, grid_opt hr, binGrid]
    congr 1
    funext i j
    rw [add_zero, ← pathCost_rescale hL, pinCost_eq]
    congr 1
    simp only [thinAffine, add_zero, Prod.mk.injEq]
    constructor <;> field_simp
  have h1 := binGrid_law (gridLaw_rescale h hL) 0 (m/r) hm
  have h2 : (m:ℝ)/r/m = 1/r := by field_simp
  simp only [Budget.priceRisk, add_zero, h2] at h1
  simp only [e]
  exact h1

/-- **φ is a Brownian limit.** -/
theorem phi_tendsto (h : IsBrownianReal W P) (hr : 0 < r) :
    Tendsto (fun m : ℕ => (∫ ω, gridOpt r (m/r) (path W ω) ∂P) / (m/r)) atTop (𝓝 (GridGeneral.phi r)) := by
  refine (GridGeneral.gridC_tendsto 1 zero_le_one (one_div_pos.mpr hr)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [(gridOpt_mean h hr hm).2, mul_one_div]

/-- **P is a Brownian limit**: the least mean cost per unit of length, if each bin costs s more. -/
theorem priceP_tendsto (h : IsBrownianReal W P) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T : ℝ => (∫ ω, ⨅ B : {B : Bins // PartOn 0 T B}, ∑ e ∈ B.1, (pinCost (path W ω) e + s) ∂P) / T)
      atTop (𝓝 (Budget.priceP s)) := by
  have h1 := pathBest_tendsto h false hs
  simp only [Bool.false_eq_true, ite_false] at h1
  refine h1.congr fun T => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => iInf_congr fun B => ?_)
  simp only [pathPay, thinCount, Bool.false_eq_true, ite_false, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, pinCost_eq, mul_comm s]
  rfl

end OracleCount.BrownianC
