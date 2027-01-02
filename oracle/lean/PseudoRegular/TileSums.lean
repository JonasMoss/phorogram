module

public import PseudoRegular.UniformBias
public import PseudoRegular.Decompose
public import PseudoRegular.Intensities
import Mathlib.Tactic

/-! Summation over equal subdivisions of a region. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

variable {B : Bins} {f g : ℝ → ℝ} {M : ℝ × ℝ → ℕ} {e : ℝ × ℝ}

def piece (e : ℝ × ℝ) (m : ℕ) (i : ℕ) := tile e.1 (rateWidth e m) i

theorem piece_width (e : ℝ × ℝ) (m i : ℕ) : width (piece e m i) = rateWidth e m := by
  simp only [width,piece,tile]
  push_cast
  ring

theorem piece_bounds (hb : FreePartition B) (hm : ∀ e ∈ B, 0 < M e) (he : e ∈ B)
    {i} (hi : i < M e) :
    e.1 ≤ (piece e (M e) i).1 ∧ (piece e (M e) i).1 < (piece e (M e) i).2 ∧
    (piece e (M e) i).2 ≤ e.2 := by
  obtain ⟨hd,hw⟩ := width_spec hb hm he
  simpa only [hw,piece] using (tile_bounds (a := e.1) hd hi)

theorem subdivision_sum (hb : FreePartition B) (hm : ∀ e ∈ B, 0 < M e) (F : ℝ × ℝ → ℝ) :
    ∑ z ∈ subdivide B M, F z = ∑ e ∈ B, ∑ i ∈ Finset.range (M e), F (piece e (M e) i) := by
  unfold subdivide
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun e he => Finset.sum_image ?_
    intro i _ j _ hij
    have h1 := congrArg Prod.fst hij
    simp only [tile,add_right_inj] at h1
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (width_spec hb hm he).1.ne' h1)
  · intro e he r hr hne
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨i,hi,ei⟩ := mem_tiles.mp hz
    obtain ⟨j,hj,ej⟩ := mem_tiles.mp hz'
    have h1 := piece_bounds hb hm he hi
    have h2 := piece_bounds hb hm hr hj
    unfold piece at h1 h2
    rw [ei] at h1
    rw [ej] at h2
    exact hne ((atBin_eq hb he (show z.1 ∈ Ico e.1 e.2 from
      ⟨h1.1,h1.2.1.trans_le h1.2.2⟩)).symm.trans
      (atBin_eq hb hr (show z.1 ∈ Ico r.1 r.2 from ⟨h2.1,h2.2.1.trans_le h2.2.2⟩)))

theorem piece_integral (hb : FreePartition B) (hm : ∀ e ∈ B, 0 < M e) (he : e ∈ B)
    (hg : IntervalIntegrable g volume e.1 e.2) :
    ∑ i ∈ Finset.range (M e), cellInt g (piece e (M e) i) = cellInt g e := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun i => e.1 + i * rateWidth e (M e)) (n := M e) (fun i hi => by
      obtain ⟨h1,h2,h3⟩ := piece_bounds hb hm he hi
      apply hg.mono_set
      change uIcc (piece e (M e) i).1 (piece e (M e) i).2 ⊆ _
      rw [uIcc_of_le h2.le,uIcc_of_le (hb.proper _ he).2.1.le]
      exact Icc_subset_Icc h1 h3)
  simpa only [piece,tile,cellInt,Nat.cast_zero,zero_mul,add_zero,(width_spec hb hm he).2] using h

theorem bias_refine (h : H1Density f) (hb : FreePartition B) (hm : ∀ e ∈ B, 0 < M e)
    (he : e ∈ B) :
    ∑ i ∈ Finset.range (M e), popBias f (piece e (M e) i) ≤ popBias f e := by
  let c := (prim (ext f) e.2 - prim (ext f) e.1) / (e.2-e.1)
  have hf := h.dens.cont
  have hg : Continuous (fun x => (c - ext f x)^2) := by fun_prop
  refine (Finset.sum_le_sum fun i hi => bias_le hf
    (piece_bounds hb hm he (Finset.mem_range.mp hi)).2.1.le c).trans_eq ?_
  refine (piece_integral hb hm he (hg.intervalIntegrable _ _)).trans ?_
  exact intervalIntegral.integral_congr fun x _ => sub_sq_comm _ _

def surrogate (f : ℝ → ℝ) (T : ℝ) (B : Bins) :=
  ∑ e ∈ B, (T^2 * popBias f e + cellInt f e / (T*width e))

def rateCost (f : ℝ → ℝ) (v : ℝ → ℝ) (B : Bins) :=
  ∑ e ∈ B, charge (cellInt (energy f) e) (cellInt f e) (v (width e))

theorem rateCost_eq (h : H1Density f) (hb : FreePartition B) (hm : ∀ e ∈ B, 0 < M e)
    (v : ℝ → ℝ) : rateCost f v (subdivide B M) =
      totalCharge f B (fun e => v (rateWidth e (M e))) := by
  unfold rateCost totalCharge
  rw [subdivision_sum hb hm]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [piece_width,charge,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,
    piece_integral hb hm he (int_cell (show IntervalIntegrable (energy f) volume 0 1 from h.sq) hb he),
    piece_integral hb hm he (int_cell (int_density h) hb he)]

theorem fixedC_le_rateCost (h : H1Density f) (hb : FreePartition B) {k : ℕ} (hk : runs B ≤ k)
    {v : ℝ → ℝ} (hv : ∀ w, 0 < w → 0 < v w) : fixedC f k ≤ rateCost f v B := by
  obtain ⟨R,hr,hc,m,hm,rfl⟩ := (run_budget_iff hb k).mp hk
  rw [rateCost_eq h hr hm]
  exact (fixedC_le h hr hc).trans (sum_le_charge h hr (fun e he => hv _ (width_spec hr hm he).1))

end OracleCount.PseudoRegular
