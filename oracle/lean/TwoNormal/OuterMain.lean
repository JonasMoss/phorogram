module

public import TwoNormal.OuterArm
public import TwoNormal.OuterWindow
import TameBins.GapRestMain
import Mathlib.Tactic

/-!
# The bins outside of the flat intervals do not depend on what is in these

`outerCount` is the statement `TwoNormal.OuterCount`. The cuts `Rest.Cuts` are made for `h` only.
They divide the line into flat intervals and, for each curved piece, an arm, a window and an arm.
The statistic `R` is the sum of the statistics of the arms and windows. `Rest.Cuts.count` is about
the knots and the data only, so it holds for the best cores of all twins.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open OracleCount (Batch draw)
open OracleCount.CLT (countField)
open TameBins.Zone.Parts (Err obs)
open TameBins.Rest (inside End CurvedEnd cl lo hi Ix curvedGaps allCuts loEnd hiEnd)
open Exhaust (seg seg_nonempty)
namespace Out

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ}

theorem Twin.self (hh : Level h) : Twin h J h :=
  ⟨hh.shape.density, hh.domain, fun _ _ => rfl, fun _ => rfl⟩

theorem level_le (hh : Level h) (x : ℝ) : h x ≤ 2 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · linarith [hh.high x hx]
  · rw [hh.domain.support x hx]; norm_num

/-- For the pieces of `h` in curved gaps there is one statistic for each. -/
theorem exists_cuts (hh : Level h) (hJ : Flats h J) : ∃ Z : Finset ℝ, ∀ η : ℝ, 0 < η →
    ∃ c d : EReal × EReal → ℝ, Rest.Cuts h J Z c d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ i : curvedGaps h Z × Fin 3, Same h J n
        (cl (lo (f := h) (Z := Z) J c d (.inl i)) (hi (f := h) (Z := Z) J c d (.inl i)))
        (η * √n) := by
  classical
  have hd := hh.shape.density
  obtain ⟨C, K₀, hC, hK₀, hT⟩ := tools
  obtain ⟨B, hB, hA⟩ := arm_same hC.le hK₀
  obtain ⟨Z₀, hZ₀⟩ := hh.shape.pieces
  set Z : Finset ℝ := Z₀ ∪ (Finset.univ.image (fun k => sInf (J k)) ∪
    Finset.univ.image fun k => sSup (J k)) with hZ
  refine ⟨Z, fun η hη => ?_⟩
  have thin (e : End) (he : CurvedEnd h e) :
      ∀ᶠ j in Zone.deep e, Zone.Thin h e j (η / B) :=
    Zone.armThin h e hh.shape he (Stair.noCritical hh.shape hh.domain (level_le hh) e he) _
      (by positivity)
  have cuts : ∀ g : EReal × EReal, ∃ c d : ℝ, g ∈ curvedGaps h Z → c ∈ seg g.1 g.2 ∧
      d ∈ seg g.1 g.2 ∧ c < d ∧
      (∃ j, cl g.1 c = Zone.arm (loEnd g.1) j ∧ Zone.Thin h (loEnd g.1) j (η / B)) ∧
      ∃ j, cl d g.2 = Zone.arm (hiEnd g.2) j ∧ Zone.Thin h (hiEnd g.2) j (η / B) := by
    intro g
    by_cases hg : g ∈ curvedGaps h Z
    swap
    · exact ⟨0, 0, fun h => (hg h).elim⟩
    obtain ⟨h1, h2⟩ := Rest.mem_curved.1 hg
    have h3 := (Rest.mem_gaps.1 h1).2.1
    obtain ⟨m, hm⟩ := seg_nonempty h3
    obtain ⟨j, h4, h5⟩ := ((thin _ (h2.lo h3)).and
      ((Zone.tendsto_pt _).eventually (Rest.lo_near hm.1))).exists
    obtain ⟨j', h7, h8⟩ := ((thin _ (h2.hi h3)).and
      ((Zone.tendsto_pt _).eventually (Rest.hi_near hm.2))).exists
    exact ⟨_, _, fun _ => ⟨⟨h5.1, (EReal.coe_lt_coe_iff.2 h5.2).trans hm.2⟩,
      ⟨hm.1.trans (EReal.coe_lt_coe_iff.2 h8.1), h8.2⟩, h5.2.trans h8.1,
      ⟨j, Rest.cl_lo (h3.trans_le le_top) _, h4⟩, j', Rest.cl_hi (bot_le.trans_lt h3) _, h7⟩⟩
  choose c d hcd using cuts
  have H : Rest.Cuts h J Z c d := ⟨hd, hJ, fun g hg => Rest.gap_kind hZ₀ fun z hz =>
      (Rest.mem_gaps.1 hg).2.2 z (Finset.mem_union_left _ hz), fun k =>
    ⟨Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
      Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩,
    fun g hg => ⟨(hcd g hg).1, (hcd g hg).2.1, (hcd g hg).2.2.1⟩⟩
  -- the pieces lie outside of the flat intervals
  have hoff (i : curvedGaps h Z × Fin 3) :
      cl (lo (f := h) (Z := Z) J c d (.inl i)) (hi (f := h) (Z := Z) J c d (.inl i)) ⊆ off J := by
    intro x hx hx'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    obtain ⟨-, -, -, e, -⟩ := (hJ.flat k).shape hd
    rw [e] at hk
    have hb := H.bounds i.1 i.2
    rcases H.gap_flat i.1.2 k with h1 | h1
    · exact not_lt.2 (EReal.coe_le_coe_iff.1 (hx.2.trans (hb.2.trans h1))) hk.1
    · exact not_lt.2 (EReal.coe_le_coe_iff.1 (h1.trans (hb.1.trans hx.1))) hk.2
  refine ⟨c, d, H, ?_⟩
  have hw : ∀ᶠ n : ℕ in atTop, ∀ g : curvedGaps h Z,
      Same h J n (cl (c g.1) (d g.1)) (η * √n) := eventually_all.2 fun g => by
    have hg := hcd g.1 g.2
    obtain ⟨p, q, hp, hq, hpq⟩ := (Rest.mem_curved.1 g.2).2.around hg.1 hg.2.1
    have := hoff (g, 1)
    simp only [lo, hi, Rest.cl_coe] at this ⊢
    exact window_same hT hd hC (level_le hh) hpq hp hq hg.2.2.1 this hη
  filter_upwards [hT, hw] with n hT hw ⟨g, j⟩
  have hg := hcd g.1 g.2
  have hη' : B * (η / B) = η := by field_simp
  fin_cases j
  · obtain ⟨j, e, h1⟩ := hg.2.2.2.1
    have := hoff (g, 0)
    simp only [lo, hi] at this
    change Same h J n (cl g.1.1 (c g.1)) _
    rw [e] at this ⊢
    exact hη' ▸ hA n h K J _ j _ hT hd hh.domain h1 this
  · exact hw g
  · obtain ⟨j, e, h1⟩ := hg.2.2.2.2
    have := hoff (g, 2)
    simp only [lo, hi] at this
    change Same h J n (cl (d g.1) g.1.2) _
    rw [e] at this ⊢
    exact hη' ▸ hA n h K J _ j _ hT hd hh.domain h1 this

end Out
open Out

/-- **The bins outside of the flat intervals.** -/
theorem outerCount : OuterCount := by
  classical
  intro h K J hh hJ δ hδ
  have hd := hh.shape.density
  obtain ⟨Z, hZ⟩ := exists_cuts hh hJ
  set N : ℝ := (Fintype.card (curvedGaps h Z × Fin 3) : ℝ) + 1
  have hN : 0 < N := by positivity
  obtain ⟨c, d, H, hP⟩ := hZ (√δ / N) (by positivity)
  set B : ℝ := (allCuts h Z c d).card + 2
  have hroot : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hP, eventually_gt_atTop 0, hroot.eventually_ge_atTop (B / (√δ / N))]
    with n hP hn hB
  rw [div_le_iff₀ (by positivity)] at hB
  choose Y y1 y2 using hP
  set R : Batch → ℝ := fun w => ∑ i, Y i w
  have hR : Measurable[countField (off J)] R :=
    @Finset.measurable_fun_sum _ _ _ _ _ _ (countField _) _ _ fun i _ => y1 i
  have key : ∀ g, Twin h J g → ∃ E : (Fin n → ℝ) → ℝ, MemLp E 2 (samples g n) ∧
      ∫ X, E X ^ 2 ∂samples g n ≤ δ * n ∧
      ∀ᵐ X ∂samples g n, ∀ s, Gap.IsBest g (Icc 0 1) X s →
        |((Gap.cells n s).length : ℝ) - ∑ k, (inside (shut (J k)) s : ℝ) - R (draw n X)| ≤ E X := by
    intro g hg
    have := hg.density.prob_samples n
    choose E e1 e2 using fun i => y2 i g hg
    have hE : Err (samples g n) (fun X => ∑ i, E i X + B) (√δ * √n) := by
      refine ((Err.sum Finset.univ (fun i _ => e1 i) fun i _ => by positivity).add
        (.of_sq (memLp_const B) (by positivity) (by simp)) (by positivity)
        (show (0 : ℝ) ≤ B by positivity)).mono ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc _ ≤ Fintype.card (curvedGaps h Z × Fin 3) * (√δ / N * √n) + √n * (√δ / N) := by gcongr
        _ = N * (√δ / N * √n) := by simp only [N]; ring
        _ = _ := by field_simp
    refine ⟨_, hE.1, (hE.sq (by positivity)).trans (le_of_eq ?_), ?_⟩
    · rw [mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hX : ∀ᵐ X ∂samples g n, ∀ i, h (X i) ≠ 0 ∧ X i ∉ Z := by
      refine ae_samples hg.density n (P := fun x => h x ≠ 0 ∧ x ∉ Z) ?_
      filter_upwards [compl_mem_ae_iff.2 (Z.finite_toSet.measure_zero volume)] with x hx h0
      refine ⟨?_, by simpa using hx⟩
      by_cases hx' : x ∈ Icc (0 : ℝ) 1
      · linarith [hh.low x hx']
      · exact absurd (hg.domain.support x hx') h0
    filter_upwards [hX, ae_all_iff.2 e2] with X hX e2 s hs
    have h1 := H.count hX hs.1
    rw [Fintype.sum_sum_type] at h1
    have h2 (k : Fin K) : cl (lo (f := h) (Z := Z) J c d (.inr k))
        (hi (f := h) (Z := Z) J c d (.inr k)) = shut (J k) := Rest.cl_coe _ _
    simp only [h2] at h1
    have h3 := (Finset.abs_sum_le_sum_abs (fun i => _ - Y i (draw n X)) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => e2 i s hs)
    rw [Finset.sum_sub_distrib] at h3
    have h4 := abs_le.1 h1
    have h5 := abs_le.1 h3
    simp only [R]
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  refine ⟨R, hR, ?_, key⟩
  have := hd.prob_samples n
  obtain ⟨E, e1, -, e3⟩ := key h (Twin.self hh)
  have hm : Measurable fun X : Fin n → ℝ => R (draw n X) :=
    (hR.mono (OracleCount.CLT.countField_le _) le_rfl).comp (OracleCount.measurable_draw n)
  refine (e1.add (memLp_const (n + 2 + K * n : ℝ))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [e3, Rest.exists_cores hd hh.domain hn, ae_injective h n]
    with X hX ⟨_, s, hs, _⟩ hinj
  obtain ⟨c1, c2⟩ := Zone.Cell.core_facts hs.1
  have k1 (I : Set ℝ) (hI : I.OrdConnected) : (inside I s : ℝ) ≤ n := by
    exact_mod_cast (Zone.Parts.inside_le_obs hinj c1 c2 hI).trans (Zone.Parts.obs_le _ _)
  have k2 : ((Gap.cells n s).length : ℝ) ≤ inside univ s + 2 := by
    exact_mod_cast (Rest.cells_length n s).2
  have k3 := k1 univ ordConnected_univ
  have k4 : ∑ k, (inside (shut (J k)) s : ℝ) ≤ K * n := by
    refine (Finset.sum_le_sum fun k _ => k1 _ ordConnected_Icc).trans (le_of_eq ?_)
    simp
  have k5 : 0 ≤ ∑ k, (inside (shut (J k)) s : ℝ) := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have k6 := abs_le.1 (hX s hs)
  have k7 : (0 : ℝ) ≤ (Gap.cells n s).length := Nat.cast_nonneg _
  have k8 : (0 : ℝ) ≤ K * n := by positivity
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  constructor <;> linarith [k6.1, k6.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end TwoNormal
