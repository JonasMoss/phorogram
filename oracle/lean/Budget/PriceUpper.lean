module

public import Budget.PriceDens
public import Threshold.PinVal
import Mathlib.Tactic

/-! # The upper bound for the priced loss

`pricedLoss` is a pinned value for the interval [0,1], so it is measurable. Optimal chains in the
blocks join to a partition, which gives the upper bound for the mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {n N m : ℕ} {f g : ℝ → ℝ} {t : ℝ}

/-! ### The priced loss -/

instance : Nonempty {B : Bins // FreePartition B} :=
  ⟨⟨{((0:ℝ),(1:ℝ))}, AlmostSure.PartOn.free.mp (.single one_pos)⟩⟩

theorem priced_bdd (f : ℝ → ℝ) (ht : 0 ≤ t) (X : Fin n → ℝ) :
    BddBelow (range fun B : {B : Bins // FreePartition B} =>
      (n * histLoss f X B + t * B.1.card)) :=
  ⟨0, forall_mem_range.2 fun B => by have := histLoss_nonneg f X B.1; positivity⟩

theorem pricedLoss_le (f : ℝ → ℝ) (ht : 0 ≤ t) (X : Fin n → ℝ) {B : Bins}
    (hB : FreePartition B) : pricedLoss f t X ≤ n * histLoss f X B + t * B.card :=
  ciInf_le (priced_bdd f ht X) ⟨B, hB⟩

theorem pricedLoss_nonneg (f : ℝ → ℝ) (ht : 0 ≤ t) (X : Fin n → ℝ) : 0 ≤ pricedLoss f t X :=
  le_ciInf fun B => by have := histLoss_nonneg f X B.1; positivity

/-- Some partition comes close to the infimum. -/
theorem pricedLoss_near (f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, FreePartition B ∧ n * histLoss f X B + t * B.card ≤ pricedLoss f t X + ε := by
  obtain ⟨B, h⟩ := exists_lt_of_ciInf_lt (show pricedLoss f t X < pricedLoss f t X + ε by linarith)
  exact ⟨B.1, B.2, h.le⟩

theorem pricedLoss_ext (f : ℝ → ℝ) (t : ℝ) (X : Fin n → ℝ) :
    pricedLoss (ext f) t X = pricedLoss f t X := by
  simp only [pricedLoss, histLoss_ext]

theorem pricedLoss_pin (hf : Continuous f) (hn : 0 < n) (t : ℝ) (X : Fin n → ℝ) :
    pricedLoss f t X = Threshold.pinVal f n t 0 1 (draw n X) := by
  have h (B : Bins) (hB : FreePartition B) :
      ∑ e ∈ B, (AlmostSure.binCost f n (draw n X) e + t) = n * histLoss f X B + t * B.card := by
    rw [Finset.sum_add_distrib, AlmostSure.cost_eq hf hn X hB, Finset.sum_const, nsmul_eq_mul,
      mul_comm t]
  unfold pricedLoss Threshold.pinVal
  refine Function.Surjective.iInf_congr
    (fun B : {B : Bins // FreePartition B} =>
      (⟨B.1, AlmostSure.PartOn.free.mpr B.2⟩ : {P : Bins // AlmostSure.PartOn 0 1 P}))
    (fun P => ⟨⟨P.1, AlmostSure.PartOn.free.mp P.2⟩, rfl⟩) fun B => h B.1 B.2

theorem measurable_pricedLoss (hf : Continuous f) (hn : 0 < n) (ht : 0 ≤ t) :
    Measurable (pricedLoss (n := n) f t) := by
  have h := ((Threshold.pinVal_measurable hf hn ht one_pos).mono
    (AlmostSure.region_le _ _) le_rfl).comp (measurable_draw n)
  rwa [show pricedLoss (n := n) f t = Threshold.pinVal f n t 0 1 ∘ draw n from
    funext fun X => pricedLoss_pin hf hn t X]

/-! ### Joining -/

/-- A chain of cells is a partition of its interval. -/
theorem opt_patchP (ht : 0 ≤ t) (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (J j : ℕ) :
    ∃ C, Patch (fun _ => True) (node N m J 0) (node N m J j) C ∧ n * lossOf f X C + t * C.card ≤
      SharpRisk.opt (fun i j => blockCost f X N m J i j + t) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨∅, patch_empty _, by simp [lossOf, opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => blockCost f X N m J i j + t) hj
      obtain ⟨C, hC, hl⟩ := ih i hi
      have hlt := node_strict hN hm J hi
      have hs := Patch.singleton (allowed := fun _ => True) hlt trivial trivial
      refine ⟨_, hC.append hs (node_mono N m J (Nat.zero_le i)) hlt.le, ?_⟩
      have hc : ((C ∪ {(node N m J i, node N m J j)}).card : ℝ) ≤ C.card + 1 := by
        exact_mod_cast Finset.card_union_le _ _
      have h1 := mul_le_mul_of_nonneg_left hc ht
      have h2 : n * lossOf f X {(node N m J i, node N m J j)} = blockCost f X N m J i j := by
        rw [lossOf, Finset.sum_singleton, blockCost]
      rw [hC.lossOf_append hs, mul_add, he, h2]
      linarith

/-- The first J blocks together. -/
theorem blocks_patchP (ht : 0 ≤ t) (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m)
    (J : ℕ) : ∃ C, Patch (fun _ => True) 0 ((J:ℝ)/N) C ∧
      n * lossOf f X C + t * C.card ≤ ∑ i ∈ Finset.range J, blockP t f X N m i := by
  classical
  induction J with
  | zero => exact ⟨∅, by simpa using patch_empty 0, by simp [lossOf]⟩
  | succ J ih =>
    obtain ⟨C, hC, hl⟩ := ih
    obtain ⟨C', hC', hl'⟩ := opt_patchP ht f X hN hm J m
    rw [node_first, node_end N J hm] at hC'
    have h1 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    refine ⟨C ∪ C', by push_cast; exact hC.append hC' (by positivity) h1, ?_⟩
    have hc : ((C ∪ C').card : ℝ) ≤ C.card + C'.card := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 := mul_le_mul_of_nonneg_left hc ht
    rw [hC.lossOf_append hC', mul_add, Finset.sum_range_succ, blockP]
    linarith

theorem priced_le_blocks (ht : 0 ≤ t) (hD : Dens f g) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) :
    pricedLoss f t X ≤ ∑ J ∈ Finset.range N, blockP t f X N m J := by
  obtain ⟨C, hC, hl⟩ := blocks_patchP ht f X hN hm N
  rw [div_self (by positivity : (N:ℝ) ≠ 0)] at hC
  have hP : FreePartition C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← hP.histLoss_cont X hD.cont] at hl
  exact (pricedLoss_le f ht X hP).trans hl

theorem integrable_priced (ht : 0 ≤ t) (hD : Dens f g) (hn : 0 < n) :
    Integrable (pricedLoss (n := n) f t) (iidLaw (densLaw f) n) := by
  refine (integrable_blockP ht hD hn one_pos (N := 1) one_pos).mono'
    (measurable_pricedLoss hD.cont hn ht).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (pricedLoss_nonneg f ht X)]
  simpa using priced_le_blocks ht hD X one_pos one_pos

/-- **The upper bound**, for a density on the line. -/
theorem priced_upper (ht : 0 ≤ t) (hD : Dens f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ X, pricedLoss f t X ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ) ≤
      (∫ x in (0:ℝ)..1, priceD f g t x) + ε := by
  obtain ⟨q, h1, hq⟩ := (((mesh_limitP hD ht).eventually_lt_const
    (lt_add_of_pos_right _ hε)).and (eventually_gt_atTop 0)).exists
  filter_upwards [(blockSumP_tendsto ht hD hq hq).eventually_lt_const h1,
    eventually_gt_atTop 0] with n h2 hn
  have hm : 0 < q*q := Nat.mul_pos hq hq
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) h2.le
  have hI : ∀ J ∈ Finset.range (blocks q n), Integrable
      (fun X => blockP t f X (blocks q n) (q*q) J) (iidLaw (densLaw f) n) := fun J hJ =>
    integrable_blockP ht hD hn hm (Finset.mem_range.mp hJ)
  rw [← integral_finsetSum _ hI]
  exact integral_mono (integrable_priced ht hD hn) (integrable_finsetSum _ hI)
    fun X => priced_le_blocks ht hD X (blocks_pos hq hn) hm

end OracleCount.Budget
