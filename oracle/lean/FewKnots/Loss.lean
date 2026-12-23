module

public import FewKnots.Basic
public import Budget.LimitMeas

/-! # The loss on a menu and the budget loss

The loss of a histogram is at least the squared bias of its partition. On a fixed menu of K cells
the least loss lies between the squared bias of the cells and this bias plus a count error with mean
at most A K/n (`menu_mean`). A partition with knots on the menu has at most K bins, so the budget
loss is at most the loss on the menu (`budget_le_menu`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FewKnots
open GeneralPilot SharpRisk GridGeneral Budget
variable {f g : ℝ → ℝ} {n K : ℕ} {B : Bins} {p : ℕ → ℝ}

/-- The loss is at least the squared bias. -/
theorem stepBias_le (h : H1Density f) (X : Fin n → ℝ) (hB : FreePartition B) :
    stepBias f B ≤ histLoss f X B := by
  rw [← stepBias_ext hB, ← GeneralPilot.histLoss_ext, hB.histLoss_cont X h.dens.cont, lossOf]
  refine Finset.sum_le_sum fun e he => ?_
  have h1 := (hB.proper e he).2.1
  rw [binLossOf_bias h.dens.cont X h1]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.2 h1).le)

/-- A partition with knots on a mesh of K cells has at most K bins. -/
theorem mesh_card (hp : Mesh p K) (hB : PartitionOn (· ∈ meshSet p K) B) : B.card ≤ K := by
  classical
  have h1 : B.image Prod.fst ⊆ (Finset.range K).image p := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨i, hi, h2⟩ := (hB.knots e he).1
    have h3 := hB.proper e he
    refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 (hi.lt_of_ne fun h4 => ?_), h2.symm⟩
    rw [h4, hp.last] at h2
    linarith [h3.2.1, h3.2.2]
  have h2 : Set.InjOn Prod.fst (B : Set (ℝ × ℝ)) := by
    intro d hd e he h3
    have h4 := (hB.proper d hd).2.1
    have h5 := (hB.proper e he).2.1
    rcases hB.sep d hd e he with h6 | h6 | h6
    · exact h6
    · linarith
    · linarith
  rw [← Finset.card_image_of_injOn h2]
  exact (Finset.card_le_card h1).trans (Finset.card_image_le.trans_eq (Finset.card_range K))

/-- Any menu of K cells is allowed for the budget K. -/
theorem budget_le_menu (f : ℝ → ℝ) (X : Fin n → ℝ) (hp : Mesh p K) :
    budgetLoss f X K ≤ knotLoss f X (meshSet p K) := by
  have : Nonempty {C : Bins // PartitionOn (· ∈ meshSet p K) C} := ⟨⟨_, mesh_unit hp⟩⟩
  exact le_ciInf fun C => budgetLoss_le f X C.2.free (mesh_card hp C.2)

/-! ### Chains of cells -/

/-- A chain costs at least the sum over the cells, if the cost is superadditive. -/
theorem sum_le_opt {c : ℕ → ℕ → ℝ} {β : ℕ → ℝ} (h : ∀ i j, i < j → j ≤ K →
    ∑ J ∈ Finset.Ico i j, β J ≤ c i j) : ∀ j ≤ K, ∑ J ∈ Finset.range j, β J ≤ opt c j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [opt_zero]
    obtain ⟨i, hi, he⟩ := opt_eq c h0
    rw [he, ← Finset.sum_range_add_sum_Ico _ hi.le]
    exact add_le_add (ih i hi (by omega)) (h i j hi hj)

/-- One bin per cell is a chain. -/
theorem opt_le_sum (c : ℕ → ℕ → ℝ) (j : ℕ) : opt c j ≤ ∑ J ∈ Finset.range j, c J (J+1) := by
  induction j with
  | zero => simp [opt_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [opt_le c (Nat.lt_succ_self j)]

theorem bias_cells (hf : Continuous f) (hp : Mesh p K) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ K) :
    ∑ J ∈ Finset.Ico i j, SharpRisk.bias f (p J) (p (J+1)) ≤ SharpRisk.bias f (p i) (p j) := by
  induction j, hij using Nat.le_induction with
  | base => simp [SharpRisk.bias_self]
  | succ j hij ih =>
    rw [Finset.sum_Ico_succ_top hij]
    have h1 := bias_add_le hf (hp.win_all.le hij (by omega)) (hp.win_all.le (Nat.le_succ j) hj)
    linarith [ih (by omega)]

/-- The least loss on the menu lies between the bias and the bias plus the count errors. -/
theorem menu_bounds (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ) (hp : Mesh p K) :
    cellBias f p K ≤ knotLoss f X (meshSet p K) ∧ n * knotLoss f X (meshSet p K) ≤
      n * cellBias f p K + ∑ J ∈ Finset.range K,
        n * massErr f X (p J) (p (J+1)) ^ 2 / (p (J+1) - p J) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mesh_loss_eq hf X hp]
  constructor
  · refine le_of_mul_le_mul_left ?_ hn'
    rw [mesh_loss_eq hf X hp, cellBias, Finset.mul_sum]
    refine sum_le_opt (K := K) (fun i j hij hj => ?_) K le_rfl
    rw [meshCost_split hf X (hp.lt i j hij hj), ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (bias_cells hf hp i j hij.le hj) hn'.le
    have h2 : 0 ≤ n * massErr f X (p i) (p j) ^ 2 / (p j - p i) :=
      div_nonneg (by positivity) (sub_pos.2 (hp.lt i j hij hj)).le
    linarith
  · refine (opt_le_sum _ K).trans_eq ?_
    rw [cellBias, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun J hJ =>
      meshCost_split hf X (hp.lt _ _ (Nat.lt_succ_self J) (Finset.mem_range.1 hJ))

theorem menu_integrable (h : H1Density f) (hn : 0 < n) (hp : Mesh p K) :
    Integrable (fun X => knotLoss f X (meshSet p K)) (sampleLaw f n) := by
  have h1 := meshLoss_integrable h.dens hn hp
  simp only [h.law_ext, knotLoss_ext] at h1
  exact h1

/-- **The mean loss on a menu.** The constant A depends on f only. -/
theorem menu_mean (h : H1Density f) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n K : ℕ) (p : ℕ → ℝ), 0 < n →
    Mesh p K → cellBias f p K ≤ ∫ X, knotLoss f X (meshSet p K) ∂sampleLaw f n ∧
      ∫ X, knotLoss f X (meshSet p K) ∂sampleLaw f n ≤ cellBias f p K + A * K / n := by
  have hD := h.dens
  refine ⟨supBd ((Ioc (0:ℝ) 1).indicator (deriv f)), (supBd_pos _).le, fun n K p hn hp => ?_⟩
  have := sampleLaw_prob h n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi := menu_integrable h hn hp
  have hb (X : Fin n → ℝ) := menu_bounds hD.cont hn X hp
  simp only [knotLoss_ext, cellBias_ext f hp] at hb
  constructor
  · have h1 := integral_mono (integrable_const (cellBias f p K)) hi fun X => (hb X).1
    rwa [integral_const, probReal_univ, one_smul] at h1
  · have hc (J : ℕ) (hJ : J ∈ Finset.range K) := by
      have hJ := Finset.mem_range.1 hJ
      have := charge_mean hD hn (hp.win_all.mem hJ.le).1 (hp.lt J (J+1) (Nat.lt_succ_self J) hJ)
        (hp.win_all.mem hJ).2
      rw [h.law_ext] at this
      exact this
    have hs := integrable_finsetSum (Finset.range K) fun J hJ => (hc J hJ).1
    have h1 := integral_mono (hi.const_mul (n:ℝ))
      ((integrable_const (n * cellBias f p K)).add hs) fun X => (hb X).2
    simp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (integrable_const _) hs, integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun J hJ => (hc J hJ).1] at h1
    have h2 := Finset.sum_le_sum fun J hJ => (hc J hJ).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    rw [← sub_le_iff_le_add', le_div_iff₀ hn']
    linarith

theorem budget_integrable (h : H1Density f) (hn : 0 < n) (hp : Mesh p K) :
    Integrable (fun X => budgetLoss f X K) (sampleLaw f n) :=
  (menu_integrable h hn hp).mono' (measurable_budgetLoss h hn K).aestronglyMeasurable
    (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (budgetLoss_nonneg f X K)]; exact budget_le_menu f X hp)

end OracleCount.FewKnots
