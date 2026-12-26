module

public import GridGeneral.Count
public import GridGeneral.BestStrict

/-! # The costs of a pilot against the costs of the oracle

Let e = g - f. The cost of a bin for the target f + e is its cost for f, plus a sum over the cells of
the bin, minus 2 (H - b) ∫ e. The sum over cells does not change which chains are best. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral
variable {f g e : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {l r : ℝ}

/-! ### Sums over the bins of a partition -/

theorem gp_zero (G : ℕ) : gp G 0 = 0 := by simp [gp]

theorem gp_self (hG : 0 < G) : gp G G = 1 := div_self (by exact_mod_cast hG.ne')

/-- Differences add up over the bins. -/
theorem sum_tele (hG : 0 < G) (h : PartitionOn (OnGrid G) B) (F : ℝ → ℝ) :
    ∑ d ∈ B, (F d.2 - F d.1) = F 1 - F 0 := by
  classical
  let D (c : ℕ) : ℝ := F (gp G (c+1)) - F (gp G c)
  have h1 (d) (hd : d ∈ B) : F d.2 - F d.1 =
      ∑ c ∈ Finset.range G, if d.1 ≤ gp G c ∧ gp G (c+1) ≤ d.2 then D c else 0 := by
    obtain ⟨i, j, hij, hj, rfl⟩ := bin_index hG h hd
    rw [← Finset.sum_filter]
    have : (Finset.range G).filter (fun c => gp G i ≤ gp G c ∧ gp G (c+1) ≤ gp G j) =
        Finset.Ico i j := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, gp_le hG]
      omega
    simp only [this, D]
    exact (Finset.sum_Ico_sub (fun c => F (gp G c)) hij.le).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 (c) (hc : c ∈ Finset.range G) :
      (∑ d ∈ B, if d.1 ≤ gp G c ∧ gp G (c+1) ≤ d.2 then D c else 0) = D c := by
    have hc := Finset.mem_range.1 hc
    obtain ⟨d, hd, hd1⟩ := h.covers (gp G c) ⟨gp_nonneg _ _,
      lt_of_lt_of_le ((gp_lt hG).2 hc) ((gp_le_one hG).2 le_rfl)⟩
    obtain ⟨i, j, hij, hj, rfl⟩ := bin_index hG h hd
    rw [Finset.sum_eq_single_of_mem _ hd]
    · rw [ite_eq_left ⟨hd1.1, (gp_le hG).2 ((gp_lt hG).1 hd1.2)⟩]
    · intro d' hd' hne
      rw [ite_eq_right]
      rintro ⟨a1, a2⟩
      have a3 : gp G c < d'.2 := lt_of_lt_of_le ((gp_lt hG).2 (Nat.lt_succ_self c)) a2
      rcases h.sep _ hd' _ hd with h' | h' | h'
      · exact hne h'
      · linarith [hd1.1]
      · linarith [hd1.2]
  rw [Finset.sum_congr rfl h2, Finset.sum_range_sub (fun c => F (gp G c)), gp_self hG, gp_zero]

/-! ### Targets with the same fits -/

/-- A cell sum in the bin costs does not change the best fits. -/
theorem fit_transfer (hG : 0 < G) (hf : Continuous f) (hg : Continuous g) (A : ℝ → ℝ)
    (hA : ∀ l r, 0 ≤ l → l < r → r ≤ 1 → binLossOf g X l r = binLossOf f X l r + (A r - A l))
    (h : GridFit f X G B) : GridFit g X G B := by
  have h1 (C : Bins) (hC : PartitionOn (OnGrid G) C) :
      histLoss g X C = histLoss f X C + (A 1 - A 0) := by
    rw [hC.histLoss_cont X hf, hC.histLoss_cont X hg, ← sum_tele hG hC A, lossOf, lossOf,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d hd => by
      have := hC.proper d hd
      exact hA _ _ this.1 this.2.1 this.2.2
  exact ⟨h.1, fun C hC => by rw [h1 B h.1, h1 C hC]; linarith [h.2 C hC]⟩

/-- The cost of a bin for the target f + e. -/
theorem binLoss_add (hf : Continuous f) (he : Continuous e) (X : Fin n → ℝ) (l r : ℝ) :
    binLossOf (fun x => f x + e x) X l r = binLossOf f X l r +
      ((∫ x in l..r, (e x ^ 2 + 2 * f x * e x)) - 2 * sampleHeight X l r * ∫ x in l..r, e x) := by
  unfold binLossOf
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- A constant added to the target does not change the best fits. -/
theorem fit_add_const (hG : 0 < G) (hg : Continuous g) (c : ℝ) (h : GridFit g X G B) :
    GridFit (fun x => g x + c) X G B := by
  refine fit_transfer hG hg (by fun_prop)
    (fun x => (∫ y in (0:ℝ)..x, (c ^ 2 + 2 * g y * c)) - 2 * c * leftCDF X x) (fun l r _ hlr _ => ?_) h
  rw [binLoss_add hg continuous_const, intervalIntegral.integral_const, smul_eq_mul, sampleHeight,
    sampleMass_eq X hlr.le, ← intervalIntegral.integral_interval_sub_left
      ((by fun_prop : Continuous _).intervalIntegrable (0:ℝ) r)
      ((by fun_prop : Continuous _).intervalIntegrable (0:ℝ) l)]
  have := (sub_pos.2 hlr).ne'
  field_simp; ring

/-! ### Costs in a window -/

/-- The cell sum. -/
def cellSum (f e : ℝ → ℝ) (n G k : ℕ) (b : ℝ) (i : ℕ) : ℝ :=
  n * ((∫ x in (0:ℝ)..gp G (k+i), (e x ^ 2 + 2 * f x * e x)) - 2 * b * ∫ x in (0:ℝ)..gp G (k+i), e x)

/-- The part of the difference that depends on the chain. -/
def pert (e : ℝ → ℝ) (X : Fin n → ℝ) (G k : ℕ) (b : ℝ) (i j : ℕ) : ℝ :=
  -(2 * n * (sampleHeight X (gp G (k+i)) (gp G (k+j)) - b) * ∫ x in gp G (k+i)..gp G (k+j), e x)

theorem cost_pilot (hf : Continuous f) (he : Continuous e) (X : Fin n → ℝ) (G k : ℕ) (b : ℝ)
    (i j : ℕ) : cellCost (fun x => f x + e x) X (gp G k) (1/G) i j =
      cellCost f X (gp G k) (1/G) i j + pert e X G k b i j +
        (cellSum f e n G k b j - cellSum f e n G k b i) := by
  rw [cost_gp, cost_gp, binLoss_add hf he, pert, cellSum, cellSum,
    ← intervalIntegral.integral_interval_sub_left
      ((by fun_prop : Continuous fun x => e x ^ 2 + 2 * f x * e x).intervalIntegrable (0:ℝ) _)
      ((by fun_prop : Continuous fun x => e x ^ 2 + 2 * f x * e x).intervalIntegrable (0:ℝ) _),
    ← intervalIntegral.integral_interval_sub_left (he.intervalIntegrable (0:ℝ) _)
      (he.intervalIntegrable (0:ℝ) _)]
  ring

/-- The height times the length, minus b times the length, is a count error plus a bias. -/
theorem pert_bound (hf : Continuous f) (hG : 0 < G) {k i j : ℕ} (hij : i < j)
    {b s t η : ℝ}
    (h1 : |massErr f X (gp G (k+i)) (gp G (k+j))| ≤ s)
    (h2 : ∀ y ∈ Icc (gp G (k+i)) (gp G (k+j)), |f y - b| ≤ t)
    (h3 : ∀ y ∈ Icc (gp G (k+i)) (gp G (k+j)), |e y| ≤ η) :
    |pert e X G k b i j| ≤ 2 * n * (s + t * (gp G (k+j) - gp G (k+i))) * η := by
  have hlt : gp G (k+i) < gp G (k+j) := (gp_lt hG).2 (by omega)
  set l := gp G (k+i)
  set r := gp G (k+j)
  have hw := sub_pos.2 hlt
  have b1 : |∫ x in l..r, e x| ≤ η * (r-l) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := η) (f := e)
      fun y hy => by rw [uIoc_of_le hlt.le] at hy; exact h3 y (Ioc_subset_Icc_self hy)
    rwa [Real.norm_eq_abs, abs_of_pos hw] at this
  have b2 : |∫ x in l..r, (f x - b)| ≤ t * (r-l) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := t)
      (f := fun x => f x - b)
      fun y hy => by rw [uIoc_of_le hlt.le] at hy; exact h2 y (Ioc_subset_Icc_self hy)
    rwa [Real.norm_eq_abs, abs_of_pos hw] at this
  have b3 : (sampleHeight X l r - b) * (r-l) = massErr f X l r + ∫ x in l..r, (f x - b) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, massErr, prim_sub hf, sampleHeight]
    field_simp; ring
  have b4 : |sampleHeight X l r - b| * (r-l) ≤ s + t*(r-l) := by
    rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw, b3]
    exact (abs_add_le _ _).trans (add_le_add h1 b2)
  have hη : 0 ≤ η := (abs_nonneg _).trans (h3 l ⟨le_rfl, hlt.le⟩)
  rw [pert, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*n)]
  calc 2*n*|sampleHeight X l r - b| * |∫ x in l..r, e x|
      ≤ 2*n*|sampleHeight X l r - b| * (η * (r-l)) := by gcongr
    _ = 2*n*(|sampleHeight X l r - b| * (r-l)) * η := by ring
    _ ≤ _ := by gcongr

/-! ### Cell sums do not change the events -/

section additive
variable {c : ℕ → ℕ → ℝ} {F : ℕ → ℝ} {M d o R p q : ℕ}

theorem optBetween_additive (c : ℕ → ℕ → ℝ) (F : ℕ → ℝ) (h : p ≤ q) :
    optBetween (fun i j => c i j + (F j - F i)) p q = optBetween c p q + (F q - F p) := by
  have h1 := opt_additive (fun a b => c (p+a) (p+b)) (fun a => F (p+a)) (q-p)
  have h2 := opt_additive (fun a b => c (p+a) (p+b) + (F (p+b) - F (p+a)))
    (fun a => -F (p+a)) (q-p)
  have h3 : (fun i j => c (p+i) (p+j) + (F (p+j) - F (p+i)) + (-F (p+j) - -F (p+i))) =
      fun a b => c (p+a) (p+b) := by funext i j; ring
  rw [h3] at h2
  simp only [Nat.add_sub_cancel' h, add_zero] at h1 h2
  unfold optBetween
  linarith

theorem forced_additive : Forced (fun i j => c i j + (F j - F i)) M d ↔ Forced c M d := by
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

theorem through_additive (h : Through (fun i j => c i j + (F j - F i)) o R) : Through c o R := by
  obtain ⟨d₁, d₂, a1, a2, a3, a4, F1, F2, h1⟩ := h
  refine ⟨d₁, d₂, a1, a2, a3, a4, forced_additive.1 F1, forced_additive.1 F2,
    fun i j b1 b2 b3 b4 => ?_⟩
  have := h1 i j b1 b2 b3 b4
  rw [optBetween_additive c F (by omega), optBetween_additive c F b1, optBetween_additive c F b4]
    at this
  linarith

theorem around_additive (h : Around (fun i j => c i j + (F j - F i)) o R) : Around c o R := by
  obtain ⟨d₁, d₂, a1, a2, a3, a4, F1, F2, h1⟩ := h
  refine ⟨d₁, d₂, a1, a2, a3, a4, forced_additive.1 F1, forced_additive.1 F2, ?_⟩
  rw [optBetween_additive c F (by omega), optBetween_additive c F a1.le,
    optBetween_additive c F a2.le] at h1
  linarith

end additive

end OracleCount.GridPilot
