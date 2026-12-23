module

public import LineRisk.CopyBasic
public import SharpRisk.KnotStep

/-! # Chains of bins with knots in S

`lineKnotLoss` is the smallest loss with knots in S. It is bounded by the loss of a chain in the
middle plus the losses of the bins of two infinite chains in the tails. For each sample finitely
many of the tail bins are used. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {a b : ℝ} {C : Bins}

/-! ### The smallest loss with knots in S -/

/-- The smallest loss over the fits with knots in S. -/
def lineKnotLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) : ℝ :=
  ⨅ C : {C : Bins // LineFit X C ∧ KnotsIn S C}, lineLoss f X C.val

theorem lineKnotLoss_le (f : ℝ → ℝ) (h : LineFit X C) (hk : KnotsIn S C) :
    lineKnotLoss f X S ≤ lineLoss f X C :=
  ciInf_le (f := fun C : {C : Bins // LineFit X C ∧ KnotsIn S C} => lineLoss f X C.val)
    ⟨0, by rintro _ ⟨C, rfl⟩; exact lineLoss_nonneg f X C.val⟩ ⟨C, h, hk⟩

/-- A choice of an allowed knot just below each point. -/
theorem exists_down {d K w : ℝ} (hS : LineFine S d K w) (hdw : d ≤ w) : ∃ ρ : ℝ → ℝ,
    ∀ z, ρ z ∈ S ∧ ρ z ≤ z ∧ z - ρ z ≤ w ∧ (d - K ≤ z → z ≤ K → z - ρ z ≤ d) := by
  classical
  have hex (z : ℝ) : ∃ s, s ∈ S ∧ s ≤ z ∧ z - s ≤ w ∧ (d - K ≤ z → z ≤ K → z - s ≤ d) := by
    by_cases h : d - K ≤ z ∧ z ≤ K
    · obtain ⟨s, hs, h1, h2⟩ := hS.middle z h.1 h.2
      exact ⟨s, hs, h2, by linarith, fun _ _ => by linarith⟩
    · obtain ⟨s, hs, h1, h2⟩ := hS.line z
      exact ⟨s, hs, h2, by linarith, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  choose ρ hρ using hex
  exact ⟨ρ, hρ⟩

/-! ### Patches -/

theorem empty_patch (S : Set ℝ) (a : ℝ) : Patch (· ∈ S) a a ∅ := by constructor <;> simp

/-- A chain that covers all observations is a fit with knots in S. -/
theorem patch_fit (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2)
    (hC : Patch (· ∈ S) a b C) (hab : a ≤ b) (hX : ∀ i, X i ∈ Ico a b) :
    LineFit X C ∧ KnotsIn S C ∧
      lineLoss f X C = lossOf f X C + ((∫ x, f x ^ 2) - ∫ x in a..b, f x ^ 2) := by
  have h : LineFit X C := ⟨fun e he => (hC.proper e he).2.1, hC.sep, fun i => hC.covers _ (hX i)⟩
  refine ⟨h, hC.knots, ?_⟩
  rw [h.loss_eq hf hf2, hC.lossOf_eq hab hf hf2]
  ring

/-- The best chain on a list of increasing nodes in S. -/
theorem chain_patch (f : ℝ → ℝ) (X : Fin n → ℝ) {s : ℕ → ℝ} {m : ℕ}
    (hs : ∀ i j, i < j → j ≤ m → s i < s j) (hS : ∀ i ≤ m, s i ∈ S) (j : ℕ) (hj : j ≤ m) :
    ∃ C, Patch (· ∈ S) (s 0) (s j) C ∧
      n * lossOf f X C = opt (fun i j => n * binLossOf f X (s i) (s j)) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨∅, empty_patch S _, by simp [lossOf, opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => n * binLossOf f X (s i) (s j)) hj0
      obtain ⟨C, hC, hl⟩ := ih i hi (hi.le.trans hj)
      have hlt := hs i j hi hj
      have h1 := Patch.singleton (allowed := (· ∈ S)) hlt (hS i (hi.le.trans hj)) (hS j hj)
      have h0 : s 0 ≤ s i := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact le_rfl
        · exact (hs 0 i h (hi.le.trans hj)).le
      refine ⟨_, hC.append h1 h0 hlt.le, ?_⟩
      rw [hC.lossOf_append h1, mul_add, hl, he, lossOf, Finset.sum_singleton]

/-- Chains on adjacent intervals are joined. -/
theorem join_patch (f : ℝ → ℝ) (X : Fin n → ℝ) {s : ℕ → ℝ} {c : ℕ → ℝ} {J₀ J₁ : ℕ}
    (h01 : J₀ ≤ J₁) (hs : ∀ J, J₀ ≤ J → J < J₁ → s J ≤ s (J+1))
    (h : ∀ J, J₀ ≤ J → J < J₁ → ∃ C, Patch (· ∈ S) (s J) (s (J+1)) C ∧ n * lossOf f X C = c J) :
    s J₀ ≤ s J₁ ∧ ∃ C, Patch (· ∈ S) (s J₀) (s J₁) C ∧
      n * lossOf f X C = ∑ J ∈ Finset.Ico J₀ J₁, c J := by
  induction J₁, h01 using Nat.le_induction with
  | base => exact ⟨le_rfl, ∅, empty_patch S _, by simp [lossOf]⟩
  | succ J₁ h01 ih =>
    obtain ⟨h1, C, hC, hl⟩ := ih (fun J a b => hs J a (by omega)) fun J a b => h J a (by omega)
    obtain ⟨C', hC', hl'⟩ := h J₁ h01 (by omega)
    have h2 := hs J₁ h01 (by omega)
    refine ⟨h1.trans h2, C ∪ C', hC.append hC' h1 h2, ?_⟩
    rw [hC.lossOf_append hC', mul_add, hl, hl', Finset.sum_Ico_succ_top h01]

/-- One bin between consecutive nodes, going up. -/
theorem up_patch (f : ℝ → ℝ) (X : Fin n → ℝ) {s : ℕ → ℝ} (hs : ∀ i, s i < s (i+1))
    (hS : ∀ i, s i ∈ S) (M : ℕ) : s 0 ≤ s M ∧ ∃ C, Patch (· ∈ S) (s 0) (s M) C ∧
      lossOf f X C = ∑ i ∈ Finset.range M, binLossOf f X (s i) (s (i+1)) := by
  induction M with
  | zero => exact ⟨le_rfl, ∅, empty_patch S _, by simp [lossOf]⟩
  | succ M ih =>
    obtain ⟨h1, C, hC, hl⟩ := ih
    have h2 := Patch.singleton (allowed := (· ∈ S)) (hs M) (hS M) (hS (M+1))
    refine ⟨h1.trans (hs M).le, _, hC.append h2 h1 (hs M).le, ?_⟩
    rw [hC.lossOf_append h2, hl, Finset.sum_range_succ]
    simp only [lossOf, Finset.sum_singleton]

/-- One bin between consecutive nodes, going down. -/
theorem down_patch (f : ℝ → ℝ) (X : Fin n → ℝ) {t : ℕ → ℝ} (ht : ∀ i, t (i+1) < t i)
    (hS : ∀ i, t i ∈ S) (M : ℕ) : t M ≤ t 0 ∧ ∃ C, Patch (· ∈ S) (t M) (t 0) C ∧
      lossOf f X C = ∑ i ∈ Finset.range M, binLossOf f X (t (i+1)) (t i) := by
  induction M with
  | zero => exact ⟨le_rfl, ∅, empty_patch S _, by simp [lossOf]⟩
  | succ M ih =>
    obtain ⟨h1, C, hC, hl⟩ := ih
    have h2 := Patch.singleton (allowed := (· ∈ S)) (ht M) (hS (M+1)) (hS M)
    refine ⟨(ht M).le.trans h1, _, h2.append hC (ht M).le h1, ?_⟩
    rw [h2.lossOf_append hC, hl, Finset.sum_range_succ, add_comm]
    simp only [lossOf, Finset.sum_singleton]

/-- **Middle and tails.** The bounds TL and TR hold for all partial sums, so the finite number of
tail bins can grow until the part of f² outside vanishes. -/
theorem knotLoss_le_parts (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2)
    {s t : ℕ → ℝ} (hs : ∀ i, s i < s (i+1)) (ht : ∀ i, t (i+1) < t i) (hsS : ∀ i, s i ∈ S)
    (htS : ∀ i, t i ∈ S) (hs' : Tendsto s atTop atTop) (ht' : Tendsto t atTop atBot)
    (h0 : t 0 ≤ s 0) (hC : Patch (· ∈ S) (t 0) (s 0) C) {TL TR : ℝ}
    (hL : ∀ M, ∑ i ∈ Finset.range M, binLossOf f X (t (i+1)) (t i) ≤ TL)
    (hR : ∀ M, ∑ i ∈ Finset.range M, binLossOf f X (s i) (s (i+1)) ≤ TR) :
    lineKnotLoss f X S ≤ TL + lossOf f X C + TR := by
  have h1 : Tendsto (fun M => TL + lossOf f X C + TR +
      ((∫ x, f x ^ 2) - ∫ x in t M..s M, f x ^ 2)) atTop (𝓝 (TL + lossOf f X C + TR + 0)) := by
    have := (intervalIntegral_tendsto_integral hf2 ht' hs').const_sub (∫ x, f x ^ 2)
    rw [sub_self] at this
    exact this.const_add _
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ?_
  have hX : ∀ᶠ M in atTop, ∀ i, X i ∈ Ico (t M) (s M) := eventually_all.mpr fun i => by
    filter_upwards [ht'.eventually_le_atBot (X i), hs'.eventually_gt_atTop (X i)] with M a b
    exact ⟨a, b⟩
  filter_upwards [hX] with M hM
  obtain ⟨a1, CL, hCL, l1⟩ := down_patch f X ht htS M
  obtain ⟨a2, CR, hCR, l2⟩ := up_patch f X hs hsS M
  have h2 := hCL.append hC a1 h0
  have h3 := h2.append hCR (a1.trans h0) a2
  obtain ⟨f1, f2, f3⟩ := patch_fit hf hf2 h3 ((a1.trans h0).trans a2) hM
  refine (lineKnotLoss_le f f1 f2).trans ?_
  rw [f3, h2.lossOf_append hCR, hCL.lossOf_append hC, l1, l2]
  linarith [hL M, hR M]

end OracleCount.LineRisk
