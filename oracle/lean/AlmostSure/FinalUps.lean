module

public import AlmostSure.FinalBins
public import AlmostSure.Upgrade
public import SharpCount.UpsLimit
import Mathlib.Tactic

/-! # From one probability to almost every sequence, for counts of bins and of up-crossings

Theorem 3 (b) of the note, as an application of Theorem U. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ}

/-- What holds for almost all samples of each size holds along almost every sequence. -/
theorem ae_first (h : H1Density f) {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (hP : ∀ n, ∀ᵐ X ∂sampleLaw f n, P n X) : ∀ᵐ ω ∂seqLaw f, ∀ n, P n (first n ω) := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  refine ae_all_iff.mpr fun n => ae_of_ae_map (measurable_first n).aemeasurable ?_
  rw [first_law]
  exact hP n

/-- Almost surely no sample has ties, and all observations lie in (0,1). -/
theorem ae_regular (h : H1Density f) : ∀ᵐ ω ∂seqLaw f, ∀ n,
    (∀ i, first n ω i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective (first n ω) :=
  ae_first h (P := fun _ X => (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X)
    fun n => (sample_regular h n).mono fun _ hX => ⟨hX.1.mem, reg_injective hX.1⟩

/-- Null sets do not change the probability of failure. -/
theorem mostly_ae {δ : ℝ} {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Mostly f δ P)
    (hQ : ∀ n, ∀ᵐ X ∂sampleLaw f n, Q n X) : Mostly f δ fun n X => P n X ∧ Q n X := by
  filter_upwards [hP] with n ⟨E, h1, h2, h3⟩
  let N := toMeasurable (sampleLaw f n) {X | ¬ Q n X}
  have hN : sampleLaw f n N = 0 := (measure_toMeasurable _).trans (ae_iff.mp (hQ n))
  refine ⟨E ∩ Nᶜ, h1.inter (measurableSet_toMeasurable _ _).compl, ?_, fun X hX => ⟨h3 X hX.1, ?_⟩⟩
  · rw [compl_inter, compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def (sampleLaw f n) N, hN, ENNReal.toReal_zero, add_zero]
    exact h2
  · by_contra hq
    exact hX.2 (subset_toMeasurable _ _ hq)

theorem blocks_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (blockNum n : ℝ) ≤ ε * (n:ℝ)^(2/3:ℝ) := by
  filter_upwards [(blockNum_mul_tendsto (a := -(2/3)) (by norm_num)).eventually_le_const hε,
    eventually_gt_atTop 0] with n h1 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rwa [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1

/-- **Sums over the occupied bins.** -/
theorem weight_ae (h : H1Density f) {φ : ℕ → Batch → ℝ × ℝ → ℝ} (h1 : ∀ n w e, |φ n w e| ≤ 1)
    (hA : ∀ n a b, IsCount a b fun w P => ∑ e ∈ P, φ n w e) {s e : ℝ} (he : 0 < e)
    (hyp : Mostly f (1/2) fun n X => ∀ B, Excess f X B e → (∀ b ∈ B, Full (draw n X) b.1 b.2) →
      ∑ b ∈ occ (draw n X) B, φ n (draw n X) b ≤ s * (n:ℝ)^(2/3:ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e' : ℝ, 0 < e' ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, ∀ B, Excess f (first n ω) B e' →
      (∀ b ∈ B, Full (draw n (first n ω)) b.1 b.2) →
      ∑ b ∈ occ (draw n (first n ω)) B, φ n (draw n (first n ω)) b ≤
        (s+ε) * (n:ℝ)^(2/3:ℝ) := by
  have hb := blocks_small (show 0 < ε/3 by positivity)
  obtain ⟨e', h2, h3⟩ := upgrade h (A := fun n _ w P => ∑ b ∈ P, φ n w b) (fun n J _ => hA n _ _)
    (s := s+ε/3) he (hyp.transfer le_rfl (by
      filter_upwards [hb, eventually_gt_atTop 0] with n h4 hn X hX B hB hF
      have h5 := (abs_le.mp (total_sum hn hB.1 (w := draw n X) (h1 n (draw n X)))).1
      have h6 := hX B hB hF
      simp only [total] at h5 ⊢
      linarith)) (show 0 < ε/3 by positivity)
  refine ⟨e', h2, ?_⟩
  filter_upwards [h3] with ω h3
  filter_upwards [h3, hb, eventually_gt_atTop 0] with n h3 h4 hn B hB hF
  have h5 := (abs_le.mp (total_sum hn hB.1 (w := draw n (first n ω))
    (h1 n (draw n (first n ω))))).2
  have h6 := h3 B hB hF
  simp only [total] at h5 h6
  linarith

/-- The sum of the weights of one kind over the occupied bins of a full partition. -/
theorem kind_sum {n : ℕ} {X : Fin n → ℝ} {B : Bins} {Z : Set ℝ} {α β : ℝ} (hB : FreePartition B)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (hF : ∀ e ∈ B, Full (draw n X) e.1 e.2) (hα : -1 ≤ α) (hβ : β ≤ 0) :
    ∑ e ∈ occ (draw n X) B, kindWeight Z α β (draw n X) e = kindUps X B Z α β := by
  classical
  rw [← kind_card hB hX hi hF hα hβ, Finset.card_filter]
  push_cast
  rw [occ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [kindWeight]
  by_cases hk : HasKind Z α β (draw n X) e
  · simp [hk, hk.occ]
  · simp [hk]

/-- **Up-crossings of one kind**, for all partitions of small excess at once. -/
theorem kind_ae (h : H1Density f) {Z : ℕ → Set ℝ} (hZ : ∀ n, MeasurableSet (Z n))
    {α β σ s e : ℝ} (hα : -1 ≤ α) (hβ : β ≤ 0) (hσ : |σ| ≤ 1) (he : 0 < e)
    (hyp : Mostly f (1/2) fun n X => ∀ B, Excess f X B e →
      σ * kindUps X B (Z n) α β ≤ s * (n:ℝ)^(2/3:ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e' : ℝ, 0 < e' ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, ∀ B, Excess f (first n ω) B e' →
      σ * kindUps (first n ω) B (Z n) α β ≤ (s+ε) * (n:ℝ)^(2/3:ℝ) := by
  have hreg (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X :=
    (sample_regular h n).mono fun _ hX => ⟨hX.1.mem, reg_injective hX.1⟩
  obtain ⟨e', h1, h2⟩ := weight_ae h (φ := fun n w b => σ * kindWeight (Z n) α β w b)
    (fun n w b => by
      have h := kindWeight_mem (Z n) α β w b
      rw [abs_mul, abs_of_nonneg h.1]
      exact (mul_le_mul hσ h.2 h.1 zero_le_one).trans_eq (one_mul 1))
    (fun n a b => isCount_kind (hZ n) α β hσ) he
    ((mostly_ae hyp hreg).transfer le_rfl (Eventually.of_forall fun n X ⟨h3, h4, h5⟩ B hB hF => by
      rw [← Finset.mul_sum, kind_sum hB.1 h4 h5 hF hα hβ]
      exact h3 B hB)) hε
  refine ⟨e', h1, ?_⟩
  filter_upwards [h2, ae_regular h] with ω h2 h3
  filter_upwards [h2, eventually_gt_atTop 0] with n h2 hn B hB
  obtain ⟨h4, h5⟩ := h3 n
  obtain ⟨C, c1, c2, c3, -⟩ := exists_noContact hB.1 fun i => (h4 i).1.le
  have hF := noContact_full c1 (fun i => (h4 i).1.le) c3
  have h6 := h2 C ⟨c1, by rw [histLoss_congr c2]; exact hB.2⟩ hF
  rwa [← Finset.mul_sum, kind_sum c1 h4 h5 hF hα hβ, kindUps_congr h4 c2] at h6

/-- **Theorem 3 (b).** Almost surely the number of up-crossings of all partitions of small excess is
close to its limit. -/
theorem ups_ae (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℝ, 0 < e ∧
    ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, ∀ B, Excess f (first n ω) B e →
      |(ups (first n ω) B univ : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε := by
  set L := countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)
  obtain ⟨e, he, h1⟩ := ups_limit h (half_pos hε) (show (0:ℝ) < 1/2 by norm_num)
  have h1' : Mostly f (1/2) fun n X => ∀ B, Excess f X B e →
      (L-ε/2)*(n:ℝ)^(2/3:ℝ) ≤ ups X B univ ∧ ups X B univ ≤ (L+ε/2)*(n:ℝ)^(2/3:ℝ) :=
    h1.transfer le_rfl ((eventually_gt_atTop 0).mono fun n hn X hX B hB => by
      have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have h2 := abs_le.mp (hX B hB)
      rw [← le_div_iff₀ hR, ← div_le_iff₀ hR]
      constructor <;> linarith [h2.1, h2.2])
  obtain ⟨e₁, p1, q1⟩ := kind_ae h (Z := fun _ => univ) (σ := 1) (s := L+ε/2)
    (fun _ => .univ) (le_refl (-1)) (le_refl 0) (by norm_num) he
    (h1'.transfer le_rfl (Eventually.of_forall fun n X hX B hB => by
      rw [one_mul, kindUps_ups]; exact (hX B hB).2)) (half_pos hε)
  obtain ⟨e₂, p2, q2⟩ := kind_ae h (Z := fun _ => univ) (σ := -1) (s := -(L-ε/2))
    (fun _ => .univ) (le_refl (-1)) (le_refl 0) (by norm_num) he
    (h1'.transfer le_rfl (Eventually.of_forall fun n X hX B hB => by
      rw [kindUps_ups]; linarith [(hX B hB).1])) (half_pos hε)
  refine ⟨min e₁ e₂, lt_min p1 p2, ?_⟩
  filter_upwards [q1, q2] with ω q1 q2
  filter_upwards [q1, q2, eventually_gt_atTop 0] with n q1 q2 hn B hB
  have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h3 := q1 B (hB.mono (min_le_left _ _))
  have h4 := q2 B (hB.mono (min_le_right _ _))
  rw [kindUps_ups] at h3 h4
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hR, div_le_iff₀ hR]
  constructor <;> linarith

end OracleCount.AlmostSure
