module

public import PhiFinite.WindowDefs
import Mathlib.Tactic

/-! # The sum of the kinks is bounded

`beta_bound`: 0 ≤ β(S) ≤ 3 for every set S of odd points. On every path the sum of |κ| over the
chain is at most three times the length, by `kink_short` with a threshold above the length. So the
integral in the definition of `beta` hides nothing, see `chain_kink_integrable`. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {S : Set ℕ}

theorem kinks_nonneg (δ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop) :
    0 ≤ kinkSum δ g P Q :=
  Finset.sum_nonneg fun _ _ => by positivity

open scoped Classical in
theorem kinks_mono {g : ℕ → ℝ} {P : Finset ℕ} {Q Q' : ℕ → ℕ → ℕ → Prop}
    (h : ∀ i, ∀ p ∈ P, ∀ j ∈ P, Q i p j → Q' i p j) : kinkSum δ g P Q ≤ kinkSum δ g P Q' := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
  rw [Finset.mem_filter] at hx ⊢
  have h1 := Finset.mem_product.1 (Finset.mem_product.1 hx.1).2
  exact ⟨hx.1, hx.2.1, hx.2.2.1, h _ _ h1.1 _ h1.2 hx.2.2.2⟩

/-- One path. -/
theorem chain_kink_le (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hS : ∀ k ∈ S, Odd k) (M : ℕ)
    (g : ℕ → ℝ) : kinkSum δ g (chain δ e S M g) (fun _ _ _ => True) ≤ 3 * (δ * M) := by
  have hP : ∀ k ∈ chain δ e S M g, k ≤ M := fun _ hk => pts_le hk
  have hlt {i j : ℕ} (hj : j ≤ M) : δ * ((j:ℝ) - i) < δ * M + 1 := by
    have h1 : (j:ℝ) ≤ M := Nat.cast_le.2 hj
    have h2 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have h3 : δ * ((j:ℝ) - i) ≤ δ * M := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    linarith
  have h1 := kink_short (ρ := δ * M + 1) hδ he he1 (wall_site hδ he hS M g) g M
  refine (kinks_mono fun i p hp j hj _ => ⟨hlt (hP p hp), hlt (hP j hj)⟩).trans (h1.trans ?_)
  exact mul_le_mul_of_nonneg_left (shortLen_le hδ.le hP) (by norm_num)

theorem chain_kink_measurable (δ e : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => kinkSum δ g (chain δ e S M g) (fun _ _ _ => True) :=
  of_pts_measurable (F := fun g P => kinkSum δ g P fun _ _ _ => True)
    (finCost_measurable δ e (wall_measurable δ e S M)) M fun P => by
      unfold kinkSum
      exact Finset.measurable_fun_sum _ fun x _ =>
        ((slope_measurable _ _).sub (slope_measurable _ _)).norm.div_const _

theorem chain_kink_integrable (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hS : ∀ k ∈ S, Odd k)
    (M : ℕ) :
    Integrable (fun g => kinkSum δ g (chain δ e S M g) (fun _ _ _ => True)) gaussLaw := by
  refine Integrable.of_bound (chain_kink_measurable δ e S M).aestronglyMeasurable (3 * (δ * M))
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (kinks_nonneg _ _ _ _)]
  exact chain_kink_le hδ he he1 hS M g

theorem beta_bound (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hS : ∀ k ∈ S, Odd k) (M : ℕ) :
    0 ≤ beta δ e S M ∧ beta δ e S M ≤ 3 := by
  have hl : 0 ≤ δ * M := by positivity
  refine ⟨div_nonneg (integral_nonneg fun g => kinks_nonneg _ _ _ _) hl, ?_⟩
  refine div_le_of_le_mul₀ hl (by norm_num) ?_
  have h := integral_mono (chain_kink_integrable hδ he he1 hS M) (integrable_const (3 * (δ * M)))
    fun g => chain_kink_le hδ he he1 hS M g
  simpa using h

end OracleCount.PhiFinite
