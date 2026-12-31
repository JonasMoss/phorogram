module
public import GridCounts.StableCellCount
import Mathlib.Tactic

/-! # The cost of subtrees of occupied cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count the first 2J levels by the size of the chosen subset of leaves.
From level 2J on, bound all occupied ancestors together by a random
variable with mean of order 1/(2^J √D), uniformly over near optimizers.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {R C D q : ℝ} {J h : ℕ}

/-- At a single scale the truncated width controls the number of occupied
cells. At scales larger than one, use the total length instead. -/
theorem stable_cell_mean (hR : 1 ≤ R) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ T : ℝ, 0 < T → T ≤ 2*R →
        ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧ (∫ p, V p ∂lineLaw) ≤ C/√T ∧
          ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
            turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
            ((occupiedCells T x j).card:ℝ) ≤ V p := by
  obtain ⟨C,hC,hw⟩ := stable_variation_width R hR
  have hR' : 0 < R := by linarith
  refine ⟨2*√(2*R)+2*(C+R),by positivity,?_⟩
  filter_upwards [hw] with u hw k hk hl hr T hT htr
  have hw' : ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧
      (∫ p, V p ∂lineLaw) ≤ (C+R)*√T ∧ ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
          (∑ i ∈ range j, min T (x (i+1)-x i)) ≤ V p := by
    rcases le_total T 1 with ht|ht
    · obtain ⟨V,hi,he,ha⟩ := hw k hk hl hr T hT ht
      exact ⟨V,hi,he.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hR'.le) (sqrt_nonneg _)),ha⟩
    refine ⟨fun _ => R,integrable_const _,?_,ae_of_all _ fun p => ⟨hR'.le,?_⟩⟩
    · rw [integral_const,probReal_univ,one_smul]
      exact (le_add_of_nonneg_left hC.le).trans
        (le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr ht))
    intro x j hx
    refine (sum_le_sum fun i (_ : i ∈ range j) => min_le_right T (x (i+1)-x i)).trans ?_
    rw [sum_range_sub x,hx.1.right,hx.1.left,sub_zero,mul_comm]
    exact hr
  obtain ⟨V,hi,he,ha⟩ := hw'
  refine ⟨fun p => 2 + (2/T)*V p,(integrable_const _).add (hi.const_mul _),?_,?_⟩
  · rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_
    rw [le_div_iff₀ (by positivity),add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt htr) (by norm_num)) (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, ← sq,sq_sqrt hT.le]
    field_simp
  filter_upwards [ha] with p hp
  refine ⟨add_nonneg (by norm_num) (mul_nonneg (by positivity) hp.1),?_⟩
  intro x j hx
  exact (hx.1.occupied_le hT).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hp.2 hx) (by positivity)))

private theorem cell_geom (hD : 0 < D) (hC : 0 < C) (hJ : 2*J ≤ h) :
    (∑ v ∈ Ico (2*J) (h+1), C/√(D*2^v)) ≤ (4*C)/(2^J*√D) := by
  let g (v : ℕ) := C/√(D*2^v)
  have hs (v : ℕ) : g v ≤ -4*g (v+1) - -4*g v := by
    have ht : 1/√2 ≤ (3/4:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [show (4/3:ℝ) ≤ √2 from le_sqrt_of_sq_le (by norm_num)]
    have he : g (v+1) = g v * (1/√2) := by
      unfold g
      rw [pow_succ,← mul_assoc,sqrt_mul (by positivity)]
      ring
    have hv : 0 ≤ g v := by unfold g; positivity
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left ht hv]
  refine (sum_le_sum (fun v _ => hs v)).trans ?_
  rw [sum_Ico_sub (fun v => -4*g v) (by omega : 2*J ≤ h+1)]
  have hp : 0 ≤ g (h+1) := by unfold g; positivity
  have he : g (2*J) = C/(2^J*√D) := by
    unfold g
    rw [Nat.mul_comm 2 J,pow_mul,sqrt_mul hD.le,sqrt_sq (by positivity),mul_comm (√D)]
  rw [he, mul_div_assoc]
  linarith only [hp]

private theorem nodes_subset_le {S : Set ℝ} {L : ℝ} {x : ℕ → ℝ} {j : ℕ}
    (hx : Route S 0 L x j) (hD : 0 < D) (hJ : 2*J ≤ h) {I : Finset ℕ}
    (hI : I ⊆ occupiedCells D x j) :
    (nodes h I:ℝ) ≤ (2*J:ℝ)*I.card +
      ∑ v ∈ Ico (2*J) (h+1), ((occupiedCells (D*2^v) x j).card:ℝ) := by
  rw [nodes,Nat.cast_sum,← sum_range_add_sum_Ico _ (show 2*J ≤ h+1 by omega)]
  refine add_le_add ?_ (sum_le_sum fun v _ => ?_)
  · refine (sum_le_sum fun v (_ : v ∈ range (2*J)) =>
      Nat.cast_le.mpr (card_image_le (s := I) (f := fun l => l / 2^v))).trans_eq ?_
    simp
  rw [← hx.occupied_level hD v]
  exact Nat.cast_le.mpr (card_le_card (image_subset_image hI))

/-- A single exceptional event, independent of route and subset, suffices
for a fixed mesh, cell size and pair of tree depths. -/
theorem stable_cells (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ h J : ℕ, D*2^h ≤ 2*R → 2*J ≤ h →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
            turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
            ∀ I ⊆ occupiedCells D x j,
              (nodes h I:ℝ) ≤ (2*J:ℝ)*I.card + K/(2^J*√D) := by
  obtain ⟨C,hC,hw⟩ := stable_cell_mean hR
  refine ⟨4*C/q,by positivity,?_⟩
  filter_upwards [hw] with u hw k hk hl hr D hD _ h J hh hJ
  let A := Ico (2*J) (h+1)
  have hv (v : ℕ) (hv : v ∈ A) : D*2^v ≤ 2*R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.lt_succ_iff.mp (mem_Ico.mp hv).2)) hD.le).trans hh
  choose! U hi he ha using fun v hv' => hw k hk hl hr (D*2^v) (by positivity) (hv v hv')
  let V (p : Path × Path) := ∑ v ∈ A, U v p
  let B := (4*C/q)/(2^J*√D)
  have hB : 0 < B := by unfold B; positivity
  have hV : Integrable V lineLaw := integrable_finsetSum _ hi
  have hm : (∫ p, V p ∂lineLaw) ≤ B*q := by
    unfold V
    rw [integral_finsetSum _ hi]
    refine (sum_le_sum he).trans ((cell_geom hD hC hJ).trans_eq ?_)
    unfold B
    field_simp
  have hall := ae_all_iff.mpr fun v => ae_all_iff.mpr fun hv' => ha v hv'
  have ht : lineLaw.real {p | B ≤ V p} ≤ q := by
    refine le_of_mul_le_mul_left
      ((mul_meas_ge_le_integral_of_nonneg ?_ hV B).trans hm) hB
    exact hall.mono fun p hp => sum_nonneg fun v hv' => (hp v hv').1
  let Z := {p | ¬ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
    turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
      ∀ I ⊆ occupiedCells D x j, (nodes h I:ℝ) ≤ (2*J:ℝ)*I.card + V p}
  have hn : lineLaw.real Z = 0 := by
    have hZ : lineLaw Z = 0 := by
      refine ae_iff.mp (hall.mono fun p hp x j hx I hI => ?_)
      exact (nodes_subset_le hx.1 hD hJ hI).trans (add_le_add le_rfl
        (sum_le_sum fun v hv' => (hp v hv').2 hx))
    rw [measureReal_def,hZ,ENNReal.toReal_zero]
  refine ⟨{p | B ≤ V p} ∪ Z,(measureReal_union_le _ _).trans (by rw [hn,add_zero]; exact ht),?_⟩
  intro p hp x j hx I hI
  have hp' : p ∉ Z := fun hz => hp (Or.inr hz)
  have hpV : V p < B := not_le.mp fun he => hp (Or.inl he)
  exact ((not_not.mp hp') hx I hI).trans (add_le_add le_rfl hpV.le)

end OracleCount.GridCone
