module
public import GridCounts.StableCellBudget
public import GridCounts.StableCellSelect
import Mathlib.Tactic

/-! # Exceptional time cells visited by nearly optimal routes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A cell may be marked from its own increment path or from the path
on a translated interval. Choose the translation and test before
seeing the sample. No independence from the route is needed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem cell_height {R D : ℝ} {J : ℕ} (hR : 1 ≤ R) (hD : 0 < D)
    (h : D*2^(2*J) ≤ 1) :
    ∃ n : ℕ, R < D*2^n ∧ D*2^n ≤ 2*R ∧ 2*J ≤ n := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (R/D) (by norm_num : (1:ℝ) < 2)
  have hex : ∃ n : ℕ, R < D*2^n := ⟨k,(div_lt_iff₀' hD).mp hk⟩
  let n := Nat.find hex
  have hn : R < D*2^n := Nat.find_spec hex
  have hj : 2*J < n := by
    by_contra! h'
    exact hn.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h') hD.le).trans (h.trans hR))
  refine ⟨n,hn,?_,hj.le⟩
  have h' := not_lt.mp (Nat.find_min hex (show n-1 < n by omega))
  rw [show (2:ℝ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  linarith only [h']

theorem stable_cell_select {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      (k:ℝ)*u ≤ R → ∀ D : ℝ, 0 < D → ∀ J : ℕ, D*2^(2*J) ≤ 1 →
        ∀ a : ℝ, ∀ Q : ℕ → Set (ℝ → ℝ), cellSmall a D J Q →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
            ∀ I ⊆ occupiedCells D x j, (∀ i ∈ I, p ∈ cellEvent a D Q i) →
              (I.card:ℝ) ≤ K/(2^J*√D) := by
  obtain ⟨K,hK,h⟩ := stable_cells hR (half_pos hq)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < q/4 by positivity)
    (by norm_num : (1:ℝ)/8 < 1)
  refine ⟨K+m,by positivity,?_⟩
  filter_upwards [h] with u h k hk hl hr D hD J hJ a Q he
  obtain ⟨n,hn,hn',hj⟩ := cell_height hR hD hJ
  have hD' : D ≤ 1 := (le_mul_of_one_le_right hD.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hJ
  obtain ⟨E,hE,he'⟩ := h k hk hl hr D hD hD' n J hn' hj
  obtain ⟨F,hF,hf⟩ := he.select hD n m
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans (by linarith only [hE,hF,hm]),?_⟩
  intro p hp x j hx I hI hq'
  have hsub : I ⊆ range (2^n) := by
    intro i hi
    have hL : u*(k:ℝ) < D*2^n := by rw [mul_comm]; exact hr.trans_lt hn
    exact mem_range.mpr ((Nat.div_eq_zero_iff_lt (by positivity : 0 < 2^n)).mp
      (hx.1.occupied_root hD hL i (hI hi)))
  have h₁ := he' p (fun e => hp (Or.inl e)) hx I hI
  have h₂ := (Nat.cast_le (α := ℝ)).mpr (hf p (fun e => hp (Or.inr e)) I hsub hq')
  push_cast at h₂
  have h₃ : (2:ℝ)^J*√D ≤ 1 := by
    rw [Nat.mul_comm 2 J,pow_mul] at hJ
    rw [mul_comm,← sqrt_sq (by positivity : 0 ≤ (2:ℝ)^J),← sqrt_mul hD.le]
    exact sqrt_le_one.mpr hJ
  rw [add_div]
  linarith only [h₁,h₂,le_div_self (Nat.cast_nonneg (α := ℝ) m) (by positivity) h₃,
    Nat.cast_nonneg (α := ℝ) I.card]

end OracleCount.GridCone
