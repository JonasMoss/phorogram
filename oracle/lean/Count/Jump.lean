module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Left-endpoint sums over a finite set of jumps

The mesh intervals are open on the left and closed on the right. Even when
a jump falls exactly on a mesh point, its tag approaches from strictly below.
The indexing counts simultaneous jumps with multiplicity.
-/

open Filter Topology
@[expose] public section
namespace OracleCount
noncomputable section

def meshTag (n : ℕ) (t : ℝ) : ℕ := ⌈t * n⌉₊ - 1

theorem meshTag_eq {n k : ℕ} {t : ℝ} (hn : 0 < n)
    (h : (k : ℝ) / n < t ∧ t ≤ ((k : ℝ) + 1) / n) : meshTag n t = k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : ⌈t * n⌉₊ ≤ k + 1 :=
    Nat.ceil_le.mpr (by simpa using (le_div_iff₀ hn').mp h.2)
  have hl : ¬ ⌈t * n⌉₊ ≤ k := by
    rw [Nat.ceil_le]
    exact ((div_lt_iff₀ hn').mp h.1).not_ge
  unfold meshTag
  omega

theorem meshTag_spec {n : ℕ} {t : ℝ} (hn : 0 < n) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    meshTag n t < n ∧ (meshTag n t : ℝ) / n < t ∧ t ≤ ((meshTag n t : ℝ) + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := mul_pos ht.1 hn'
  have hc := Nat.ceil_pos.mpr hp
  have hu : ⌈t * n⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left hn'.le ht.2)
  unfold meshTag
  refine ⟨by omega, ?_⟩
  rw [div_lt_iff₀ hn', le_div_iff₀ hn', Nat.cast_sub hc, Nat.cast_one]
  constructor
  · linarith [Nat.ceil_lt_add_one hp.le]
  · linarith [Nat.le_ceil (t * n)]

theorem tendsto_meshTag (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (meshTag n t : ℝ) / n) atTop (𝓝[<] t) := by
  have hu : ∀ᶠ n : ℕ in atTop, (meshTag n t : ℝ) / n < t := by
    filter_upwards [eventually_gt_atTop 0] with n hn using (meshTag_spec hn ht).2.1
  have hl : Tendsto (fun n : ℕ => t - 1 / n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hu⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (hu.mono fun _ h => h.le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sub_le_iff_le_add, ← add_div]
  exact (meshTag_spec hn ht).2.2

variable {ι : Type*} [Fintype ι]

def meshCounts (τ : ι → ℝ) (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (k : ℝ) / n < τ i ∧ τ i ≤ ((k : ℝ) + 1) / n).card

theorem mesh_jump_sum (τ : ι → ℝ) (H : ℝ → ℝ) (hτ : ∀ i, τ i ∈ Set.Ioc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range n, H ((k : ℝ) / n) * (meshCounts τ n k : ℝ) =
      ∑ i, H ((meshTag n (τ i) : ℝ) / n) := by
  simp only [meshCounts, ← Finset.sum_boole, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hk, hmem⟩ := meshTag_spec hn (hτ i)
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hk)]
  · rw [ite_eq_left hmem, mul_one]
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (meshTag_eq hn h).symm), mul_zero]

theorem tendsto_jump_sum (τ : ι → ℝ) (H Hpre : ℝ → ℝ)
    (hτ : ∀ i, τ i ∈ Set.Ioc (0 : ℝ) 1)
    (hH : ∀ i, Tendsto H (𝓝[<] (τ i)) (𝓝 (Hpre (τ i)))) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, H ((k : ℝ) / n) * (meshCounts τ n k : ℝ))
      atTop (𝓝 (∑ i, Hpre (τ i))) := by
  have heq : (fun n : ℕ => ∑ k ∈ Finset.range n, H ((k : ℝ) / n) * (meshCounts τ n k : ℝ))
      =ᶠ[atTop] fun n : ℕ => ∑ i, H ((meshTag n (τ i) : ℝ) / n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn using mesh_jump_sum τ H hτ hn
  apply (tendsto_congr' heq).mpr
  exact tendsto_finsetSum _ fun i _ => (hH i).comp (tendsto_meshTag _ (hτ i))

end
end OracleCount
