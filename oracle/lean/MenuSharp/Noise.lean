module

public import MenuSharp.Blocks
import Mathlib.Tactic

/-! # The coarse walk and the noise

`lin k p x` is the line between the values of p at the coarse points, at the fine place x.
`noise k f x` is the rest of the fine path. `noise_fresh`: the pair of the coarse walk and the noise
has the law of two independent parts. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The line between the coarse values, at the fine place x. -/
def lin (k : ℕ) (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  (1 - ((x%k : ℕ):ℝ)/k) * p (x/k) + ((x%k : ℕ):ℝ)/k * p (x/k+1)

theorem part_mem {k : ℕ} (hk : 0 < k) (x : ℕ) :
    0 ≤ ((x%k : ℕ):ℝ)/k ∧ ((x%k : ℕ):ℝ)/k ≤ 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast (Nat.mod_lt x hk).le

theorem lin_mono {k : ℕ} (hk : 0 < k) (x : ℕ) : Monotone fun p => lin k p x := fun p q h => by
  obtain ⟨h1, h2⟩ := part_mem hk x
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (by linarith))
    (mul_le_mul_of_nonneg_left (h _) h1)

@[fun_prop] theorem lin_measurable (k x : ℕ) : Measurable fun p : ℕ → ℝ => lin k p x := by
  unfold lin; fun_prop

theorem lin_coarse {k : ℕ} (hk : 0 < k) (p : ℕ → ℝ) (c : ℕ) : lin k p (k*c) = p c := by
  simp [lin, Nat.mul_div_cancel_left c hk]

theorem lin_sub (k x : ℕ) (a : ℝ) (p : ℕ → ℝ) : lin k (fun i => a - p i) x = a - lin k p x := by
  unfold lin; ring

/-- The fine path minus the line of the coarse one, in units of a coarse step. -/
def noise (k : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (√k)⁻¹ * MeshExcess.psum f x - lin k (MeshExcess.psum (groupSum k f)) x

theorem fine_eq (k : ℕ) (f : ℕ → ℝ) (x : ℕ) : (√k)⁻¹ * MeshExcess.psum f x =
    lin k (MeshExcess.psum (groupSum k f)) x + noise k f x := by unfold noise; ring

theorem noise_measurable (k : ℕ) : Measurable (noise k) := by
  refine measurable_pi_iff.2 fun x => ?_
  have h (i : ℕ) : Measurable fun f => MeshExcess.psum (groupSum k f) i :=
    (psum_measurable i).comp (groupSum_measurable k)
  have h1 := (psum_measurable x).const_mul (√(k:ℝ))⁻¹
  unfold noise lin
  exact h1.sub (((h _).const_mul _).add ((h _).const_mul _))

theorem noise_coarse {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ) (c : ℕ) : noise k f (k*c) = 0 := by
  rw [noise, lin_coarse hk, psum_group, sub_self]

theorem groupSum_eq (k : ℕ) (f : ℕ → ℝ) (c : ℕ) : groupSum k f c = (√k)⁻¹ * setSum (blk k c) f := by
  rw [groupSum, setSum, blk, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  congr 1
  exact (Finset.sum_range fun r => f (k*c+r)).symm

theorem refresh_sum {k : ℕ} (hk : 0 < k) (f f' : ℕ → ℝ) (c : ℕ) :
    setSum (blk k c) (refresh k f f') = setSum (blk k c) f := by
  have h (l : ℕ) (hl : l ∈ blk k c) : refresh k f f' l =
      f' l + (setSum (blk k c) f - setSum (blk k c) f')/k := by
    rw [refresh, (mem_blk hk).1 hl]
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  unfold setSum at *
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, blk_card, nsmul_eq_mul,
    mul_div_cancel₀ _ hk0]
  ring

theorem refresh_group {k : ℕ} (hk : 0 < k) (f f' : ℕ → ℝ) :
    groupSum k (refresh k f f') = groupSum k f := by
  funext c; rw [groupSum_eq, groupSum_eq, refresh_sum hk]

/-- The noise at a place of the cell c. -/
theorem noise_eq {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ) (c : ℕ) {i : ℕ} (hi : i < k) :
    noise k f (k*c+i) = (√k)⁻¹ * (∑ l ∈ Finset.range i, f (k*c+l) - i/k * setSum (blk k c) f) := by
  have h1 : (k*c+i)/k = c := by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hi, add_zero]
  have h2 : (k*c+i)%k = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have h3 : MeshExcess.psum f (k*c+i) = MeshExcess.psum f (k*c) +
      ∑ l ∈ Finset.range i, f (k*c+l) := Finset.sum_range_add _ _ _
  have h4 : MeshExcess.psum (groupSum k f) (c+1) = MeshExcess.psum (groupSum k f) c +
      groupSum k f c := Finset.sum_range_succ _ _
  rw [noise, lin, h1, h2, h3, h4, groupSum_eq, psum_group]
  ring

theorem refresh_noise {k : ℕ} (hk : 0 < k) (f f' : ℕ → ℝ) :
    noise k (refresh k f f') = noise k f' := by
  funext x
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  rw [← Nat.div_add_mod x k, noise_eq hk _ _ (Nat.mod_lt x hk), noise_eq hk _ _ (Nat.mod_lt x hk),
    refresh_sum hk]
  have h (l : ℕ) (hl : l ∈ Finset.range (x%k)) : refresh k f f' (k*(x/k)+l) = f' (k*(x/k)+l) +
      (setSum (blk k (x/k)) f - setSum (blk k (x/k)) f')/k := by
    have h1 := Finset.mem_range.1 hl
    have h2 := Nat.mod_lt x hk
    rw [refresh, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : l < k), add_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- **The coarse walk and the noise are independent.** -/
theorem noise_fresh {k : ℕ} (hk : 0 < k) {F : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞}
    (hF : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => F q.1 q.2) :
    ∫⁻ f, F (groupSum k f) (noise k f) ∂gaussLaw =
      ∫⁻ f, ∫⁻ g, F g (noise k f) ∂gaussLaw ∂gaussLaw := by
  have hg := groupSum_measurable k
  have hn := noise_measurable k
  have h0 : Measurable fun f => F (groupSum k f) (noise k f) := hF.comp (hg.prodMk hn)
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => F q.1 (noise k q.2) :=
    hF.comp (measurable_fst.prodMk (hn.comp measurable_snd))
  have h2 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => F (groupSum k q.1) (noise k q.2) :=
    hF.comp ((hg.comp measurable_fst).prodMk (hn.comp measurable_snd))
  rw [← (refresh_law hk).lintegral_comp h0]
  simp only [refresh_group hk, refresh_noise hk]
  rw [lintegral_prod _ h2.aemeasurable]
  have h3 : Measurable fun g => ∫⁻ f, F g (noise k f) ∂gaussLaw :=
    Measurable.lintegral_prod_right' (f := fun q : (ℕ → ℝ) × (ℕ → ℝ) => F q.1 (noise k q.2)) h1
  have h4 := lintegral_map (μ := gaussLaw) h3 hg
  rw [gaussLaw_group hk] at h4
  exact h4.symm.trans (lintegral_lintegral_swap h1.aemeasurable)

end OracleCount.MenuSharp
