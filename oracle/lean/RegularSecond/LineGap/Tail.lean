module

public import RegularSecond.LineGap.Close
public import RegularSecond.Noise.Frame

/-! # Tails of the increments on the Gaussian side -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {κ : Type*} [Fintype κ]

theorem lin_tail (b : κ → ℝ) {V : ℝ} (hV : 0 < V) (hb : ∑ c, b c ^ 2 ≤ V ^ 2) (s : ℝ) :
    (normalLaw κ).real {w | s * V ≤ |∑ c, b c * w c|} ≤ 2 * exp (1 - s) := by
  have h0 : OpBound (0 : Matrix κ κ ℝ) 0 := ⟨le_rfl, fun w => by simp⟩
  have hv : gVar (0 : Matrix κ κ ℝ) b ≤ V ^ 2 := by
    have e : gVar (0 : Matrix κ κ ℝ) b = ∑ c, b c ^ 2 := by
      simp [gVar, gCov, pow_two]
    rw [e]; exact hb
  have h := gauss_tail (Matrix.isSymm_zero) h0 b (pow_pos hV 2) (by rw [mul_zero]; positivity) hv s
  rw [sqrt_sq hV.le] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  ext w
  simp [gForm]

/-- A combination of the increments, as a linear form. -/
theorem incr_comb (p : κ → ℝ) (β : κ → ℤ) (K : Finset ℤ) (t : ℤ → ℝ) (w : κ → ℝ) :
    ∑ k ∈ K, t k * incr p β k w = ∑ c, √(p c) * ((if β c ∈ K then t (β c) else 0) -
      ∑ c', p c' * (if β c' ∈ K then t (β c') else 0)) * w c := by
  classical
  have e1 (c : κ) : (if β c ∈ K then t (β c) else 0) = ∑ k ∈ K, t k * if β c = k then 1 else 0 := by
    simp [Finset.sum_ite_eq]
  have e2 : ∑ c', p c' * (if β c' ∈ K then t (β c') else 0) = ∑ k ∈ K, t k * binP p β k := by
    simp only [e1, binP, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [e2]
  simp only [e1, incr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem center_sq {p x : κ → ℝ} (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) :
    ∑ c, (√(p c) * (x c - ∑ c', p c' * x c')) ^ 2 ≤ ∑ c, p c * x c ^ 2 := by
  have e (y : ℝ) : ∑ c, (√(p c) * (x c - y)) ^ 2 = (∑ c, p c * x c ^ 2) - 2 * y * (∑ c, p c * x c) +
      y ^ 2 * ∑ c, p c := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, sq_sqrt (hp c)]; ring
  rw [e, h1]
  nlinarith [sq_nonneg (∑ c', p c' * x c')]

theorem comb_tail {p : κ → ℝ} {β : κ → ℤ} (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) (K : Finset ℤ)
    {t : ℤ → ℝ} {τ : ℝ} (hτ : 0 < τ) (ht : ∀ k, |t k| ≤ τ) (s : ℝ) :
    (normalLaw κ).real {w | s * τ ≤ |∑ k ∈ K, t k * incr p β k w|} ≤ 2 * exp (1 - s) := by
  simp only [incr_comb]
  refine lin_tail _ hτ ((center_sq hp h1).trans ?_) s
  calc _ ≤ ∑ c, p c * τ ^ 2 := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hp c)
        split_ifs
        · rw [← sq_abs]; gcongr; exact ht _
        · rw [zero_pow two_ne_zero]; positivity
    _ = τ ^ 2 := by rw [← Finset.sum_mul, h1, one_mul]

theorem incr_tail {p : κ → ℝ} {β : κ → ℤ} (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1) {k : ℤ}
    {τ : ℝ} (hτ : 0 < τ) (hk : binP p β k ≤ τ ^ 2) (s : ℝ) :
    (normalLaw κ).real {w | s * τ ≤ |incr p β k w|} ≤ 2 * exp (1 - s) := by
  have e (w : κ → ℝ) : incr p β k w = ∑ k' ∈ {k}, (1:ℝ) * incr p β k' w := by simp
  simp only [e, incr_comb p β {k} (fun _ => 1)]
  refine lin_tail _ hτ ((center_sq hp h1).trans (le_trans (le_of_eq ?_) hk)) s
  rw [binP]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.mem_singleton]
  split_ifs <;> simp

variable {g g' : ℝ → ℝ} {F : ℝ} {M N : ℕ} {h a : ℝ}

theorem mass_le_width (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hh : 0 < h) (k : ℤ) :
    mass g h a k ≤ F * h := by
  have h12 := norm_setIntegral_le_of_norm_le_const (f := g) (μ := volume) (C := F)
    (s := cell h a k) (volume_cell_ne_top k).lt_top
    fun x _ => by rw [Real.norm_of_nonneg (hg.nonneg x)]; exact hF x
  rw [volume_cell hh] at h12
  exact (le_abs_self _).trans h12

/-- The increments are tame, except with small probability. -/
theorem tame_tail (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hF0 : 0 < F) (hM : 0 < M) (hh : 0 < h)
    (hO : OnMesh M h a) (W : Finset ℤ) {s : ℝ} :
    (normalLaw (Fin M)).real {w | ¬ Tame g M W (√N * (s * √(F * h))) (√N * (s * (F * h))) h a
      (gcum g N M w)} ≤ (W.card + 1) * (2 * exp (1 - s)) := by
  have hp := atomP_nonneg (M := M) hg
  have hp1 := atomP_sum hg hM
  have hFh : 0 < F * h := by positivity
  have hsub : {w | ¬ Tame g M W (√N * (s * √(F * h))) (√N * (s * (F * h))) h a (gcum g N M w)} ⊆
      (⋃ k ∈ W, {w | s * √(F * h) ≤ |incr (atomP g M) (atomB M h a) k w|}) ∪
        {w | s * (F * h) ≤ |∑ k ∈ W, mass g h a k * incr (atomP g M) (atomB M h a) k w|} := by
    intro w hw
    by_contra hc
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le, exists_prop,
      not_and] at hc
    refine hw ⟨fun k hk => ?_, ?_⟩
    · rw [jump_gcum hM hh hO, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      gcongr; exact (hc.1 k hk).le
    · have e : ∑ k ∈ W, mass g h a k * jump M h a (gcum g N M w) k =
          √N * ∑ k ∈ W, mass g h a k * incr (atomP g M) (atomB M h a) k w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [jump_gcum hM hh hO]; ring
      rw [e, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      gcongr; exact hc.2.le
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [add_mul, one_mul]
  refine add_le_add ((measureReal_biUnion_finset_le _ _).trans ?_) ?_
  · refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans (nsmul_eq_mul _ _).le
    refine incr_tail hp hp1 (by positivity) ?_ s
    rw [sq_sqrt hFh.le]
    exact binP_atoms_le hg hF hF0.le hM hh (onMesh_fits hM hh hO) k
  · refine comb_tail hp hp1 W hFh (fun k => ?_) s
    rw [abs_of_nonneg (mass_nonneg hg.nonneg k)]; exact mass_le_width hg hF hh k

end OracleCount.RegularSecond.LineGap
