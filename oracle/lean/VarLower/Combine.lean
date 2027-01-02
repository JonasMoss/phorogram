module

public import VarLower.Bound
public import VarLower.Window
import Mathlib.Tactic

/-!
# The characteristic function of the number of bins

Resample the windows one after the other. The number of bins then changes by the change of the counts
of the windows, up to `o(√n)` in probability. With `square_le` and `wave_square` the
characteristic function of the number of bins, divided by `√n`, is at most that of the normal law with
the variance `v` times the probability of the windows, in the limit (`char_bound`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ComplexConjugate
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Normal
open OracleCount (Batch draw countIn)
open OracleCount.CLT
open OracleCount.LineCount (LWHP)

variable {f : ℝ → ℝ} {v : ℝ≥0} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {M n : ℕ} {u w : Fin M → ℝ}
  {t δ : ℝ} {X : Fin n → ℝ} {z : Fin n → Fin M → ℝ} {s : Finset (Fin M)}

/-- The first windows. -/
def first (M k : ℕ) : Finset (Fin M) := Finset.univ.filter fun j => (j : ℕ) < k

theorem refill_mem (hd : Pairwise fun i j => Disjoint (cell u w i) (cell u w j)) {x : ℝ}
    {y : Fin M → ℝ} (hy : ∀ j, y j ∈ cell u w j) (j : Fin M) :
    (refill (cell u w) s (x, y) ∈ cell u w j ↔ x ∈ cell u w j) := by
  by_cases h : ∃ i ∈ s, x ∈ cell u w i
  · obtain ⟨i, hi, hx⟩ := h
    rw [refill_in hd hi hx]
    constructor
    · intro h'
      by_contra hne
      have : i ≠ j := fun e => hne (e ▸ hx)
      exact disjoint_left.1 (hd this) (hy i) h'
    · intro h'
      have : i = j := by_contra fun e => disjoint_left.1 (hd e) hx h'
      exact this ▸ hy i
  · push Not at h
    rw [refill_out h]

/-- One more window is resampled. -/
theorem renew_twin (hd : Pairwise fun i j => Disjoint (cell u w i) (cell u w j))
    (hz : ∀ i j, z i j ∈ cell u w j) (k : Fin M) :
    Twin (u k) (w k) (renew (cell u w) (first M k) (X, z)) (renew (cell u w) (first M (k + 1)) (X, z)) := by
  intro i
  by_cases hk : X i ∈ cell u w k
  · exact .inr ⟨(refill_mem hd (hz i) k).2 hk, (refill_mem hd (hz i) k).2 hk⟩
  · left
    unfold renew
    simp only
    by_cases h : ∃ j ∈ first M k, X i ∈ cell u w j
    · obtain ⟨j, hj, hx⟩ := h
      rw [refill_in hd hj hx, refill_in hd (j := j) (by simp [first] at hj ⊢; omega) hx]
    · push Not at h
      rw [refill_out h, refill_out fun j hj hx => ?_]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa [first] using hj : (j : ℕ) < k + 1)) with e | e
      · exact h j (by simpa [first] using e) hx
      · exact hk (Fin.ext e ▸ hx)

theorem renew_count (hd : Pairwise fun i j => Disjoint (cell u w i) (cell u w j))
    (hz : ∀ i j, z i j ∈ cell u w j) {k : Fin M} {S : Set ℝ} (hS : S ⊆ cell u w k) :
    (k ∉ s → countIn S (draw n (renew (cell u w) s (X, z))) = countIn S (draw n X)) ∧
    (k ∈ s → countIn S (draw n (renew (cell u w) s (X, z))) =
      countIn S (draw n (renew (cell u w) Finset.univ (X, z)))) := by
  classical
  constructor <;> intro hk <;> rw [countIn_eq, countIn_eq] <;> congr 1 <;> ext i <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · by_cases hx : X i ∈ cell u w k
    · have : renew (cell u w) s (X, z) i = X i := refill_out fun j hj h' =>
        disjoint_left.1 (hd (show j ≠ k from fun e => hk (e ▸ hj))) h' hx
      rw [this]
    · exact ⟨fun h => absurd ((refill_mem hd (hz i) k).1 (hS h)) hx, fun h => absurd (hS h) hx⟩
  · by_cases hx : X i ∈ cell u w k
    · have e1 : renew (cell u w) s (X, z) i = z i k := refill_in hd hk hx
      have e2 : renew (cell u w) Finset.univ (X, z) i = z i k :=
        refill_in hd (Finset.mem_univ k) hx
      rw [e1, e2]
    · exact ⟨fun h => absurd ((refill_mem hd (hz i) k).1 (hS h)) hx,
        fun h => absurd ((refill_mem hd (hz i) k).1 (hS h)) hx⟩

/-- The two samples `X` and its resampled one, for all windows together. -/
theorem telescope (hw : IsWin win) (h : ∀ j, IsWindow f (u j) (w j)) (hn : 0 < n)
    (hd : Pairwise fun i j => Disjoint (cell u w i) (cell u w j))
    (hz : ∀ i j, z i j ∈ cell u w j) {count : (Fin n → ℝ) → ℝ} {G : Fin M → (Fin n → ℝ) → Prop}
    (hT : ∀ j (Y Y' : Fin n → ℝ), Twin (u j) (w j) Y Y' → G j Y → G j Y' →
      |(count Y - win f n (u j) (w j) (draw n Y)) -
        (count Y' - win f n (u j) (w j) (draw n Y'))| ≤ δ)
    (hG : ∀ k ∈ Finset.range (M + 1), ∀ j, G j (renew (cell u w) (first M k) (X, z))) :
    |(count X - count (renew (cell u w) Finset.univ (X, z))) -
      ∑ j, (win f n (u j) (w j) (draw n X) -
        win f n (u j) (w j) (draw n (renew (cell u w) Finset.univ (X, z))))| ≤ M * δ := by
  set T : ℕ → Fin n → ℝ := fun k => renew (cell u w) (first M k) (X, z) with hTd
  have e0 : T 0 = X := by
    funext i; exact refill_out fun j hj => by simp [first] at hj
  have e1 : T M = renew (cell u w) Finset.univ (X, z) := by
    simp only [hTd]; congr 1; ext j; simp [first]
  have s1 : count X - count (renew (cell u w) Finset.univ (X, z)) =
      ∑ k : Fin M, (count (T k) - count (T (k + 1))) := by
    rw [Fin.sum_univ_eq_sum_range fun k => count (T k) - count (T (k + 1)),
      Finset.sum_range_sub', e0, e1]
  rw [s1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ δ fun k _ => ?_).trans
    (by simp))
  have loc {x x' : Batch} (hh : ∀ S, MeasurableSet S → S ⊆ Ico (u k) (w k) → countIn S x' = countIn S x) :
      win f n (u k) (w k) x' = win f n (u k) (w k) x := field_congr (((h k).facts hw).meas n hn) hh
  have w1 : win f n (u k) (w k) (draw n (T k)) = win f n (u k) (w k) (draw n X) :=
    loc fun S _ hS => (renew_count hd hz hS).1 (by simp [first])
  have w2 : win f n (u k) (w k) (draw n (T (k + 1))) =
      win f n (u k) (w k) (draw n (renew (cell u w) Finset.univ (X, z))) :=
    loc fun S _ hS => (renew_count hd hz hS).2 (by simp [first])
  have h3 := hT k (T k) (T (k + 1)) (renew_twin hd hz k) (hG k (Finset.mem_range.2 (by omega)) k)
    (hG (k + 1) (by simp) k)
  rw [w1, w2] at h3
  convert h3 using 2; ring

theorem exp_close (a b : ℝ) : ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have h1 : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * (a - b : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h1, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem exp_conj (a b : ℝ) : Complex.exp (Complex.I * a) * conj (Complex.exp (Complex.I * b)) =
    Complex.exp (Complex.I * (a - b : ℝ)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1; simp; ring

/-- The wave times the conjugate of the resampled wave: the means cancel. -/
theorem wave_diff (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (u w : Fin M → ℝ) (t : ℝ)
    (x x' : Batch) : wave win f u w t n x * conj (wave win f u w t n x') =
      Complex.exp (Complex.I * (t * (∑ j, (win f n (u j) (w j) x - win f n (u j) (w j) x')) / √n : ℝ)) := by
  rw [wave, wave, map_prod, ← Finset.prod_mul_distrib]
  simp only [factor, exp_conj]
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 3
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The bound for the characteristic function**, from the resampling of one window. -/
theorem char_bound (hf : Density f) (hW : WindowNormal v) (hw : IsWin win)
    (h : ∀ j, IsWindow f (u j) (w j))
    (hd : Pairwise fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j)))
    {count : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hm : ∀ n, AEMeasurable (count n) (samples f n))
    (hT : ∀ j (δ : ℝ), 0 < δ → ∃ G : ∀ n : ℕ, (Fin n → ℝ) → Prop, LWHP f G ∧ ∀ᶠ n : ℕ in atTop,
      ∀ X X' : Fin n → ℝ, Twin (u j) (w j) X X' → G n X → G n X' →
        |(count n X - win f n (u j) (w j) (draw n X)) -
          (count n X' - win f n (u j) (w j) (draw n X'))| ≤ δ * √n)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ‖∫ X, Complex.exp (Complex.I * (t * count n X / √n : ℝ)) ∂samples f n‖ ^ 2 ≤
        decay v f u w Finset.univ t ^ 2 + ε := by
  classical
  have := hf.prob
  have hp (n) := hf.prob_samples n
  have hc (j) : IsProbabilityMeasure (ProbabilityTheory.cond (law f) (cell u w j)) :=
    cond_isProbabilityMeasure (window_mass hf (h j))
  have hq : IsProbabilityMeasure (fresh (law f) (cell u w)) := by unfold fresh; infer_instance
  set δ := ε / (4 * (M + 1) * (|t| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  choose G hG hGn using fun j => hT j δ hδ0
  -- the probability of a bad sample
  have hB : LWHP f fun n X => ∀ j ∈ Finset.univ, G j n X := LWHP.ball _ fun j _ => hG j
  have hB' := hB.eventually_lt_const (ENNReal.ofReal_pos.2 (show 0 < ε / (8 * (M + 1)) by positivity))
  filter_upwards [wave_square hf hW hw h hd t (show 0 < ε / 4 by positivity), hB',
    eventually_gt_atTop 0, eventually_all.2 hGn] with n hwv hB' hn hGn
  have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set ν := Measure.pi fun _ : Fin n => fresh (law f) (cell u w) with hν
  set μ := samples f n with hμ
  have hR (s : Finset (Fin M)) : MeasurePreserving (renew (cell u w) s) (μ.prod ν) μ :=
    sample_preserving (refill_law (fun j => measurableSet_Ico) hd fun j => window_mass hf (h j)) n
  have hzae : ∀ᵐ z ∂ν, ∀ i j, z i j ∈ cell u w j := by
    refine ae_all_iff.2 fun i => ?_
    have h1 : ∀ᵐ y ∂fresh (law f) (cell u w), ∀ j, y j ∈ cell u w j := ae_all_iff.2 fun j => by
      have h2 : ∀ᵐ x ∂ProbabilityTheory.cond (law f) (cell u w j), x ∈ cell u w j :=
        ae_cond_mem measurableSet_Ico
      exact (measurePreserving_eval (fun j => ProbabilityTheory.cond (law f) (cell u w j))
        j).quasiMeasurePreserving.ae h2
    exact (measurePreserving_eval (fun _ : Fin n => fresh (law f) (cell u w)) i
      ).quasiMeasurePreserving.ae h1
  set e : (Fin n → ℝ) → ℂ := fun X => Complex.exp (Complex.I * (t * count n X / √n : ℝ)) with he
  have hem : AEStronglyMeasurable e μ := by
    have h1 : AEMeasurable (fun X => (t * count n X / √n : ℝ)) μ := ((hm n).const_mul t).div_const _
    exact (Complex.measurable_exp.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable h1).const_mul Complex.I)).aestronglyMeasurable
  have heb (X) : ‖e X‖ = 1 := by rw [he]; simp only; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h1 := square_le (hR Finset.univ) (fun X => hzae.mono fun z hz z' => funext fun i => ?_) hem
    fun X => (heb X).le
  swap
  · -- a second resampling makes the first one void
    unfold renew
    simp only
    by_cases hx : ∃ j, X i ∈ cell u w j
    · obtain ⟨j, hj⟩ := hx
      rw [refill_in hd (Finset.mem_univ j) hj, refill_in hd (Finset.mem_univ j) (hz i j),
        refill_in hd (Finset.mem_univ j) hj]
    · push Not at hx
      simp only [refill_out fun j _ => hx j]
  refine h1.trans ?_
  -- the bad event
  set Bad : Set ((Fin n → ℝ) × (Fin n → Fin M → ℝ)) :=
    ⋃ k ∈ Finset.range (M + 1), renew (cell u w) (first M k) ⁻¹' {X | ¬ ∀ j ∈ Finset.univ, G j n X}
    with hBad
  have hBadm : (μ.prod ν).real Bad ≤ ε / 8 := by
    have k1 : (μ.prod ν) Bad ≤ ∑ _k ∈ Finset.range (M + 1), ENNReal.ofReal (ε / (8 * (M + 1))) := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      refine le_trans ?_ hB'.le
      change _ ≤ μ _
      exact (hR (first M k)).measure_preimage_le _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at k1
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top k1).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    push_cast
    exact le_of_eq (by field_simp)
  set B := toMeasurable (μ.prod ν) Bad with hBd
  have hBr : (μ.prod ν).real B ≤ ε / 8 := by
    rwa [measureReal_def, hBd, measure_toMeasurable, ← measureReal_def]
  have hBms : MeasurableSet B := measurableSet_toMeasurable _ _
  -- the two integrands are close
  set a : (Fin n → ℝ) × (Fin n → Fin M → ℝ) → ℂ := fun p => e p.1 * conj (e (renew (cell u w) Finset.univ p))
  set b : (Fin n → ℝ) × (Fin n → Fin M → ℝ) → ℂ := fun p => wave win f u w t n (draw n p.1) *
          conj (wave win f u w t n (draw n (renew (cell u w) Finset.univ p)))
  have hTm : Measurable fun X : Fin n → ℝ => wave win f u w t n (draw n X) :=
    (wave_meas hw h t hn).comp (OracleCount.measurable_draw n)
  have hTb (x) : ‖wave win f u w t n x‖ = 1 := norm_prod_factor _ _ _ _
  have am : AEStronglyMeasurable a (μ.prod ν) := hem.comp_fst.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable (hem.comp_measurePreserving (hR _)))
  have bm : AEStronglyMeasurable b (μ.prod ν) := ((hTm.comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp (hTm.comp (hR _).measurable))).aestronglyMeasurable
  have ab (p) : ‖a p‖ = 1 := by simp only [a, norm_mul, RCLike.norm_conj, heb, mul_one]
  have bb (p) : ‖b p‖ = 1 := by simp only [b, norm_mul, RCLike.norm_conj, hTb, mul_one]
  have ia : Integrable a (μ.prod ν) := .of_bound am 1 (.of_forall fun p => (ab p).le)
  have ib : Integrable b (μ.prod ν) := .of_bound bm 1 (.of_forall fun p => (bb p).le)
  have hz2 : ∀ᵐ p ∂μ.prod ν, ∀ i j, p.2 i j ∈ cell u w j :=
    Measure.quasiMeasurePreserving_snd.ae hzae
  have close : ∀ᵐ p ∂μ.prod ν, ‖a p - b p‖ ≤ ε / 4 + B.indicator (fun _ => (2 : ℝ)) p := by
    filter_upwards [hz2] with p hz
    by_cases hpB : p ∈ B
    · rw [indicator_of_mem hpB]
      linarith [norm_sub_le (a p) (b p), ab p, bb p]
    rw [indicator_of_notMem hpB, add_zero]
    have hpB' : p ∉ Bad := fun k => hpB (subset_toMeasurable _ _ k)
    obtain ⟨X, z⟩ := p
    have hg : ∀ k ∈ Finset.range (M + 1), ∀ j, G j n (renew (cell u w) (first M k) (X, z)) := by
      intro k hk j
      by_contra hc
      exact hpB' (mem_biUnion hk fun k' => hc (k' j (Finset.mem_univ j)))
    have k1 := telescope (δ := δ * √n) hw h hn hd hz (G := fun j => G j n) hGn hg
    have k2 : a (X, z) = Complex.exp (Complex.I * (t * count n X / √n -
        t * count n (renew (cell u w) Finset.univ (X, z)) / √n : ℝ)) := exp_conj _ _
    have k3 : b (X, z) = _ := wave_diff win f u w t _ _
    rw [k2, k3]
    refine (exp_close _ _).trans ?_
    rw [← sub_div, ← mul_sub, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hn',
      div_le_iff₀ hn']
    refine (mul_le_mul_of_nonneg_left k1 (abs_nonneg t)).trans ?_
    have k4 : |t| * (M * δ) ≤ ε / 4 := by
      rw [hδ, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : |t| * M ≤ (M + 1) * (|t| + 1) := by nlinarith [abs_nonneg t, (Nat.cast_nonneg M : (0:ℝ) ≤ M)]
      nlinarith
    calc |t| * (M * (δ * √n)) = |t| * (M * δ) * √n := by ring
      _ ≤ _ := by gcongr
  have ii : Integrable (fun p => ε / 4 + B.indicator (fun _ => (2 : ℝ)) p) (μ.prod ν) :=
    (integrable_const _).add ((integrable_const _).indicator hBms)
  have k5 : ‖∫ p, a p ∂μ.prod ν - ∫ p, b p ∂μ.prod ν‖ ≤ ε / 2 := by
    rw [← integral_sub ia ib]
    refine (norm_integral_le_of_norm_le ii close).trans ?_
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hBms),
      integral_indicator_const _ hBms]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linarith
  have k6 := norm_le_norm_add_norm_sub' (∫ p, a p ∂μ.prod ν) (∫ p, b p ∂μ.prod ν)
  change ‖∫ p, a p ∂μ.prod ν‖ ≤ _
  change ‖∫ p, b p ∂μ.prod ν‖ ≤ _ at hwv
  linarith

end VarLower
