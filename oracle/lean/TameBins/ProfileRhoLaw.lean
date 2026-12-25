module

public import TameBins.ProfileRhoLimit
import Mathlib.Tactic

/-!
# The law of large numbers for `ρ`

`Approx ρ` gives continuity, the bounds, the sum over `k`, and the law in all windows.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Rho
open Real (exp log)
open OracleCount (Bins)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place Frame)

variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {ρ : ℕ → ℝ → ℝ} {g g' : ℝ → ℝ} {k : ℕ}
  {ε M η z r₀ Y α β s lam₀ lam₁ : ℝ} {r₁ : EReal}

theorem total_int (h : Frame f D n M z r₀ r₁ Y)
    (hl : ∀ x ∈ between f n r₀ r₁ α β, ε ≤ strength f n z x) (hg : ContinuousOn g (Icc ε M)) :
    MeasurableSet (between f n r₀ r₁ α β) ∧
      IntegrableOn (fun x => g (strength f n z x) * (n * f x)) (between f n r₀ r₁ α β) := by
  have hf := h.density
  have hm : MeasurableSet (between f n r₀ r₁ α β) := (Exhaust.measurableSet_seg r₀ r₁).inter
    ((Sparse.Prob.place_cont (n := n) (r₀ := r₀) hf).measurable measurableSet_Ioo)
  refine ⟨hm, ?_⟩
  have h1 : MapsTo (strength f n z) (between f n r₀ r₁ α β) (Icc ε M) := fun x hx =>
    ⟨hl x hx, h.small x hx.1⟩
  have h2 : ContinuousOn (strength f n z) (between f n r₀ r₁ α β) := by
    unfold strength
    exact continuousOn_const.mul (((continuous_id.sub continuous_const).continuousOn).mul
      (h.cont.mono fun x hx => hx.1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Integrable.bdd_mul (c := C) ((hf.integrable.const_mul _).integrableOn)
    ((hg.comp h2 h1).aestronglyMeasurable hm) ?_
  exact (ae_restrict_iff' hm).2 (ae_of_all _ fun x hx => hC _ (h1 hx))

theorem total_close (h : Frame f D n M z r₀ r₁ Y)
    (hl : ∀ x ∈ between f n r₀ r₁ α β, ε ≤ strength f n z x) (h0 : 0 ≤ α) (hab : α ≤ β)
    (h1 : β ≤ Y) (hg : ContinuousOn g (Icc ε M)) (hg' : ContinuousOn g' (Icc ε M))
    (hη : ∀ lam ∈ Icc ε M, |g lam - g' lam| ≤ η) :
    |total g f n z r₀ r₁ α β - total g' f n z r₀ r₁ α β| ≤ η * (β - α) := by
  obtain ⟨hm, i1⟩ := total_int h hl hg
  have i2 := (total_int h hl hg').2
  have i3 := (total_int (g := fun _ => 1) h hl continuousOn_const).2
  rw [total, total, ← integral_sub i1 i2, ← total_one h h0 hab h1, total, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i3.const_mul η) ((ae_restrict_iff' hm).2
    (ae_of_all _ fun x hx => ?_))
  have h3 : 0 ≤ (n : ℝ) * f x := mul_nonneg n.cast_nonneg (h.density.nonneg x)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h3, one_mul]
  exact mul_le_mul_of_nonneg_right (hη _ ⟨hl x hx, h.small x hx.1⟩) h3

/-! ## The properties of `ρ` -/

theorem Approx.mem (h : Approx ρ) (k : ℕ) {lam : ℝ} (hl : 0 < lam) :
    0 ≤ ρ k lam ∧ ρ k lam ≤ 1 := by
  have key : ∀ η : ℝ, 0 < η → 0 ≤ ρ k lam + η ∧ ρ k lam ≤ 1 + η := fun η hη => by
    obtain ⟨e, -, h1, -, h2, -⟩ := h lam lam η hl le_rfl hη
    have h1 := h1 k lam ⟨le_rfl, le_rfl⟩
    have h2 := abs_le.1 (h2 k lam ⟨le_rfl, le_rfl⟩)
    constructor <;> linarith
  exact ⟨le_of_forall_pos_le_add fun η hη => (key η hη).1,
    le_of_forall_pos_le_add fun η hη => (key η hη).2⟩

theorem Approx.cont (h : Approx ρ) (k : ℕ) : ContinuousOn (ρ k) (Ioi 0) := by
  intro lam hl
  have hl : 0 < lam := hl
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun δ hδ => ?_)
  obtain ⟨e, h0, -, -, h2, -⟩ := h (lam / 2) (2 * lam) (δ / 4) (half_pos hl) (by linarith)
    (by linarith)
  have hN : Icc (lam / 2) (2 * lam) ∈ 𝓝 lam := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hN, Metric.continuousAt_iff'.1 ((h0 k).continuousAt hN) (δ / 4) (by linarith)]
    with x h3 h4
  have h5 := abs_le.1 (h2 k x h3)
  have h6 := abs_le.1 (h2 k lam (mem_of_mem_nhds hN))
  rw [Real.dist_eq, abs_lt] at h4 ⊢
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h4.1, h4.2]

theorem Approx.partial_sum (h : Approx ρ) (K : ℕ) {lam : ℝ} (hl : 0 < lam) :
    |ρ 0 lam - ∑ k ∈ Finset.range K, ρ (k + 1) lam| ≤ 1 / (K + 1) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hK : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨e, -, -, h1, h2, -⟩ := h lam lam (δ / (K + 1)) hl le_rfl (by positivity)
  have h1 := h1 K lam ⟨le_rfl, le_rfl⟩
  have h2 := fun k => h2 k lam ⟨le_rfl, le_rfl⟩
  have h3 : |∑ k ∈ Finset.range K, e (k + 1) lam - ∑ k ∈ Finset.range K, ρ (k + 1) lam| ≤
      K * (δ / (K + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ => h2 (k + 1)).trans ?_)
    simp
  have h4 : K * (δ / (K + 1)) + δ / (K + 1) = δ := by field_simp
  have h5 := h2 0
  rw [abs_le] at h1 h3 h5 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h5.1, h5.2]

theorem Approx.sum (h : Approx ρ) {lam : ℝ} (hl : 0 < lam) :
    HasSum (fun k => ρ (k + 1) lam) (ρ 0 lam) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => (h.mem (k + 1) hl).1, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun K => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [dist_comm, Real.dist_eq]; exact h.partial_sum K hl

/-- **The law of large numbers for `ρ`.** -/
theorem Approx.law (h : Approx ρ) {z : ℝ} {r₀ : ℕ → ℝ} {r₁ : ℕ → EReal} {Y α β : ℕ → ℝ}
    (hε : 0 < ε) (hM : ε ≤ M) (hw : Window f D ε M z r₀ r₁ Y α β) (k : ℕ) (hη : 0 < η) :
    Tendsto (fun n => Fail D f n fun X P =>
      |(tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P k : ℝ) -
        total (ρ k) f n z (r₀ n) (r₁ n) (α n) (β n)| ≤ η * (β n - α n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun δ hδ => ?_⟩
  have hm : 0 < min (η / 2) (δ / 2) := lt_min (half_pos hη) (half_pos hδ)
  obtain ⟨e, h0, -, -, h2, h3⟩ := h ε M _ hε hM hm
  filter_upwards [h3 k f D z r₀ r₁ Y α β hw, hw.frame, hw.low, hw.start,
    hw.long.eventually_ge_atTop 0, hw.room 0] with n h4 h5 h6 h7 h8 h9
  have h10 := total_close h5 h6 (le_trans (by positivity) h7) (by linarith) (by linarith) (h0 k)
    ((h.cont k).mono fun x hx => hε.trans_le hx.1) (h2 k)
  refine lt_of_le_of_lt ((fail_mono h5.density fun X P h11 => ?_).trans h4)
    ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have h12 : min (η / 2) (δ / 2) * (β n - α n) ≤ η / 2 * (β n - α n) := by
    gcongr; exact min_le_left _ _
  rw [abs_le] at h10 h11 ⊢
  constructor <;> linarith [h10.1, h10.2, h11.1, h11.2]

/-- The law in the examples. -/
theorem Approx.example_law (h : Approx ρ) (hs : 1 < s) (hs' : s < 3 / 2) (h0 : 0 < lam₀)
    (h1 : lam₀ < lam₁) (h2 : lam₁ < M) (k : ℕ) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ M ≤ n * (s - 1) ∧ Fail univ (ex s) n (fun X P =>
      |(tallyAt (ex s) (spot s n M) ⊤ (Ioo (far s M lam₁ n) (far s M lam₀ n)) X P k : ℝ) -
        (far s M lam₀ n - far s M lam₁ n) * avg s lam₀ lam₁ (ρ k)| ≤
          η * (far s M lam₀ n - far s M lam₁ n)) ≤ δ := by
  filter_upwards [eventually_reach hs M, (h.law h0 (h1.trans h2).le
    (window_ex hs hs' h0 h1 h2 le_rfl le_rfl) k hη).eventually (ge_mem_nhds hδ)] with n h3 h4
  rw [total_avg hs h3.1 h0 h1 h2 h3.2] at h4
  exact ⟨h3.1, h3.2, h4⟩

/-- **Positive** (Lemma 11a). -/
theorem Approx.pos (h : Approx ρ) (h' : ManyGoal) {lam : ℝ} (hl : 0 < lam) : 0 < ρ 0 lam := by
  obtain ⟨c, hc, h1⟩ := h' lam (2 * lam) hl (by linarith)
  have hs : (1 : ℝ) < 5 / 4 := by norm_num
  have hs' : (5 / 4 : ℝ) < 3 / 2 := by norm_num
  have hd := density_ex hs
  refine (half_pos hc).trans_le (ge_of_avg (s := 5 / 4) (M := 2 * lam) hl (by linarith)
    ((h.cont 0).mono fun x hx => hl.trans_le hx.1) fun b hb => ?_)
  obtain ⟨n, h2, hn, h3, h4⟩ := ((h1 _ _ _ _ _ _ _ _ (window_ex hs hs' hl hb.1 hb.2 le_rfl
    le_rfl)).and (h.example_law hs hs' hl hb.1 hb.2 0 (half_pos hc)
      (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨X, P, ⟨a1, a2⟩, -⟩ := exists_fit hd (isDomain_univ _) (Q := fun _ => True)
    ((fail_and hd).trans_lt ((add_le_add h2 h4).trans_lt (by norm_num))) (by simp)
  have h5 := (far_bounds hs hn hl hb.1 hb.2).2.1
  rw [tallyAt, ite_eq_left rfl] at a2
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 h5)
  linarith [(abs_le.1 a2).2]

end TameBins.Profile.Rho
