module

public import RegularSecond.Variance.Cap
public import RegularSecond.Variance.Floor

/-! # The least loss without any tail assumptions

A deterministic grid of sufficiently small risk controls the error made
by capping the least loss. This needs just the fixed-grid second moment. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Influence
open LineGap LineFormula

variable {n : ℕ} {f : ℝ → ℝ} {F m h a : ℝ} {𝒢 : Set (ℝ × ℝ)}

private theorem fixed (hf : WeakDensity f) (hn : 0 < n) (hh : 0 < h)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hQ : (∫ t, f t ^ 2) ≤ m)
    (hc : risk f n h a ≤ m/n) :
    ∫ X, (loss f h a X - risk f n h a)^2 ∂sampleLaw f n ≤
      (8 * (∫ t, f t ^ 2) + 32) * m / n^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 < m := by linarith
  let Q := ∫ t, f t ^ 2
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hi : 1/h ≤ 2*m := by
    have hb := integral_avg_sq_le (a := a) hh hf.sq
    rw [risk_eq_weak' hf hh hn] at hc
    rw [div_le_iff₀ hh]
    have hb0 := bias_nonneg f h a
    field_simp at hc
    nlinarith [mul_le_mul_of_nonneg_right (hb.trans hQ) hh.le,
      mul_nonneg hb0 (mul_pos hn' hh).le]
  refine (loss_var hf hh hn).2.trans ?_
  change _ ≤ (8*Q+32)*m/n^2
  calc
    _ = 4*Q * (1/h)/n^2 + 8*(1/h)^2/n^3 := by unfold Q; field_simp
    _ ≤ 4*Q * (2*m)/n^2 + 8*(2*m)^2/n^3 := by gcongr
    _ = 8*Q*m/n^2 + 32*m/n^2*(m/n) := by ring
    _ ≤ 8*Q*m/n^2 + 32*m/n^2 :=
      add_le_add le_rfl (mul_le_of_le_one_right (by positivity) ((div_le_one hn').mpr hmn))
    _ = _ := by ring

private theorem truncation {p u x c r : ℝ} (hp : p ≤ x) (hr : r ≤ u) :
    (p-c)^2 ≤ 2*(min p u-c)^2 + 2*(x-r)^2 := by
  rcases le_total p u with h|h
  · rw [min_eq_left h]; nlinarith [sq_nonneg (p-c),sq_nonneg (x-r)]
  rw [min_eq_right h]
  have hu : (p-u)^2 ≤ (x-r)^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr h) _ 2
    linarith
  nlinarith only [hu,sq_nonneg ((p-u)-(u-c))]

private theorem uncap_aux {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {p x : α → ℝ} {u r : ℝ} (hp : ∀ y, p y ≤ x y)
    (hr : r ≤ u) (hme : AEMeasurable p μ)
    (ht : MemLp (fun y => min (p y) u) 2 μ) (hi : Integrable (fun y => (x y-r)^2) μ) :
    Var[p; μ] ≤ 2 * Var[fun y => min (p y) u; μ] + 2 * ∫ y, (x y-r)^2 ∂μ := by
  let T := fun y => min (p y) u
  let c := ∫ y, T y ∂μ
  have hu : Integrable (fun y => (T y-c)^2) μ := (ht.sub (memLp_const c)).integrable_sq
  have hz := (hu.const_mul (2:ℝ)).add (hi.const_mul (2:ℝ))
  rw [← variance_sub_const hme.aestronglyMeasurable c]
  refine (variance_le_expectation_sq (hme.aestronglyMeasurable.sub aestronglyMeasurable_const)).trans ?_
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hz
    (ae_of_all _ fun y => truncation (hp y) hr)) ?_
  rw [integral_add' (hu.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    variance_eq_integral ht.aemeasurable]

private theorem uncap (hf : WeakDensity f) (hn : 0 < n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hQ : (∫ t, f t ^ 2) ≤ m)
    (hme : AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n))
    (G : ℝ × ℝ) (hh : 0 < G.1) (hg : G ∈ 𝒢) (hc : risk f n G.1 G.2 ≤ m/n) :
    Var[bestLoss 𝒢 f; sampleLaw f n] ≤ 2 * Var[capped 𝒢 f m; sampleLaw f n] +
      2 * ((8 * (∫ t, f t ^ 2) + 32) * m / n^2) := by
  have := hf.isProbability_sample n
  have ht := capped_memLp hf (m := m) (zero_le_one.trans hm) hme
  exact (uncap_aux (p := bestLoss 𝒢 f) (x := loss f G.1 G.2) (u := m/n) (r := risk f n G.1 G.2) (fun X => bestLoss_le f X hg)
    hc hme ht (loss_var (a := G.2) hf hh hn).1).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (fixed (a := G.2) hf hn hh hm hmn hQ hc) (by norm_num)))

/-- A finite-sample variance bound uniform in the search family. The
positive quantity m/n is a risk budget for just one deterministic grid. -/
theorem budget (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 < F) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ C > (0:ℝ), ∀ {n : ℕ} {x m : ℝ}, Big K x n (log n) m →
      ∀ 𝒢 : Set (ℝ × ℝ), (∀ G ∈ 𝒢, 0 < G.1) →
      AEMeasurable (fun X : Fin n → ℝ => bestLoss 𝒢 f X) (sampleLaw f n) →
      (∃ G ∈ 𝒢, risk f n G.1 G.2 ≤ m/n) →
      Var[bestLoss 𝒢 f; sampleLaw f n] ≤ C * m / n^2 := by
  obtain ⟨K,hK,he⟩ := excluded hf hF hF0
  let Q := ∫ x, f x ^ 2
  have hQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hK0 : 1 ≤ K := by linarith
  have hK' : 0 ≤ K := by linarith
  refine ⟨max K Q,hK0.trans (le_max_left _ _),
    2 * (64*F + 1028 + K*16*(2+2*F)^2) + 2*(8*Q+32),by positivity,
    fun {n x m} hb G hp hme h => ?_⟩
  obtain ⟨g,hg,hc⟩ := h
  have hm : 1 ≤ m := hb.x1.trans hb.m1
  have hmn : m ≤ n := by
    rw [hb.pow]; exact hb.high.trans (pow_le_pow_right₀ hb.x1 (by norm_num))
  have hq : Q ≤ m := (le_max_right _ _).trans (hb.large.trans hb.m1)
  have hn : 0 < n := by exact_mod_cast hb.n0
  have hb' : Big K x n (log n) m :=
    ⟨hK0,(le_max_left _ _).trans hb.large,hb.pow,hb.log1,
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hb.log1])).trans hb.log,
      hb.low,hb.high⟩
  obtain ⟨A,ha,hA,hl⟩ := he hb'
  have hu := cap_var hf hF hF0.le hn hm hmn ⟨_,hg⟩ hp hme hK' hA ha hl
  refine (uncap hf hn hm hmn hq hme g (hp _ hg) hg hc).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans_eq
    (by unfold Q; ring)

end OracleCount.RegularSecond.Influence
