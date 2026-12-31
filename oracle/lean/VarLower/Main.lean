module

public import VarLower.Combine
public import VarLower.Windows
public import TameBins.NormalAudit
import Mathlib.Tactic

/-!
# A lower bound for the variance of the number of bins, for every density

`var_lower`: the variance of the least and of the greatest number of bins of the best histograms is at
least `(v - o(1)) P(slopeSet f) n`, for every density `f` on the line. `slopeSet f` is the set of the
points with `f' ≠ 0` near which `f` has two continuous derivatives. The number `v` is the one of the
normal limit. Nothing is assumed about `f` elsewhere.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Normal
open OracleCount (Batch draw)
open OracleCount.CLT
open OracleCount.LineCount (LWHP)

variable {f : ℝ → ℝ} {v : ℝ≥0} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {M n : ℕ} {u w : Fin M → ℝ}

theorem exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  have h3 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, sq_nonneg (x ^ 2)]

/-- **A small characteristic function means a large variance.** -/
theorem var_of_char {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (t : ℝ) :
    1 - t ^ 2 * Var[Y; μ] / 2 ≤ ‖∫ x, Complex.exp (Complex.I * (t * Y x : ℝ)) ∂μ‖ := by
  set c := ∫ x, Y x ∂μ with hc
  have i1 : MemLp (fun x => Y x - c) 2 μ := hY.sub (memLp_const c)
  have e1 : (∫ x, Complex.exp (Complex.I * (t * Y x : ℝ)) ∂μ) * Complex.exp (Complex.I * (-(t * c) : ℝ)) =
      ∫ x, Complex.exp (Complex.I * (t * (Y x - c) : ℝ)) ∂μ := by
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have n1 : ‖∫ x, Complex.exp (Complex.I * (t * Y x : ℝ)) ∂μ‖ =
      ‖∫ x, Complex.exp (Complex.I * (t * (Y x - c) : ℝ)) ∂μ‖ := by
    rw [← e1, norm_mul, mul_comm Complex.I ((-(t * c) : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have m1 : AEMeasurable (fun x => t * (Y x - c)) μ :=
    i1.aestronglyMeasurable.aemeasurable.const_mul t
  have i2 : Integrable (fun x => Complex.exp (Complex.I * (t * (Y x - c) : ℝ))) μ := by
    refine Integrable.of_bound (Complex.measurable_exp.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable m1).const_mul Complex.I)).aestronglyMeasurable 1
      (.of_forall fun x => ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have e2 : (∫ x, Complex.exp (Complex.I * (t * (Y x - c) : ℝ)) ∂μ).re =
      ∫ x, Real.cos (t * (Y x - c)) ∂μ := by
    have := integral_re i2
    simp only [RCLike.re_eq_complex_re] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  rw [n1]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [e2]
  have i3 : Integrable (fun x => 1 - t ^ 2 / 2 * (Y x - c) ^ 2) μ :=
    (integrable_const _).sub (i1.integrable_sq.const_mul _)
  have i4 : Integrable (fun x => Real.cos (t * (Y x - c))) μ :=
    Integrable.of_bound (Real.measurable_cos.comp_aemeasurable m1).aestronglyMeasurable 1
      (.of_forall fun x => Real.abs_cos_le_one _)
  calc 1 - t ^ 2 * Var[Y; μ] / 2 = ∫ x, (1 - t ^ 2 / 2 * (Y x - c) ^ 2) ∂μ := by
        rw [integral_sub (integrable_const _) (i1.integrable_sq.const_mul _), integral_const_mul,
          variance_eq_integral hY.aestronglyMeasurable.aemeasurable]
        simp; ring
    _ ≤ _ := integral_mono i3 i4 fun x => by
        have := Real.one_sub_sq_div_two_le_cos (x := t * (Y x - c))
        simp only; nlinarith

/-- **The lower bound from finitely many windows.** -/
theorem var_windows (hf : Density f) (hW : WindowNormal v) (hw : IsWin win)
    (h : ∀ j, IsWindow f (u j) (w j))
    (hd : Pairwise fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j)))
    {count : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hm : ∀ n, MemLp (count n) 2 (samples f n))
    (hT : ∀ j (δ : ℝ), 0 < δ → ∃ G : ∀ n : ℕ, (Fin n → ℝ) → Prop, LWHP f G ∧ ∀ᶠ n : ℕ in atTop,
      ∀ X X' : Fin n → ℝ, Twin (u j) (w j) X X' → G n X → G n X' →
        |(count n X - win f n (u j) (w j) (draw n X)) -
          (count n X' - win f n (u j) (w j) (draw n X'))| ≤ δ * √n)
    {c : ℝ} (hc : c < v * ∑ j, (law f).real (Ico (u j) (w j))) :
    ∀ᶠ n : ℕ in atTop, c * n ≤ Var[count n; samples f n] := by
  have hp (n) := hf.prob_samples n
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact .of_forall fun n => (mul_nonpos_of_nonpos_of_nonneg hc0.le n.cast_nonneg).trans
      (variance_nonneg _ _)
  set p := v * ∑ j, (law f).real (Ico (u j) (w j)) with hpd
  have hp0 : 0 < p := hc0.trans_lt hc
  have hpc : 0 < p - c := sub_pos.2 hc
  set t := √(p - c) / p with ht
  have t2 : t ^ 2 = (p - c) / p ^ 2 := by rw [ht, div_pow, Real.sq_sqrt hpc.le]
  have t0 : 0 < t ^ 2 := by rw [t2]; positivity
  have tp : p ^ 2 * t ^ 2 = p - c := by rw [t2]; field_simp
  filter_upwards [char_bound hf hW hw h hd (fun n => (hm n).aestronglyMeasurable.aemeasurable) hT t
    (show 0 < (p - c) * t ^ 2 / 4 by positivity), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  by_contra! hV
  have hY : MemLp (fun X => count n X / √n) 2 (samples f n) := by
    simpa only [div_eq_inv_mul] using (hm n).const_mul (√(n : ℝ))⁻¹
  have k1 := var_of_char hY t
  have k2 : Var[fun X => count n X / √n; samples f n] = Var[count n; samples f n] / n := by
    have : (fun X => count n X / √n) = fun X => (√(n : ℝ))⁻¹ * count n X := by
      funext X; rw [div_eq_inv_mul]
    rw [this, variance_const_mul, inv_pow, Real.sq_sqrt hn'.le, div_eq_inv_mul]
  have k3 : Var[count n; samples f n] / n < c := by rwa [div_lt_iff₀ hn']
  rw [k2] at k1
  have e1 (X : Fin n → ℝ) : t * (count n X / √n) = t * count n X / √n := by ring
  simp only [e1] at k1
  have e2 : decay v f u w Finset.univ t ^ 2 = Real.exp (-(p * t ^ 2)) := by
    rw [decay, ← Real.exp_natCast_mul, hpd]; congr 1; push_cast; ring
  rw [e2] at hn
  have k4 := exp_neg_le (show 0 ≤ p * t ^ 2 by positivity)
  have k5 : 1 - t ^ 2 * c / 2 ≤ 1 - t ^ 2 * (Var[count n; samples f n] / n) / 2 := by
    have := mul_le_mul_of_nonneg_left k3.le t0.le
    linarith
  have k6 : 0 ≤ 1 - t ^ 2 * c / 2 := by
    have : t ^ 2 * c ≤ 1 := by
      rw [t2, div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
    linarith
  have k7 := pow_le_pow_left₀ k6 (k5.trans k1) 2
  have k8 : (p * t ^ 2) ^ 2 = (p - c) * t ^ 2 := by rw [← tp]; ring
  nlinarith [sq_nonneg (t ^ 2 * c)]

theorem count_memLp (hf : Density f) {T : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (n : ℕ)
    (h1 : AEMeasurable (T n) (samples f n)) (h2 : ∀ᵐ X ∂samples f n, (T n X : ℝ) ≤ n) :
    MemLp (fun X => (T n X : ℝ)) 2 (samples f n) := by
  have := hf.prob_samples n
  exact MemLp.of_bound (measurable_from_nat.comp_aemeasurable h1).aestronglyMeasurable n
    (h2.mono fun X h => by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact h)

theorem room {a c : ℝ} {v : ℝ≥0} (hc : c < v * a) : ∃ ε : ℝ, 0 < ε ∧ c < v * (a - ε) := by
  have hv : (0:ℝ) ≤ v := v.2
  have h1 : 0 < v * a - c := by linarith
  refine ⟨(v * a - c) / (2 * (v + 1)), by positivity, ?_⟩
  have : v * ((v * a - c) / (2 * (v + 1))) ≤ (v * a - c) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [mul_sub]; linarith

/-- **The lower bound**, for the least and the greatest number of bins of every density. -/
theorem lower (hW : WindowNormal v) (hf : Density f) {D : Set ℝ} (hD : IsDomain f D) {c : ℝ}
    (hc : c < v * (law f).real (slopeSet f)) :
    ∀ᶠ n : ℕ in atTop, c * n ≤ Var[fun X => (least f D X : ℝ); samples f n] ∧
      c * n ≤ Var[fun X => (greatest f D X : ℝ); samples f n] := by
  obtain ⟨ε, hε, hcε⟩ := room hc
  obtain ⟨M, u, w, h, hd, hm⟩ := exists_windows hf hε
  have hc' : c < v * ∑ j, (law f).real (Ico (u j) (w j)) :=
    hcε.trans_le (mul_le_mul_of_nonneg_left hm v.2)
  have m1 (n : ℕ) : MemLp (fun X => (least f D X : ℝ)) 2 (samples f n) :=
    count_memLp hf (T := fun n X => least f D X) n (aemeasurable_least hf hD n)
      ((bounded_count hf hD n).mono fun X h => h.1)
  have m2 (n : ℕ) : MemLp (fun X => (greatest f D X : ℝ)) 2 (samples f n) :=
    count_memLp hf (T := fun n X => greatest f D X) n (aemeasurable_greatest hf hD n)
      ((bounded_count hf hD n).mono fun X h => h.2)
  have a1 := var_windows (win := winLo) (count := fun n X => (least f D X : ℝ)) hf hW
    (Or.inl rfl) h hd m1 (fun j δ hδ => by
      obtain ⟨G, h1, h2⟩ := twin_likely hf hD (h j) hδ
      exact ⟨G, h1, h2.mono fun n h X X' a b c => (h X X' a b c).1⟩) hc'
  have a2 := var_windows (win := winHi) (count := fun n X => (greatest f D X : ℝ)) hf hW
    (Or.inr rfl) h hd m2 (fun j δ hδ => by
      obtain ⟨G, h1, h2⟩ := twin_likely hf hD (h j) hδ
      exact ⟨G, h1, h2.mono fun n h X X' a b c => (h X X' a b c).2⟩) hc'
  exact a1.and a2

end VarLower
