module
public import RegularSecond.AIC.Cost

/-! # Expected cost from tilted score bounds
See oracle/notes/regular-ranking.md section 15.3. The comparator count may depend on the sample. No distributional limit
for the optimizing index or its loss is assumed. -/
open Filter MeasureTheory Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

abbrev Contrast := ∀ {n : ℕ}, ℕ → (Fin n → ℝ) → ℝ

variable {f : ℝ → ℝ} {S L : Contrast} {R G : ℕ → ℝ} {σ : ℝ}

/-- Upper bound on the expected improvement from tilting the score.
The same benchmark works against every count on each sample. -/
def TiltBound (f : ℝ → ℝ) (S L : Contrast) (R G : ℕ → ℝ) (σ : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ η : ℝ, 0 < η →
    ∀ᶠ n : ℕ in atTop, ∃ D : (Fin n → ℝ) → ℝ, Integrable D (sampleLaw f n) ∧
      (∀ᵐ X ∂sampleLaw f n, ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m →
        S k X - S m X + t * (L m X - R n) ≤ D X) ∧
      (∫ X, D X ∂sampleLaw f n) ≤ (√(σ^2 + 2*t + t^2) - σ + η) * G n

private theorem linearize (hs : 1 ≤ σ) (t : ℝ) :
    √(σ^2 + 2*t + t^2) - σ ≤ t/σ + t^2/(2*σ) := by
  have h := sq_sqrt (show 0 ≤ σ^2 + 2*t + t^2 by nlinarith [sq_nonneg (1+t), mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hs])
  have : 0 < σ := by linarith
  field_simp
  nlinarith [sq_nonneg (√(σ^2 + 2*t + t^2) - σ)]

theorem secant_cost (hf : ∀ n, IsProbabilityMeasure (sampleLaw f n))
    (hs' : 1 ≤ σ) (hg : ∀ᶠ n in atTop, 0 < G n)
    (hb : TiltBound f S L R G σ) (pick : ∀ n, (Fin n → ℝ) → ℕ)
    (hw : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, Wins S X (pick n X))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun X => L (pick n X) X) (sampleLaw f n)) :
    (∀ᶠ n in atTop, Integrable (fun X => L (pick n X) X) (sampleLaw f n)) ∧
    Tendsto (fun n => ((∫ X, L (pick n X) X ∂sampleLaw f n) - R n) / G n)
      atTop (𝓝 (1/σ)) := by
  have hs : 0 < σ := by linarith
  obtain ⟨δ, hd, h⟩ := hb
  suffices step : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Integrable (fun X => L (pick n X) X) (sampleLaw f n) ∧
      |((∫ X, L (pick n X) X ∂sampleLaw f n) - R n) / G n - 1/σ| < ε by
    exact ⟨(step 1 one_pos).mono fun _ hn => hn.1, Metric.tendsto_nhds.mpr
      fun ε he => (step ε he).mono fun _ hn => by rw [Real.dist_eq]; exact hn.2⟩
  intro ε he
  let t := min (δ/2) (ε*σ)
  have ht : 0 < t := by unfold t; positivity
  have hd' : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht' : t ≤ ε*σ := min_le_right _ _
  let η := t*ε/4
  have he' : 0 < η := by unfold η; positivity
  filter_upwards [hw, hm, hg, h t (by rwa [abs_of_pos ht]) η he',
    h (-t) (by rwa [abs_neg, abs_of_pos ht]) η he'] with n w meas g hp hn
  have := hf n
  obtain ⟨P, ip, bp, ep⟩ := hp
  obtain ⟨N, iN, bn, en⟩ := hn
  let Y := fun X => L (pick n X) X - R n
  have bounds : ∀ᵐ X ∂sampleLaw f n, t * Y X ≤ P X ∧ -t * Y X ≤ N X := by
    filter_upwards [w, bp, bn] with X win p q
    obtain ⟨k,hk,a⟩ := p
    obtain ⟨j,hj,b⟩ := q
    unfold Y
    constructor
    · linarith [a _ win.1, win.2 _ hk]
    · linarith [b _ win.1, win.2 _ hj]
  have iy : Integrable Y (sampleLaw f n) := by
    refine ((ip.norm.add iN.norm).div_const t).mono' (meas.sub aestronglyMeasurable_const) ?_
    filter_upwards [bounds] with X b
    simp only [Pi.add_apply, Real.norm_eq_abs, le_div_iff₀ ht]
    rcases le_total 0 (Y X) with hy|hy
    · rw [abs_of_nonneg hy]; linarith [b.1, le_abs_self (P X), abs_nonneg (N X)]
    · rw [abs_of_nonpos hy]; linarith [b.2, le_abs_self (N X), abs_nonneg (P X)]
  have il : Integrable (fun X => L (pick n X) X) (sampleLaw f n) := by
    exact (iy.add (integrable_const (R n))).congr (.of_forall fun X => sub_add_cancel _ _)
  refine ⟨il, ?_⟩
  have bound (s : ℝ) (D : (Fin n → ℝ) → ℝ) (i : Integrable D (sampleLaw f n))
      (b : ∀ᵐ X ∂sampleLaw f n, s * Y X ≤ D X)
      (e : (∫ X, D X ∂sampleLaw f n) ≤ (√(σ^2 + 2*s + s^2) - σ + η)*G n) :
      s * (((∫ X, L (pick n X) X ∂sampleLaw f n) - R n) / G n - 1/σ) ≤
        s^2/(2*σ) + η := by
    have a := (integral_mono_ae (iy.const_mul s) i b).trans (e.trans
      (mul_le_mul_of_nonneg_right (add_le_add_left (linearize hs' s) η) g.le))
    unfold Y at a
    rw [integral_const_mul, integral_sub il (integrable_const _), integral_const,
      probReal_univ, one_smul] at a
    rw [mul_sub, ← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ g]
    convert a using 1
    ring
  have small : t^2/(2*σ) + η < t*ε := by
    unfold η
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity : 0 < 2*σ)]
    nlinarith [mul_le_mul_of_nonneg_left ht' ht.le, mul_pos (mul_pos ht he) hs]
  have a := (bound t P ip (bounds.mono fun _ b => b.1) ep).trans_lt small
  have b := bound (-t) N iN (bounds.mono fun _ b => b.2) en
  rw [neg_sq, neg_mul] at b
  exact abs_lt.mpr ⟨(mul_lt_mul_iff_right₀ ht).mp (by linarith),
    (mul_lt_mul_iff_right₀ ht).mp a⟩

/-- Uniform perturbations negligible on the hindsight scale preserve
the bound, even when they change which counts minimize the score. -/
theorem TiltBound.change {T : Contrast}
    (hf : ∀ n, IsProbabilityMeasure (sampleLaw f n))
    (h : TiltBound f S L R G σ)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      ∀ m : ℕ, 0 < m → |T m X - S m X| ≤ ε * G n) :
    TiltBound f T L R G σ := by
  obtain ⟨δ,hd,b⟩ := h
  refine ⟨δ,hd,fun t ht η he => ?_⟩
  filter_upwards [b t ht (η/2) (by positivity), hc (η/4) (by positivity)] with n hn hn'
  have := hf n
  obtain ⟨D,i,w,e⟩ := hn
  refine ⟨fun X => D X + η/2 * G n, i.add (integrable_const _), ?_, ?_⟩
  · filter_upwards [w,hn'] with X hw hh
    obtain ⟨k,hk,bk⟩ := hw
    exact ⟨k,hk,fun m hm => by linarith [bk m hm, (abs_le.mp (hh m hm)).1,
      (abs_le.mp (hh k hk)).2]⟩
  · rw [integral_add i (integrable_const _), integral_const, probReal_univ, one_smul]
    linarith

end OracleCount.RegularSecond.AIC
