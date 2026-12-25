module

public import TameBins.GapReduce
public import TameBins.NormalAssembly
public import TameBins.FlatMain
public import TameBins.NormalWindow

/-!
# The gap theorem from its parts

`gapLaw_of_parts`: `GapLaw` follows from the normal limit in the windows (`WindowNormal`), the small
variance of the rest (`RestSmall`), and one statement on the gap alone, `GapRest`: the gap is the sum
of the greatest counts of the problems on the flat intervals, up to `o(√n)` in probability. The
Rayleigh limit on the flat intervals is `FlatPiece.flat_limit`.

The windows and the flat intervals are disjoint, so the least count and the flat problems are
asymptotically independent (`least_joint`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Gap
open OracleCount (Batch draw measurable_draw)
open OracleCount.CLT
open _root_.TameBins.Normal

variable {f : ℝ → ℝ} {D : Set ℝ} {v : ℝ≥0} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The sum of the greatest counts of the problems on the flat intervals. -/
def flatSum (f : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) (n : ℕ) (b : Batch) : ℝ :=
  ∑ k, onFlat winHi f (J k) n b

/-- **What is left to prove for the gap**: outside of the flat intervals the greatest and the least
count agree up to `o(√n)`, in probability. -/
def GapRest : Prop := ∀ f D, Shape f → GapEnds f → IsDomain f D →
  ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n : ℕ => (samples f n).real
      {X | δ < |((greatest f D X : ℝ) - least f D X - flatSum f J n (draw n X)) / √n|})
      atTop (𝓝 0)

/-- The normal limit in finitely many windows, with a bounded statistic of the data outside. -/
theorem windows_joint (hf : Density f) (hW : WindowNormal v) (hw : IsWin win) {M : ℕ}
    {u w : Fin M → ℝ} (h : ∀ i, IsWindow f (u i) (w i))
    (hd : Pairwise (fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j)))) (t : ℝ)
    (s : Finset (Fin M)) : ∀ Φ : ℕ → Batch → ℂ,
    (∀ n, 0 < n → ∀ i ∈ s, Measurable[countField (Ico (u i) (w i))ᶜ] (Φ n)) →
    (∀ n b, ‖Φ n b‖ ≤ 1) → Tendsto (fun n : ℕ =>
      (∫ X, Complex.exp (Complex.I *
        (t * ∑ i ∈ s, cen f (fun n => win f n (u i) (w i)) n X : ℝ)) * Φ n (draw n X) ∂samples f n) -
      Complex.exp (-(v * (∑ i ∈ s, (law f).real (Ico (u i) (w i))) * t ^ 2 / 2) : ℝ) *
        ∫ X, Φ n (draw n X) ∂samples f n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro Φ _ _; simp
  | insert i s hi ih =>
    intro Φ hm hb
    set q := (law f).real (Ico (u i) (w i))
    set r := ∑ i ∈ s, (law f).real (Ico (u i) (w i))
    let e (n : ℕ) (b : Batch) : ℂ := Complex.exp (Complex.I * (t *
      ∑ j ∈ s, (win f n (u j) (w j) b - ∫ Y, win f n (u j) (w j) (draw n Y) ∂samples f n)/√n : ℝ))
    have h1 := (hW f hf (u i) (w i) (h i) win hw).1 t (fun n b => e n b * Φ n b) (fun n hn => ?_)
      fun n b => ?_
    · have h2 := ih Φ (fun n hn j hj => hm n hn j (Finset.mem_insert_of_mem hj)) hb
      have h3 := h1.add (h2.const_mul (Complex.exp (-(v * q * t ^ 2 / 2) : ℝ)))
      simp only [mul_zero, add_zero] at h3
      refine h3.congr fun n => ?_
      have e1 : Complex.exp (-(v * (∑ j ∈ insert i s, (law f).real (Ico (u j) (w j))) * t ^ 2 / 2) : ℝ)
          = Complex.exp (-(v * q * t ^ 2 / 2) : ℝ) * Complex.exp (-(v * r * t ^ 2 / 2) : ℝ) := by
        rw [Finset.sum_insert hi, ← Complex.exp_add, ← Complex.ofReal_add]
        change Complex.exp ((-(v * (q + r) * t ^ 2 / 2) : ℝ) : ℂ) = _
        congr 2; ring
      have e2 (X : Fin n → ℝ) : Complex.exp (Complex.I * (t * ∑ j ∈ insert i s,
          cen f (fun n => win f n (u j) (w j)) n X : ℝ)) * Φ n (draw n X) =
          Complex.exp (Complex.I * (t * cen f (fun n => win f n (u i) (w i)) n X : ℝ)) *
            (e n (draw n X) * Φ n (draw n X)) := by
        rw [Finset.sum_insert hi, ← mul_assoc, ← Complex.exp_add]
        congr 2; simp only [cen]; push_cast; ring
      have e3 : ∫ X, e n (draw n X) * Φ n (draw n X) ∂samples f n =
          ∫ X, Complex.exp (Complex.I * (t * ∑ j ∈ s, cen f (fun n => win f n (u j) (w j)) n X : ℝ)) *
            Φ n (draw n X) ∂samples f n := rfl
      simp only [e2, e1, e3]
      ring
    · let _ : MeasurableSpace Batch := countField (Ico (u i) (w i))ᶜ
      have m1 (j) (hj : j ∈ s) : Measurable (win f n (u j) (w j)) :=
        (((h j).facts hw).meas n hn).mono (countField_mono (subset_compl_iff_disjoint_left.mpr
          (hd fun e => hi (e ▸ hj)))) le_rfl
      have m3 : Measurable fun b => (t * ∑ j ∈ s, (win f n (u j) (w j) b -
          ∫ Y, win f n (u j) (w j) (draw n Y) ∂samples f n)/√n : ℝ) :=
        (Finset.measurable_sum _ fun j hj => ((m1 j hj).sub_const _).div_const _).const_mul t
      exact (Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp m3).const_mul Complex.I)).mul
          (hm n hn i (Finset.mem_insert_self _ _))
    · rw [norm_mul]
      have : ‖e n b‖ = 1 := by
        simp only [e]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [this, one_mul]; exact hb n b

/-- The rest of a count, centred and scaled, has the second moment `Var / n`. -/
theorem rest_sq (hf : Density f) (hw : IsWin win) {count : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hm : ∀ n, AEMeasurable (fun X => (count n X : ℝ)) (samples f n))
    (hb : ∀ n, ∀ᵐ X ∂samples f n, (count n X : ℝ) ≤ n) {M K : ℕ} {u w : Fin M → ℝ}
    (h1 : ∀ i, IsWindow f (u i) (w i)) {J : Fin K → Set ℝ} (hJ : ∀ k, IsFlat f (J k)) {n : ℕ}
    (hn : 0 < n) :
    MemLp (fun X => ((count n X : ℝ) - ∫ Y, (count n Y : ℝ) ∂samples f n)/√n -
      (∑ i, cen f (fun n => win f n (u i) (w i)) n X +
        ∑ k, cen f (onFlat win f (J k)) n X)) 2 (samples f n) ∧
    ∫ X, (((count n X : ℝ) - ∫ Y, (count n Y : ℝ) ∂samples f n)/√n -
      (∑ i, cen f (fun n => win f n (u i) (w i)) n X +
        ∑ k, cen f (onFlat win f (J k)) n X))^2 ∂samples f n =
      Var[fun X => (count n X : ℝ) - ∑ i, win f n (u i) (w i) (draw n X) -
        ∑ k, onFlat win f (J k) n (draw n X); samples f n]/n := by
  have hp := hf.prob_samples
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have m1 (i) := ((h1 i).facts hw)
  have m2 (k) := ((hJ k).facts hf hw)
  have hc := centred_facts hf (R := fun n X => (count n X : ℝ)) (fun n _ => hm n)
    (fun n _ => (hb n).mono fun X hX => by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
  refine ⟨(hc n).1.sub ((memLp_finsetSum _ fun i _ => (cen_facts hf (m1 i) n).1).add
    (memLp_finsetSum _ fun k _ => (cen_facts hf (m2 k) n).1)), ?_⟩
  have L1 (i) : Integrable (fun X => win f n (u i) (w i) (draw n X)) (samples f n) :=
    (MemLp.of_bound ((m1 i).meas_draw hn).aestronglyMeasurable (p := 1) n
      (ae_of_all _ fun X => (m1 i).bound hn X)).integrable le_rfl
  have L2 (k) : Integrable (fun X => onFlat win f (J k) n (draw n X)) (samples f n) :=
    (MemLp.of_bound ((m2 k).meas_draw hn).aestronglyMeasurable (p := 1) n
      (ae_of_all _ fun X => (m2 k).bound hn X)).integrable le_rfl
  have L0 : Integrable (fun X => (count n X : ℝ)) (samples f n) :=
    (MemLp.of_bound (hm n).aestronglyMeasurable (p := 1) n ((hb n).mono fun X hX => by
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)])).integrable le_rfl
  have i1 := integrable_finsetSum Finset.univ fun i _ => L1 i
  have i2 := integrable_finsetSum Finset.univ fun k _ => L2 k
  have i3 : Integrable (fun X => (count n X : ℝ) - ∑ i, win f n (u i) (w i) (draw n X))
    (samples f n) := L0.sub i1
  have hv := variance_eq_integral (i3.sub i2).aestronglyMeasurable.aemeasurable
  simp only [Pi.sub_apply] at hv
  refine Eq.trans ?_ (congrArg (· / (n : ℝ)) hv).symm
  rw [integral_sub i3 i2,
    integral_sub L0 i1, integral_finsetSum _ fun i _ => L1 i,
    integral_finsetSum _ fun k _ => L2 k, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [cen, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [← add_div, ← sub_div, div_pow, Real.sq_sqrt hn'.le]
  congr 2; ring

theorem norm_exp (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℝ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **The least count and the data in the flat intervals are asymptotically independent.** -/
theorem least_joint (hf : Density f) (hD : IsDomain f D) (hW : WindowNormal v) {K : ℕ}
    {J : Fin K → Set ℝ} (hJ : ∀ k, IsFlat f (J k))
    (hR : RestSmallFor (fun _ X => least f D X) winLo f J) (t : ℝ) (Φ : ℕ → Batch → ℂ)
    (hm : ∀ n, 0 < n → ∀ u w, IsWindow f u w → Measurable[countField (Ico u w)ᶜ] (Φ n))
    (hm' : ∀ n, 0 < n → Measurable (Φ n))
    (hb : ∀ n b, ‖Φ n b‖ ≤ 1) : Tendsto (fun n : ℕ =>
      (∫ X, Complex.exp (Complex.I * (t * centred (least f D) f n X : ℝ)) * Φ n (draw n X)
        ∂samples f n) - Complex.exp (-(v * slopeMass f * t ^ 2 / 2) : ℝ) *
          ∫ X, Φ n (draw n X) ∂samples f n) atTop (𝓝 0) := by
  have hp := hf.prob_samples
  have hw : IsWin winLo := Or.inl rfl
  have hcast : Measurable fun k : ℕ => (k:ℝ) := measurable_of_countable _
  have cm (n) := hcast.comp_aemeasurable (aemeasurable_least hf hD n)
  have cb (n) := (bounded_count hf hD n).mono fun X hX => hX.1
  have hF := flat_least hf hJ
  have hF2 : Tendsto (fun n => ∫ X, (∑ k, cen f (onFlat winLo f (J k)) n X)^2 ∂samples f n) atTop
      (𝓝 0) := by simpa using hF.second
  have hv := v.2
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  -- the choice of the windows
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ |t| * √ε + |t| * √ε + v * ε * t ^ 2 / 2 < ε₀ / 2 := by
    have h : Tendsto (fun ε : ℝ => |t| * √ε + |t| * √ε + v * ε * t ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => |t| * √ε + |t| * √ε + v * ε * t ^ 2 / 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((h.eventually_lt_const (show 0 < ε₀ / 2 by positivity)).and
      self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  obtain ⟨M, u, w, h1, h2, h3, h4⟩ := hR ε hε
  have h5 := windows_mass hf h1 h2
  have key := windows_joint hf hW hw h1 h2 t Finset.univ Φ (fun n hn i _ => hm n hn _ _ (h1 i)) hb
  filter_upwards [h4, eventually_gt_atTop 0, hF2.eventually_lt_const hε,
    (Metric.tendsto_nhds.1 key) (ε₀ / 2) (by positivity)] with n h4 hn h6 h7
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [dist_zero_right] at h7 ⊢
  set W : (Fin n → ℝ) → ℝ := fun X => ∑ i, cen f (fun n => winLo f n (u i) (w i)) n X with hWd
  set F : (Fin n → ℝ) → ℝ := fun X => ∑ k, cen f (onFlat winLo f (J k)) n X with hFd
  set A : (Fin n → ℝ) → ℝ := centred (least f D) f n with hA
  obtain ⟨r1, r2⟩ := rest_sq (count := fun _ X => least f D X) hf hw cm cb h1 hJ hn
  have hFm : MemLp F 2 (samples f n) := hF.mem n
  have hWm : MemLp W 2 (samples f n) :=
    memLp_finsetSum _ fun i _ => (cen_facts hf ((h1 i).facts hw) n).1
  have hAm : AEMeasurable A (samples f n) := (centred_mem hf hD n).1
  have hRm : MemLp (fun X => A X - (W X + F X)) 2 (samples f n) := r1
  have r3 : ∫ X, (A X - (W X + F X))^2 ∂samples f n ≤ ε := by
    refine (le_of_eq r2).trans ((div_le_iff₀ hn').mpr ?_)
    exact h4
  have abs1 {Z : (Fin n → ℝ) → ℝ} (hZ : MemLp Z 2 (samples f n))
      (h : ∫ X, Z X ^ 2 ∂samples f n ≤ ε) : ∫ X, |Z X| ∂samples f n ≤ √ε := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h)
    have h1 := variance_nonneg (fun X => |Z X|) (samples f n)
    rw [variance_eq_sub (show MemLp (fun X => |Z X|) 2 (samples f n) from hZ.abs)] at h1
    simp only [Pi.pow_apply, sq_abs] at h1
    linarith
  have hΦ : AEStronglyMeasurable (fun X => Φ n (draw n X)) (samples f n) :=
    ((hm' n hn).comp (measurable_draw n)).aestronglyMeasurable
  have hexp {Z : (Fin n → ℝ) → ℝ} (hZ : AEMeasurable Z (samples f n)) :
      Integrable (fun X => Complex.exp (Complex.I * (t * Z X : ℝ)) * Φ n (draw n X))
        (samples f n) := by
    refine Integrable.of_bound ((Complex.measurable_exp.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable (hZ.const_mul t)).const_mul
        Complex.I)).aestronglyMeasurable.mul hΦ) 1 (ae_of_all _ fun X => ?_)
    rw [norm_mul, norm_exp, one_mul]; exact hb _ _
  have d1 : ‖∫ X, Complex.exp (Complex.I * (t * A X : ℝ)) * Φ n (draw n X) ∂samples f n -
      ∫ X, Complex.exp (Complex.I * (t * W X : ℝ)) * Φ n (draw n X) ∂samples f n‖ ≤
        |t| * √ε + |t| * √ε := by
    rw [← integral_sub (hexp hAm) (hexp hWm.aestronglyMeasurable.aemeasurable)]
    refine (norm_integral_le_of_norm_le (g := fun X => |t| * |A X - (W X + F X)| + |t| * |F X|)
      (((hRm.integrable one_le_two).abs.const_mul _).add
        ((hFm.integrable one_le_two).abs.const_mul _)) (ae_of_all _ fun X => ?_)).trans ?_
    · rw [← sub_mul, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hb _ _)).trans ?_
      have e : Complex.exp (Complex.I * (t * A X : ℝ)) - Complex.exp (Complex.I * (t * W X : ℝ)) =
          Complex.exp (Complex.I * (t * W X : ℝ)) *
            (Complex.exp (Complex.I * (t * (A X - W X) : ℝ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
      rw [e, norm_mul, norm_exp, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      calc |A X - W X| = |(A X - (W X + F X)) + F X| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    · rw [integral_add ((hRm.integrable one_le_two).abs.const_mul _)
        ((hFm.integrable one_le_two).abs.const_mul _), integral_const_mul, integral_const_mul]
      have k1 := mul_le_mul_of_nonneg_left (abs1 hRm r3) (abs_nonneg t)
      have k2 := mul_le_mul_of_nonneg_left (abs1 hFm h6.le) (abs_nonneg t)
      linarith
  set q := ∑ i, (law f).real (Ico (u i) (w i))
  have d2 : ‖(Complex.exp (-(v * q * t ^ 2 / 2) : ℝ) - Complex.exp (-(v * slopeMass f * t ^ 2 / 2) : ℝ))
      * ∫ X, Φ n (draw n X) ∂samples f n‖ ≤ v * ε * t ^ 2 / 2 := by
    have q0 : 0 ≤ q := Finset.sum_nonneg fun i _ => measureReal_nonneg
    have m0 : 0 ≤ slopeMass f := measureReal_nonneg
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
    · refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun X => hb _ _)).trans
        (by simp)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    refine (gauss_sub (by positivity) (by positivity)).trans ?_
    rw [← sub_div, ← sub_mul, ← mul_sub, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
      abs_two, NNReal.abs_eq]
    have : |q - slopeMass f| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    gcongr
  have tri (a b c d : ℂ) : a - d = (a - b) + ((b - c) + (c - d)) := by ring
  rw [tri _ (∫ X, Complex.exp (Complex.I * (t * W X : ℝ)) * Φ n (draw n X) ∂samples f n)
    (Complex.exp (-(v * q * t ^ 2 / 2) : ℝ) * ∫ X, Φ n (draw n X) ∂samples f n), ← sub_mul]
  refine (norm_add_le _ _).trans_lt ?_
  have := norm_add_le (∫ X, Complex.exp (Complex.I * (t * W X : ℝ)) * Φ n (draw n X) ∂samples f n -
    Complex.exp (-(v * q * t ^ 2 / 2) : ℝ) * ∫ X, Φ n (draw n X) ∂samples f n)
    ((Complex.exp (-(v * q * t ^ 2 / 2) : ℝ) - Complex.exp (-(v * slopeMass f * t ^ 2 / 2) : ℝ))
      * ∫ X, Φ n (draw n X) ∂samples f n)
  linarith

/-- The law of the pair in `GapLaw`: second moments and the characteristic function. -/
theorem pair_law {K : ℕ} (p : Fin K → ℝ) (r : ℝ≥0) :
    let ν := (limitLaw r K).map fun z => (z.1, ∑ k, p k * z.2 k)
    IsProbabilityMeasure ν ∧ Integrable (fun z => ‖z‖ ^ 2) ν ∧ ∀ s t : ℝ,
      ∫ z, Complex.exp ((z.1 * s + z.2 * t : ℝ) * Complex.I) ∂ν =
        Complex.exp (-(r * s ^ 2 / 2) : ℝ) *
          ∏ k, ∫ z, Complex.exp (((p k * z) * t : ℝ) * Complex.I) ∂rayleigh := by
  intro ν
  have hg : Measurable fun z : ℝ × (Fin K → ℝ) => (z.1, ∑ k, p k * z.2 k) := by fun_prop
  have hl : IsProbabilityMeasure (limitLaw r K) := by unfold limitLaw; infer_instance
  refine ⟨(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 hl, ?_, fun s t => ?_⟩
  · rw [integrable_map_measure (by fun_prop) hg.aemeasurable]
    have m1 : MemLp (fun z : ℝ × (Fin K → ℝ) => z.1) 2 (limitLaw r K) :=
      (memLp_id_gaussianReal (μ := 0) (v := r) 2).comp_measurePreserving measurePreserving_fst
    have m2 (k) : MemLp (fun z : ℝ × (Fin K → ℝ) => z.2 k) 2 (limitLaw r K) := by
      have h2 : MemLp id 2 rayleigh :=
        (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr FlatPiece.rayleigh_sq
      have h3 : MemLp (fun z : Fin K → ℝ => z k) 2 (Measure.pi fun _ : Fin K => rayleigh) :=
        h2.comp_measurePreserving (measurePreserving_eval _ k)
      exact h3.comp_measurePreserving measurePreserving_snd
    have m3 : MemLp (fun z : ℝ × (Fin K → ℝ) => ∑ k, p k * z.2 k) 2 (limitLaw r K) :=
      memLp_finsetSum _ fun k _ => (m2 k).const_mul (p k)
    refine (m1.integrable_sq.add m3.integrable_sq).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    simp only [Function.comp, Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), Prod.norm_def]
    simp only [Real.norm_eq_abs]
    rcases max_cases |z.1| |∑ k, p k * z.2 k| with h | h <;> rw [h.1, sq_abs] <;>
      nlinarith [sq_nonneg z.1, sq_nonneg (∑ k, p k * z.2 k)]
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    have e (z : ℝ × (Fin K → ℝ)) :
        Complex.exp ((z.1 * s + (∑ k, p k * z.2 k) * t : ℝ) * Complex.I) =
        Complex.exp ((s * z.1 : ℝ) * Complex.I) *
          ∏ k, Complex.exp (((p k * z.2 k) * t : ℝ) * Complex.I) := by
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1; push_cast; rw [← Finset.sum_mul, Finset.sum_mul]; ring
    simp only [e, limitLaw]
    rw [integral_prod_mul (fun x : ℝ => Complex.exp ((s * x : ℝ) * Complex.I))
      (fun y : Fin K → ℝ => ∏ k, Complex.exp (((p k * y k) * t : ℝ) * Complex.I)),
      integral_fintype_prod_eq_prod (𝕜 := ℂ)
        (fun k (x : ℝ) => Complex.exp (((p k * x) * t : ℝ) * Complex.I))]
    congr 1
    have h := charFun_gaussianReal (μ := 0) (v := r) (t := s)
    rw [charFun_apply_real] at h
    push_cast at h ⊢
    rw [h]; congr 1; ring

/-- The conclusion of `GapLaw` for one density. -/
def HasGapLaw (v : ℝ≥0) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J → ConvergesTo f
    (fun n (X : Fin n → ℝ) =>
      (centred (least f D) f n X, ((greatest f D X : ℝ) - least f D X) / √n))
    ((limitLaw (v * (slopeMass f).toNNReal) K).map fun z =>
      (z.1, ∑ k, √((law f).real (J k)) * z.2 k))

/-- **The gap theorem from its parts**, for one density. -/
theorem hasGapLaw_of_parts {v v' : ℝ≥0} (hW : WindowNormal v) (hs : Shape f) (hD : IsDomain f D)
    {K : ℕ} {J : Fin K → Set ℝ} (hJ : Flats f J)
    (n1 : ConvergesTo f (centred (least f D) f) (gaussianReal 0 (v' * (slopeMass f).toNNReal)))
    (n2 : ConvergesTo f (centred (greatest f D) f)
      ((limitLaw (v' * (slopeMass f).toNNReal) K).map fun z =>
        z.1 + ∑ k, √((law f).real (J k)) * (z.2 k - √(Real.pi / 2))))
    (hR : RestSmallFor (fun _ X => least f D X) winLo f J)
    (hG : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => (samples f n).real
      {X | δ < |((greatest f D X : ℝ) - least f D X - flatSum f J n (draw n X)) / √n|})
      atTop (𝓝 0)) : ConvergesTo f
    (fun n (X : Fin n → ℝ) =>
      (centred (least f D) f n X, ((greatest f D X : ℝ) - least f D X) / √n))
    ((limitLaw (v * (slopeMass f).toNNReal) K).map fun z =>
      (z.1, ∑ k, √((law f).real (J k)) * z.2 k)) := by
  have hf := hs.density
  have hp := hf.prob_samples
  have hhi : IsWin winHi := Or.inr rfl
  obtain ⟨p1, p2, p3⟩ := ray_sum (fun k => √((law f).real (J k))) (√(Real.pi / 2))
  have hpr := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun k => rayleigh.map
    fun z => √((law f).real (J k)) * (z - √(Real.pi / 2)))
    (f := fun z : Fin K → ℝ => ∑ k, z k) (by fun_prop)).mpr p1
  rw [← p3] at n2
  obtain ⟨q1, q2, q3⟩ := pair_law (fun k => √((law f).real (J k))) (v * (slopeMass f).toNNReal)
  set ν := (limitLaw (v * (slopeMass f).toNNReal) K).map
    fun z => (z.1, ∑ k, √((law f).real (J k)) * z.2 k)
  refine converges_pair hf hD (gauss_sq _).1 (plus_sq p2 _).1 n1 n2 q2 fun φ hφ hφb => ?_
  -- the statistic of the flat intervals
  have hloc (k) := (hJ.flat k).facts hf hhi
  let G (n : ℕ) (X : Fin n → ℝ) : ℝ := flatSum f J n (draw n X) / √n
  have hGm (n) : AEMeasurable (G n) (samples f n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : G 0 = fun _ => 0 := funext fun X => by simp [G]
      rw [this]; exact aemeasurable_const
    · exact ((Finset.measurable_sum _ fun k _ => (hloc k).meas_draw hn).div_const _).aemeasurable
  have hAm (n) := (centred_mem hf hD n).1
  refine weak_close (Y := fun n X => (centred (least f D) f n X, G n X)) hp
    (fun n => (hAm n).prodMk (hGm n)) (fun n => (hAm n).prodMk (centred_mem hf hD n).2.2) q2
    ?_ (fun δ hδ => ?_) hφ hφb
  swap
  · refine (hG δ hδ).congr fun n => ?_
    congr 1; ext X
    simp only [mem_ofPred_eq, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, rel, G,
      Real.norm_eq_abs, abs_nonneg, sup_of_le_right, sub_div]
  -- the characteristic function
  rintro φ hφ ⟨C, hC⟩
  let e : ℝ × ℝ → Fin 2 → ℝ := fun z => ![z.1, z.2]
  have he : Measurable e := by unfold e; fun_prop
  have : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 q1
  have hYm (n) : AEMeasurable (fun X => (centred (least f D) f n X, G n X)) (samples f n) :=
    (hAm n).prodMk (hGm n)
  have key := FlatPiece.vec_bounded (P := samples f) (ν := ν.map e)
    (Y := fun n X => e (centred (least f D) f n X, G n X))
    (fun n => he.comp_aemeasurable (hYm n)) (fun t => ?_) (φ := fun z => φ (z 0, z 1))
    (by fun_prop) (fun z => hC _)
  · rw [integral_map he.aemeasurable (by fun_prop)] at key
    simpa [e] using key
  have hc2 : Continuous fun z : Fin 2 → ℝ =>
    Complex.exp ((∑ k, z k * t k : ℝ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      continuous_const)
  rw [integral_map he.aemeasurable hc2.aestronglyMeasurable]
  simp only [e, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [q3 (t 0) (t 1)]
  let Φ (n : ℕ) (b : Batch) : ℂ :=
    Complex.exp (Complex.I * (t 1 * (flatSum f J n b / √n) : ℝ))
  have hΦ (n) (hn : 0 < n) (S : Set ℝ) (hS : ∀ k, Ico (sInf (J k)) (sSup (J k)) ⊆ S) :
      Measurable[countField S] (Φ n) := by
    let _ : MeasurableSpace Batch := countField S
    have m3 : Measurable fun b => (t 1 * (flatSum f J n b / √n) : ℝ) :=
      ((Finset.measurable_sum _ fun k _ => ((hloc k).meas n hn).mono
        (countField_mono (hS k)) le_rfl).div_const _).const_mul _
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp m3).const_mul Complex.I)
  have h1 := least_joint hf hD hW hJ.flat hR (t 0) Φ
    (fun n hn u w h => hΦ n hn _ fun k =>
      subset_compl_iff_disjoint_left.mpr (h.disjoint_flat hf (hJ.flat k)))
    (fun n hn => (hΦ n hn univ fun k => subset_univ _).mono (countField_le _) le_rfl)
    fun n b => (norm_exp _).le
  have h2 := FlatPiece.flat_prod hf hJ.flat (flats_disjoint hJ) fun _ : Fin K =>
    FlatPiece.smooth_exp (t 1)
  have h3 : Tendsto (fun n => ∫ X, Φ n (draw n X) ∂samples f n) atTop
      (𝓝 (∏ k, ∫ z, Complex.exp (((√((law f).real (J k)) * z) * t 1 : ℝ) * Complex.I)
        ∂rayleigh)) := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h4 : ∀ᵐ X ∂samples f n, ∀ k, onFlat winHi f (J k) n (draw n X) =
        FlatPiece.flatNo (sInf (J k)) (sSup (J k)) X :=
      ae_all_iff.mpr fun k => FlatPiece.flat_hi hf (hJ.flat k) hn
    refine integral_congr_ae (h4.mono fun X hX => ?_)
    simp only [Φ, flatSum, hX, FlatPiece.scaled]
    rw [← Complex.exp_sum]
    congr 1; push_cast; rw [Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]; ring
  have hm0 : 0 ≤ slopeMass f := measureReal_nonneg
  have h5 := h1.add (h3.const_mul (Complex.exp (-(v * slopeMass f * t 0 ^ 2 / 2) : ℝ)))
  simp only [sub_add_cancel, zero_add] at h5
  have e6 : ((v * (slopeMass f).toNNReal : ℝ≥0) : ℝ) = v * slopeMass f := by
    push_cast [Real.coe_toNNReal _ hm0]; rfl
  rw [e6]
  refine h5.congr fun n => integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [Φ, G]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The gap theorem from its parts.** -/
theorem gapLaw_of_parts (hv : 0 < v) (hW : WindowNormal v) (hR : RestSmall) (hG : GapRest) :
    GapLaw := by
  obtain ⟨v', -, hN⟩ := normalLimit_of_parts hv hW FlatPiece.flat_limit hR
  refine ⟨v, hv, fun f D hs hE hD K J hJ => ?_⟩
  obtain ⟨n1, n2⟩ := hN f D hs hD K J hJ
  exact hasGapLaw_of_parts hW hs hD hJ n1 n2 (hR f D hs hD K J hJ).1 (hG f D hs hE hD K J hJ)

/-- **`GapLaw` from the two open statements.** The limits in the windows are `window_normal`. -/
theorem gapLaw_of_rest (hR : RestSmall) (hG : GapRest) : GapLaw := by
  obtain ⟨v, hv, hW⟩ := Normal.window_normal
  exact gapLaw_of_parts hv hW hR hG

end TameBins.Gap
