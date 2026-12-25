module

public import TameBins.Goals
public import TameBins.Measurable

/-!
# The gap: moments are free

`GapLaw` asks for convergence in law with second moments. The moments follow from `NormalLimit`: the
gap divided by `√n` is the difference of two centred counts, whose squares are uniformly integrable,
plus a number `c n`, the mean, which is bounded if the gap divided by `√n` is tight. So it is enough to
know the joint limit law for bounded continuous functions (`converges_pair`). If there is no flat
piece, it is enough that the gap divided by `√n` tends to zero in probability (`gap_of_small`), and
this is the same as to say that its mean tends to zero (`mean_small`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Gap

variable {f : ℝ → ℝ} {D : Set ℝ} {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The part of `z²` above the level `R`. -/
def excess (R z : ℝ) : ℝ := max (z - R) 0

theorem excess_nonneg (R z : ℝ) : 0 ≤ excess R z := le_max_right _ _

theorem excess_mono {R z z' : ℝ} (h : z ≤ z') : excess R z ≤ excess R z' :=
  max_le_max (by linarith) le_rfl

theorem excess_le {R z : ℝ} (hR : 0 ≤ R) (hz : 0 ≤ z) : excess R z ≤ z :=
  max_le (by linarith) hz

theorem excess_int {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {g : Ω → ℝ}
    (hg : Integrable g ν) (h0 : ∀ z, 0 ≤ g z) (R : ℕ) : Integrable (fun z => excess R (g z)) ν :=
  hg.mono' ((hg.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
    aestronglyMeasurable_const) (.of_forall fun x => by
      change ‖excess _ _‖ ≤ _
      rw [Real.norm_of_nonneg (excess_nonneg _ _)]
      exact excess_le R.cast_nonneg (h0 x))

/-- The tails of an integrable function are small. -/
theorem excess_small {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {g : Ω → ℝ}
    (hg : Integrable g ν) (h0 : ∀ z, 0 ≤ g z) :
    Tendsto (fun k : ℕ => ∫ z, excess k (g z) ∂ν) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun (k : ℕ) z => excess k (g z))
    (f := fun _ => 0) g (fun k => ?_) hg (fun k => .of_forall fun z => ?_)
    (.of_forall fun z => ?_)
  · simpa using this
  · exact ((hg.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
  · rw [Real.norm_of_nonneg (excess_nonneg _ _)]; exact excess_le k.cast_nonneg (h0 z)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (g z)
    filter_upwards [eventually_ge_atTop N] with k hk
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    exact (max_eq_right (by linarith)).symm

/-- Convergence with second moments gives uniform integrability of the squares. -/
theorem unif_sq {Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {ν : Measure ℝ} (h : ConvergesTo f Y ν)
    (hν : Integrable (fun z => z ^ 2) ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ᶠ n in atTop, ∫ X, excess R (Y n X ^ 2) ∂samples f n < ε := by
  obtain ⟨R, hR⟩ := ((excess_small hν fun z => sq_nonneg z).eventually_lt_const hε).exists
  refine ⟨R, (h.2 (fun z => excess R (z ^ 2)) (by unfold excess; fun_prop) ⟨1, fun z => ?_⟩).eventually_lt_const
    hR⟩
  rw [abs_of_nonneg (excess_nonneg _ _), Real.norm_eq_abs, sq_abs]
  linarith [excess_le (R := R) R.cast_nonneg (sq_nonneg z)]

/-- Weak convergence and uniform integrability of the squares give convergence with second
moments. -/
theorem converges_of_unif (hp : ∀ n, IsProbabilityMeasure (samples f n))
    {Y : ∀ n : ℕ, (Fin n → ℝ) → E} {ν : Measure E} [IsProbabilityMeasure ν] [BorelSpace E]
    [SecondCountableTopology E] (hm : ∀ n, AEMeasurable (Y n) (samples f n))
    (hi : ∀ n, Integrable (fun X => ‖Y n X‖ ^ 2) (samples f n))
    (hw : ∀ φ : E → ℝ, Continuous φ → (∃ C, ∀ z, |φ z| ≤ C) →
      Tendsto (fun n => ∫ X, φ (Y n X) ∂samples f n) atTop (𝓝 (∫ z, φ z ∂ν)))
    (hν : Integrable (fun z => ‖z‖ ^ 2) ν)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      ∀ᶠ n in atTop, ∫ X, excess R (‖Y n X‖ ^ 2) ∂samples f n < ε) : ConvergesTo f Y ν := by
  refine ⟨hm, fun φ hφ ⟨C, hC⟩ => ?_⟩
  have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (3 * (C + 1)) := by positivity
  obtain ⟨R₀, h1⟩ := hu _ hε'
  obtain ⟨R, h2, h3⟩ := (((excess_small hν fun z => sq_nonneg ‖z‖).eventually_lt_const hε').and
    (eventually_ge_atTop R₀)).exists
  set K := C * (1 + R)
  have hK : 0 ≤ K := by positivity
  let φ' : E → ℝ := fun z => max (-K) (min K (φ z))
  have c' : Continuous φ' := by fun_prop
  have b' (z) : |φ' z| ≤ K :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have e (z) : |φ z - φ' z| ≤ C * excess R (‖z‖ ^ 2) := by
    have k0 := mul_nonneg hC0 (excess_nonneg R (‖z‖ ^ 2))
    have k1 := abs_le.1 (hC z)
    have k2 : C * (‖z‖ ^ 2 - R) ≤ C * excess R (‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hC0
    have k3 : C * (1 + ‖z‖ ^ 2) = K + C * (‖z‖ ^ 2 - R) := by ring
    simp only [φ']
    rcases le_total (φ z) (-K) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h, abs_le]; constructor <;> linarith
    · rcases le_total (φ z) K with h' | h'
      · rw [min_eq_right h', max_eq_right h, sub_self, abs_zero]; exact k0
      · rw [min_eq_left h', max_eq_right (by linarith), abs_le]; constructor <;> linarith
  have cut {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → E)
      (hZ : AEStronglyMeasurable Z μ) (hZ2 : Integrable (fun x => ‖Z x‖ ^ 2) μ) :
      |∫ x, φ (Z x) ∂μ - ∫ x, φ' (Z x) ∂μ| ≤ C * ∫ x, excess R (‖Z x‖ ^ 2) ∂μ := by
    have j1 : Integrable (fun x => φ (Z x)) μ :=
      (((integrable_const 1).add hZ2).const_mul C).mono' (hφ.comp_aestronglyMeasurable hZ)
        (.of_forall fun x => hC _)
    have j2 : Integrable (fun x => φ' (Z x)) μ :=
      (integrable_const K).mono' (c'.comp_aestronglyMeasurable hZ) (.of_forall fun x => b' _)
    have j3 : Integrable (fun x => excess R (‖Z x‖ ^ 2)) μ :=
      excess_int hZ2 (fun _ => sq_nonneg _) R
    rw [← integral_sub j1 j2, ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (j1.sub j2).abs (j3.const_mul C) fun x => e _)
  have t : C * (ε / (3 * (C + 1))) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  filter_upwards [h1 R h3, (Metric.tendsto_nhds.1 (hw φ' c' ⟨K, b'⟩)) (ε / 3) (by positivity)]
    with n k1 k2
  have := hp n
  have k3 := cut (samples f n) (Y n) (hm n).aestronglyMeasurable (hi n)
  have k4 := cut ν id aestronglyMeasurable_id hν
  simp only [id] at k4
  rw [Real.dist_eq] at k2 ⊢
  have k5 := mul_le_mul_of_nonneg_left k1.le hC0
  have k6 := mul_le_mul_of_nonneg_left h2.le hC0
  have a3 := abs_le.1 k3
  have a4 := abs_le.1 k4
  have a2 := abs_lt.1 k2
  rw [abs_lt]
  constructor <;> linarith

/-! ## The two counts -/

variable {α β : Measure ℝ}

/-- The gap divided by `√n`. -/
def rel (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ((greatest f D X : ℝ) - least f D X) / √n

/-- The gap is the difference of the centred counts, plus its mean. -/
theorem rel_eq (hf : Density f) (hD : IsDomain f D) (n : ℕ) (X : Fin n → ℝ) :
    rel f D n X = centred (greatest f D) f n X - centred (least f D) f n X +
      ∫ Y, rel f D n Y ∂samples f n := by
  obtain ⟨h1, h2⟩ := integrable_counts hf hD n
  simp only [rel, centred]
  rw [integral_div, integral_sub h2 h1]
  ring

theorem centred_mem (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    AEMeasurable (centred (least f D) f n) (samples f n) ∧
    AEMeasurable (centred (greatest f D) f n) (samples f n) ∧
    AEMeasurable (rel f D n) (samples f n) := by
  have hm : Measurable ((↑) : ℕ → ℝ) := measurable_of_countable _
  have h1 := hm.comp_aemeasurable (aemeasurable_least hf hD n)
  have h2 := hm.comp_aemeasurable (aemeasurable_greatest hf hD n)
  exact ⟨(h1.sub_const _).div_const _, (h2.sub_const _).div_const _, (h2.sub h1).div_const _⟩

theorem centred_sq (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    Integrable (fun X => centred (least f D) f n X ^ 2) (samples f n) ∧
    Integrable (fun X => centred (greatest f D) f n X ^ 2) (samples f n) := by
  have := hf.prob_samples n
  obtain ⟨m1, m2, -⟩ := centred_mem hf hD n
  have key {T : ∀ {n : ℕ}, (Fin n → ℝ) → ℕ} (hT : ∀ᵐ X ∂samples f n, T X ≤ n)
      (hm : AEMeasurable (centred T f n) (samples f n)) :
      Integrable (fun X => centred T f n X ^ 2) (samples f n) := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
      (((n + |∫ Y, (T Y : ℝ) ∂samples f n|) / √n) ^ 2) ?_
    filter_upwards [hT] with X hX
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, centred, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : (T X : ℝ) ≤ n := by exact_mod_cast hX
    gcongr
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rwa [abs_of_nonneg (Nat.cast_nonneg _)]
  have hb := ae_best_nonempty hf hD n
  exact ⟨key (hb.mono fun X h => h.2.2.2.2.1.trans h.2.2.2.2.2) m1,
    key (hb.mono fun X h => h.2.2.2.2.2) m2⟩

/-- **The moments are free.** If both centred counts converge with second moments, then the weak
convergence of the pair of the least count and the gap gives the convergence with second moments. -/
theorem converges_pair (hf : Density f) (hD : IsDomain f D) (hα : Integrable (fun z => z ^ 2) α)
    (hβ : Integrable (fun z => z ^ 2) β) (h1 : ConvergesTo f (centred (least f D) f) α)
    (h2 : ConvergesTo f (centred (greatest f D) f) β) {ν : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ν] (hν : Integrable (fun z => ‖z‖ ^ 2) ν)
    (hw : ∀ φ : ℝ × ℝ → ℝ, Continuous φ → (∃ C, ∀ z, |φ z| ≤ C) →
      Tendsto (fun n => ∫ X, φ (centred (least f D) f n X, rel f D n X) ∂samples f n) atTop
        (𝓝 (∫ z, φ z ∂ν))) :
    ConvergesTo f (fun n X => (centred (least f D) f n X, rel f D n X)) ν := by
  have hp := hf.prob_samples
  set A := fun n => centred (least f D) f n
  set B := fun n => centred (greatest f D) f n
  set G := fun n => rel f D n
  set c : ℕ → ℝ := fun n => ∫ Y, rel f D n Y ∂samples f n
  have hG (n X) : G n X = B n X - A n X + c n := rel_eq hf hD n X
  have iA (n) : Integrable (fun X => A n X ^ 2) (samples f n) := (centred_sq hf hD n).1
  have iB (n) : Integrable (fun X => B n X ^ 2) (samples f n) := (centred_sq hf hD n).2
  -- the means are bounded
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, |c n| ≤ K := by
    obtain ⟨R, hR⟩ := ((excess_small hν fun z => sq_nonneg ‖z‖).eventually_lt_const
      (show (0 : ℝ) < 1 / 4 by norm_num)).exists
    let χ : ℝ × ℝ → ℝ := fun z => 1 - min 1 (excess R (‖z‖ ^ 2))
    have c1 : Continuous χ := by unfold χ excess; fun_prop
    have b1 (z) : 0 ≤ χ z ∧ χ z ≤ 1 :=
      ⟨sub_nonneg.2 (min_le_left _ _), sub_le_self _ (le_min zero_le_one (excess_nonneg _ _))⟩
    have b2 (z) : |χ z| ≤ 1 := by rw [abs_of_nonneg (b1 z).1]; exact (b1 z).2
    have l1 : 3 / 4 ≤ ∫ z, χ z ∂ν := by
      have k1 : Integrable (fun z => excess R (‖z‖ ^ 2)) ν :=
        excess_int hν (fun _ => sq_nonneg _) R
      have k2 : ∫ z, (1 - excess R (‖z‖ ^ 2)) ∂ν ≤ ∫ z, χ z ∂ν :=
        integral_mono ((integrable_const 1).sub k1)
          ((integrable_const (1 : ℝ)).mono' c1.aestronglyMeasurable (.of_forall b2))
          fun z => sub_le_sub_left (min_le_right _ _) _
      rw [integral_sub (integrable_const 1) k1] at k2
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at k2
      linarith
    have l2 := (hw χ c1 ⟨1, b2⟩).eventually_const_lt (show (1 : ℝ) / 2 < _ by linarith)
    have l3 := (h1.2 (fun z => z ^ 2) (by fun_prop) ⟨1, fun z => by
      rw [abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]; linarith⟩).eventually_lt_const
      (lt_add_one _)
    have l4 := (h2.2 (fun z => z ^ 2) (by fun_prop) ⟨1, fun z => by
      rw [abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]; linarith⟩).eventually_lt_const
      (lt_add_one _)
    set a := ∫ z, z ^ 2 ∂α + 1
    set b := ∫ z, z ^ 2 ∂β + 1
    have a0 : 0 ≤ a := add_nonneg (integral_nonneg fun z => sq_nonneg z) zero_le_one
    have b0 : 0 ≤ b := add_nonneg (integral_nonneg fun z => sq_nonneg z) zero_le_one
    refine ⟨2 * ((R + 2) + 2 + a + b), by positivity, ?_⟩
    filter_upwards [l2, l3, l4] with n m2 m3 m4
    have point (X) : |c n| * χ (A n X, G n X) ≤ (R + 2) + 2 + A n X ^ 2 + B n X ^ 2 := by
      by_cases hz : χ (A n X, G n X) = 0
      · rw [hz, mul_zero]; positivity
      have k1 : ‖(A n X, G n X)‖ ^ 2 < R + 1 := by
        by_contra! hc
        refine hz ?_
        have : 1 ≤ excess R (‖(A n X, G n X)‖ ^ 2) :=
          (show (1 : ℝ) ≤ ‖(A n X, G n X)‖ ^ 2 - R by linarith).trans (le_max_left _ _)
        simp only [χ]
        rw [min_eq_left this, sub_self]
      have k2 : |G n X| ≤ ‖(A n X, G n X)‖ := norm_snd_le (A n X, G n X)
      have k3 : |G n X| ≤ R + 2 := by nlinarith [sq_nonneg (‖(A n X, G n X)‖ - 1)]
      have k4 : |c n| ≤ |G n X| + |B n X| + |A n X| := by
        have : c n = G n X - B n X + A n X := by rw [hG]; ring
        rw [this]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have k5 : |c n| * χ (A n X, G n X) ≤ |c n| :=
        mul_le_of_le_one_right (abs_nonneg _) (b1 _).2
      nlinarith [sq_nonneg (|A n X| - 1), sq_nonneg (|B n X| - 1), sq_abs (A n X), sq_abs (B n X)]
    have m1 : AEMeasurable (fun X => (A n X, G n X)) (samples f n) :=
      (centred_mem hf hD n).1.prodMk (centred_mem hf hD n).2.2
    have i1 : Integrable (fun X => χ (A n X, G n X)) (samples f n) :=
      (integrable_const (1 : ℝ)).mono' (c1.comp_aestronglyMeasurable m1.aestronglyMeasurable)
        (.of_forall fun x => b2 _)
    have i2 : Integrable (fun X => (R : ℝ) + 2 + 2 + A n X ^ 2) (samples f n) :=
      (integrable_const _).add (iA n)
    have k6 : ∫ X, |c n| * χ (A n X, G n X) ∂samples f n ≤
        ∫ X, ((R : ℝ) + 2 + 2 + A n X ^ 2 + B n X ^ 2) ∂samples f n :=
      integral_mono (i1.const_mul |c n|) (i2.add (iB n)) point
    rw [integral_const_mul, integral_add i2 (iB n), integral_add (integrable_const _) (iA n)] at k6
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at k6
    have k7 := mul_le_mul_of_nonneg_left m2.le (abs_nonneg (c n))
    linarith
  -- the squares
  have sq (n) (hn : |c n| ≤ K) (X) :
      ‖(A n X, G n X)‖ ^ 2 ≤ 4 * A n X ^ 2 + 3 * B n X ^ 2 + 3 * K ^ 2 := by
    have k1 : ‖(A n X, G n X)‖ ^ 2 ≤ A n X ^ 2 + G n X ^ 2 := by
      rw [Prod.norm_def]
      simp only [Real.norm_eq_abs]
      rcases max_cases |A n X| |G n X| with h | h <;> rw [h.1, sq_abs] <;>
        nlinarith [sq_nonneg (A n X), sq_nonneg (G n X)]
    have k2 : c n ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hn).1]) (abs_le.1 hn).2
    have k3 : G n X ^ 2 ≤ 3 * (A n X ^ 2 + B n X ^ 2 + c n ^ 2) := by
      rw [hG]
      nlinarith [sq_nonneg (B n X + A n X), sq_nonneg (B n X - c n), sq_nonneg (A n X + c n)]
    linarith
  have mY (n) : AEMeasurable (fun X => (A n X, G n X)) (samples f n) :=
    (centred_mem hf hD n).1.prodMk (centred_mem hf hD n).2.2
  have iY (n) : Integrable (fun X => ‖(A n X, G n X)‖ ^ 2) (samples f n) := by
    have k1 (X) : ‖(A n X, G n X)‖ ^ 2 ≤ 4 * A n X ^ 2 + 3 * B n X ^ 2 + 3 * |c n| ^ 2 := by
      have k1 : ‖(A n X, G n X)‖ ^ 2 ≤ A n X ^ 2 + G n X ^ 2 := by
        rw [Prod.norm_def]
        simp only [Real.norm_eq_abs]
        rcases max_cases |A n X| |G n X| with h | h <;> rw [h.1, sq_abs] <;>
          nlinarith [sq_nonneg (A n X), sq_nonneg (G n X)]
      rw [sq_abs]
      have k3 : G n X ^ 2 ≤ 3 * (A n X ^ 2 + B n X ^ 2 + c n ^ 2) := by
        rw [hG]
        nlinarith [sq_nonneg (B n X + A n X), sq_nonneg (B n X - c n), sq_nonneg (A n X + c n)]
      linarith
    refine ((((iA n).const_mul 4).add ((iB n).const_mul 3)).add
      (integrable_const (3 * |c n| ^ 2))).mono' ((mY n).norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact k1 X
  refine converges_of_unif hp mY iY hw hν fun ε hε => ?_
  obtain ⟨R₁, h3⟩ := unif_sq h1 hα (show 0 < ε / 8 by positivity)
  obtain ⟨R₂, h4⟩ := unif_sq h2 hβ (show 0 < ε / 8 by positivity)
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (4 * (R₁ : ℝ) + 3 * R₂ + 3 * K ^ 2)
  refine ⟨R₀, fun R hR => ?_⟩
  have hR' : 4 * (R₁ : ℝ) + 3 * R₂ + 3 * K ^ 2 ≤ R := hR₀.trans (by exact_mod_cast hR)
  filter_upwards [hK, h3, h4] with n m1 m2 m3
  have ie {Z : (Fin n → ℝ) → ℝ} (hZ : Integrable (fun X => Z X ^ 2) (samples f n)) (R : ℕ) :
      Integrable (fun X => excess R (Z X ^ 2)) (samples f n) :=
    excess_int hZ (fun _ => sq_nonneg _) R
  have k1 : ∫ X, excess R (‖(A n X, G n X)‖ ^ 2) ∂samples f n ≤
      ∫ X, (4 * excess R₁ (A n X ^ 2) + 3 * excess R₂ (B n X ^ 2)) ∂samples f n := by
    refine integral_mono (ie (Z := fun X => ‖(A n X, G n X)‖) (iY n) R)
      (((ie (iA n) R₁).const_mul 4).add ((ie (iB n) R₂).const_mul 3)) fun X => ?_
    have j1 := sq n m1 X
    have j2 := excess_nonneg R₁ (A n X ^ 2)
    have j3 := excess_nonneg R₂ (B n X ^ 2)
    have j4 : A n X ^ 2 - R₁ ≤ excess R₁ (A n X ^ 2) := le_max_left _ _
    have j5 : B n X ^ 2 - R₂ ≤ excess R₂ (B n X ^ 2) := le_max_left _ _
    exact max_le (by linarith) (by linarith)
  rw [integral_add ((ie (iA n) R₁).const_mul 4) ((ie (iB n) R₂).const_mul 3), integral_const_mul,
    integral_const_mul] at k1
  linarith

/-! ## Small changes -/

/-- A weak limit does not change if the variables change by something that tends to zero in
probability. -/
theorem weak_close [BorelSpace E] [ProperSpace E] (hp : ∀ n, IsProbabilityMeasure (samples f n))
    {Y Z : ∀ n : ℕ, (Fin n → ℝ) → E} {ν : Measure E} [IsProbabilityMeasure ν]
    (hY : ∀ n, AEMeasurable (Y n) (samples f n)) (hZ : ∀ n, AEMeasurable (Z n) (samples f n))
    (hν : Integrable (fun z => ‖z‖ ^ 2) ν)
    (hw : ∀ φ : E → ℝ, Continuous φ → (∃ C, ∀ z, |φ z| ≤ C) →
      Tendsto (fun n => ∫ X, φ (Y n X) ∂samples f n) atTop (𝓝 (∫ z, φ z ∂ν)))
    (hd : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => (samples f n).real {X | δ < ‖Z n X - Y n X‖}) atTop (𝓝 0))
    {φ : E → ℝ} (hφ : Continuous φ) (hφb : ∃ C, ∀ z, |φ z| ≤ C) :
    Tendsto (fun n => ∫ X, φ (Z n X) ∂samples f n) atTop (𝓝 (∫ z, φ z ∂ν)) := by
  obtain ⟨C, hC⟩ := hφb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hdiff : Tendsto (fun n => ∫ X, φ (Z n X) ∂samples f n - ∫ X, φ (Y n X) ∂samples f n) atTop
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (8 * (C + 1)) := by positivity
    obtain ⟨R, hR⟩ := ((excess_small hν fun z => sq_nonneg ‖z‖).eventually_lt_const hε').exists
    let χ : E → ℝ := fun z => min 1 (excess R (‖z‖ ^ 2))
    have c1 : Continuous χ := by unfold χ excess; fun_prop
    have b0 (z) : 0 ≤ χ z := le_min zero_le_one (excess_nonneg _ _)
    have b1 (z) : |χ z| ≤ 1 := by rw [abs_of_nonneg (b0 z)]; exact min_le_left _ _
    have l1 : ∫ z, χ z ∂ν < ε / (8 * (C + 1)) :=
      (integral_mono ((integrable_const (1 : ℝ)).mono' c1.aestronglyMeasurable (.of_forall b1))
        (excess_int hν (fun _ => sq_nonneg _) R) fun z => min_le_right _ _).trans_lt hR
    -- uniform continuity on a ball
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall (0 : E) (R + 3)).uniformContinuousOn_of_continuous hφ.continuousOn)
      (ε / 4) (by positivity)
    set δ' := min (δ / 2) 1
    have hδ' : 0 < δ' := by positivity
    have point (y z : E) : |φ z - φ y| ≤
        ε / 4 + 2 * C * χ y + 2 * C * {p : E × E | δ' < ‖p.2 - p.1‖}.indicator 1 (y, z) := by
      have k0 : |φ z - φ y| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hC z, hC y])
      have k1 := mul_nonneg hC0 (b0 y)
      have k2 : (0 : ℝ) ≤ {p : E × E | δ' < ‖p.2 - p.1‖}.indicator 1 (y, z) :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have k2' := mul_nonneg hC0 k2
      by_cases h1 : δ' < ‖z - y‖
      · rw [indicator_of_mem (by exact h1)]
        simp only [Pi.one_apply]
        linarith
      by_cases h2 : 1 ≤ excess R (‖y‖ ^ 2)
      · have : χ y = 1 := min_eq_left h2
        rw [this]; linarith
      have h3 : ‖y‖ ^ 2 < R + 1 := by
        have := le_max_left (‖y‖ ^ 2 - R) 0
        unfold excess at h2
        linarith
      have h4 : ‖y‖ ≤ R + 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
      push Not at h1
      have h5 : ‖z‖ ≤ R + 3 := by
        have : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
        linarith [min_le_right (δ / 2) 1]
      have h6 := hu z (by simpa using h5) y (by simpa using h4.trans (by linarith)) (by
        rw [dist_eq_norm]; linarith [min_le_left (δ / 2) 1])
      rw [Real.dist_eq] at h6
      linarith
    filter_upwards [(hw χ c1 ⟨1, b1⟩).eventually_lt_const l1,
      (hd δ' hδ').eventually_lt_const hε'] with n h1 h2
    have := hp n
    have ib {g : E → ℝ} (hg : Continuous g) {K : ℝ} (hK : ∀ z, |g z| ≤ K)
        {W : (Fin n → ℝ) → E} (hW : AEMeasurable W (samples f n)) :
        Integrable (fun X => g (W X)) (samples f n) :=
      (integrable_const K).mono' (hg.measurable.comp_aemeasurable hW).aestronglyMeasurable
        (.of_forall fun X => hK _)
    have hs : NullMeasurableSet {X | δ' < ‖Z n X - Y n X‖} (samples f n) := by
      have hsm : MeasurableSet {p : E × E | δ' < ‖p.2 - p.1‖} :=
        (isOpen_lt continuous_const (by fun_prop)).measurableSet
      exact nullMeasurableSet_lt aemeasurable_const
        (((continuous_norm.comp (continuous_snd.sub continuous_fst)).comp_aestronglyMeasurable
          ((hY n).aestronglyMeasurable.prodMk (hZ n).aestronglyMeasurable)).aemeasurable)
    have i3 : Integrable ({X | δ' < ‖Z n X - Y n X‖}.indicator (1 : (Fin n → ℝ) → ℝ))
        (samples f n) := (integrable_const (1 : ℝ)).indicator₀ hs
    have i4 : Integrable (fun X => ε / 4 + 2 * C * χ (Y n X)) (samples f n) :=
      (integrable_const _).add ((ib c1 b1 (hY n)).const_mul _)
    have k1 : ∫ X, |φ (Z n X) - φ (Y n X)| ∂samples f n ≤ ∫ X, (ε / 4 + 2 * C * χ (Y n X) +
        2 * C * {X | δ' < ‖Z n X - Y n X‖}.indicator (1 : (Fin n → ℝ) → ℝ) X) ∂samples f n :=
      integral_mono ((ib hφ hC (hZ n)).sub (ib hφ hC (hY n))).abs (i4.add (i3.const_mul _))
        fun X => point (Y n X) (Z n X)
    rw [integral_add i4 (i3.const_mul _),
      integral_add (integrable_const _) ((ib c1 b1 (hY n)).const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator₀ hs] at k1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Pi.one_apply, mul_one,
      measureReal_restrict_apply_univ] at k1
    rw [Real.dist_eq, sub_zero, ← integral_sub (ib hφ hC (hZ n)) (ib hφ hC (hY n))]
    refine (abs_integral_le_integral_abs.trans k1).trans_lt ?_
    have t1 : C * (ε / (8 * (C + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have t2 := mul_le_mul_of_nonneg_left h1.le hC0
    have t3 := mul_le_mul_of_nonneg_left h2.le hC0
    linarith
  simpa using hdiff.add (hw φ hφ ⟨C, hC⟩)

/-- **No flat pieces.** If both centred counts converge with second moments, and the gap divided by
`√n` tends to zero in probability, then it does so jointly with the least count and with second
moments. -/
theorem gap_of_small (hf : Density f) (hD : IsDomain f D) [IsProbabilityMeasure α]
    (hα : Integrable (fun z => z ^ 2) α) (hβ : Integrable (fun z => z ^ 2) β)
    (h1 : ConvergesTo f (centred (least f D) f) α)
    (h2 : ConvergesTo f (centred (greatest f D) f) β)
    (h0 : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (samples f n).real {X | δ < |rel f D n X|})
      atTop (𝓝 0)) :
    ConvergesTo f (fun n X => (centred (least f D) f n X, rel f D n X))
      (α.map fun z => (z, 0)) := by
  have hg : Measurable fun z : ℝ => (z, (0 : ℝ)) := by fun_prop
  have : IsProbabilityMeasure (α.map fun z => (z, (0 : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hν : Integrable (fun z : ℝ × ℝ => ‖z‖ ^ 2) (α.map fun z => (z, (0 : ℝ))) := by
    rw [integrable_map_measure (by fun_prop) hg.aemeasurable]
    refine hα.congr (.of_forall fun z => ?_)
    simp [Prod.norm_def]
  refine converges_pair hf hD hα hβ h1 h2 hν fun φ hφ hφb => ?_
  refine weak_close (Y := fun n X => (centred (least f D) f n X, 0)) hf.prob_samples
    (fun n => (centred_mem hf hD n).1.prodMk aemeasurable_const)
    (fun n => (centred_mem hf hD n).1.prodMk (centred_mem hf hD n).2.2) hν ?_ ?_ hφ hφb
  · rintro φ hφ ⟨C, hC⟩
    rw [integral_map hg.aemeasurable hφ.aestronglyMeasurable]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    exact h1.2 (fun z => φ (z, 0)) (by fun_prop) ⟨C, fun z => (hC _).trans (by
      nlinarith [mul_nonneg hC0 (sq_nonneg ‖z‖)])⟩
  · intro δ hδ
    simpa [Prod.norm_def] using h0 δ hδ

end TameBins.Gap
