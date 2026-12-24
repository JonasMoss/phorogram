module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Transfer of a small event under finite relative entropy
Apply this to a joint law and the product of its marginals. -/

open MeasureTheory InformationTheory Real

namespace HistogramInfo

private lemma fenchel_exp {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    x * s ≤ klFun x + exp s - 1 := by
  unfold klFun
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    linarith [exp_pos s]
  have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s - log x)) hx
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at hi
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The entropy variational bound using an integrable upper envelope of the exponential. -/
theorem entropy_test {f g : Ω → ℝ} (hkl : klDiv P Q ≠ ⊤)
    (hf : Integrable f P) (hg : Integrable g Q)
    (hfg : ∀ x, exp (f x) ≤ g x) (hbudget : ∫ x, g x ∂Q ≤ 1) :
    ∫ x, f x ∂P ≤ (klDiv P Q).toReal := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hkl
  have hki := (integrable_klFun_rnDeriv_iff hac).mpr hi
  have h := integral_mono ((integrable_toReal_rnDeriv_mul_iff hac).mpr hf)
    ((hki.add hg).sub (integrable_const (1 : ℝ))) (fun x =>
      (fenchel_exp ENNReal.toReal_nonneg (f x)).trans
        (sub_le_sub (add_le_add le_rfl (hfg x)) le_rfl))
  simp only [Pi.sub_apply] at h
  rw [integral_toReal_rnDeriv_mul hac, integral_sub (hki.add hg) (integrable_const _)] at h
  simp only [Pi.add_apply] at h
  rw [integral_add hki hg, integral_const, probReal_univ, one_smul] at h
  rw [toReal_klDiv_eq_integral_klFun hac]
  linarith

/-- A small reference probability forces any law giving high success probability
to have large KL divergence. No assumption on the sign of t is necessary. -/
theorem event_transfer {A : Set Ω} {t : ℝ} (hA : MeasurableSet A)
    (hkl : klDiv P Q ≠ ⊤) (hQ : Q.real A ≤ exp (-t)) :
    P.real A * t ≤ (klDiv P Q).toReal + log 2 := by
  let f := A.indicator (fun _ => t)
  let g := A.indicator (fun _ => exp t / 2)
  have hf : Integrable f P := (integrable_const t).indicator hA
  have hg : Integrable g Q := (integrable_const _).indicator hA
  have hfg : ∀ x, exp (f x - log 2) ≤ g x + 1 / 2 := by
    intro x
    rw [exp_sub, exp_log (by norm_num : (0:ℝ) < 2)]
    by_cases hx : x ∈ A
    · simp [f, g, hx]
    · simp [f, g, hx]
  have hbudget : ∫ x, (g x + 1 / 2) ∂Q ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hQ (exp_pos t).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hh
    rw [integral_add hg (integrable_const _), integral_const, probReal_univ, one_smul]
    unfold g
    rw [integral_indicator_const _ hA, smul_eq_mul]
    linarith
  have h := entropy_test hkl (hf.sub (integrable_const (log 2)))
    (hg.add (integrable_const (1/2 : ℝ))) hfg hbudget
  simp only [Pi.sub_apply] at h
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul] at h
  unfold f at h
  rw [integral_indicator_const _ hA, smul_eq_mul] at h
  exact sub_le_iff_le_add.mp h

open Filter Topology

/-- Under a sublinear KL budget an exponentially unlikely reference event
has vanishing probability, even for a sequence of varying sample spaces. -/
theorem event_transfer_tendsto_zero {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    {μ ν : ∀ n, Measure (S n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    {A : ∀ n, Set (S n)} {m : ℕ → ℝ} {c : ℝ}
    (hA : ∀ᶠ n in atTop, MeasurableSet (A n))
    (hkl : ∀ᶠ n in atTop, klDiv (μ n) (ν n) ≠ ⊤)
    (hinfo : Tendsto (fun n => (klDiv (μ n) (ν n)).toReal / m n) atTop (𝓝 0))
    (hm : Tendsto m atTop atTop) (hc : 0 < c)
    (hν : ∀ᶠ n in atTop, (ν n).real (A n) ≤ exp (-(m n * c))) :
    Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0) := by
  have hu := (hinfo.add (tendsto_const_nhds.div_atTop hm (a := log 2))).div_const c
  rw [zero_add, zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hA, hkl, hm.eventually (eventually_gt_atTop 0), hν] with n hAn hk hn hνn

  rw [← add_div, div_div]
  exact (le_div_iff₀ (mul_pos hn hc)).mpr (event_transfer hAn hk hνn)

/-- Specialization of the asymptotic squeeze to the histogram scale. -/
theorem rate_transfer {p info : ℕ → ℝ} {δ : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, p n * (δ * (n : ℝ) ^ (1/3 : ℝ)) ≤ info n + log 2)
    (hi : Tendsto (fun n => info n / (n : ℝ) ^ (1/3 : ℝ)) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 0) := by
  have hm : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hu := (hi.add (tendsto_const_nhds.div_atTop hm (a := log 2))).div_const δ
  rw [zero_add, zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall hp) ?_
  filter_upwards [h, hm.eventually (eventually_gt_atTop 0)] with n hn hpos
  rw [← add_div, div_div, mul_comm _ δ]
  exact (le_div_iff₀ (mul_pos hδ hpos)).mpr hn

/-- Real liminf lower bound in eventual form, which also handles divergent risks. -/
theorem lower_tail_eventually {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    {μ : ∀ n, Measure (S n)} [∀ n, IsProbabilityMeasure (μ n)]
    {L : ∀ n, S n → ℝ} {B : ℝ} (hmeas : ∀ n, Measurable (L n))
    (hint : ∀ n, Integrable (L n) (μ n)) (hpos : ∀ n x, 0 ≤ L n x)
    (htail : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {x | L n x < B - ε}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, B - ε ≤ ∫ x, L n x ∂μ n := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (htail (ε/2) (half_pos hε))).mul_const (B - ε/2)
  filter_upwards [ht.eventually (lt_mem_nhds (show B - ε < (1-0)*(B-ε/2) by linarith))]
    with n hn
  let E := {x | L n x < B - ε/2}
  have hE : MeasurableSet E := measurableSet_lt (hmeas n) measurable_const
  have hlow : ∀ x, Eᶜ.indicator (fun _ => B - ε/2) x ≤ L n x := by
    intro x
    by_cases hx : x ∈ E
    · simpa [hx] using hpos n x
    · simpa [hx] using (le_of_not_gt (show ¬L n x < B - ε/2 from hx))
  have hi := integral_mono ((integrable_const _).indicator hE.compl) (hint n) hlow
  rw [integral_indicator_const _ hE.compl, smul_eq_mul, measureReal_compl hE, probReal_univ] at hi
  exact le_trans (le_of_lt hn) hi

end HistogramInfo
