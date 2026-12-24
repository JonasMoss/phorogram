module

public import EqualSpacing.Cyclic
public import EqualSpacing.Hit
import Mathlib.Tactic

/-! # Equal gaps sweep the most

`swept_le` is Proposition 2 of the note: for every B of finite measure the mean length of the swept
set, with a geometric number of steps and averaged over the starting points, is largest for equal
gaps. -/

open MeasureTheory ProbabilityTheory Finset FourierTransform Complex
open scoped ComplexConjugate
noncomputable section
@[expose] public section
namespace OracleCount.EqualSpacing

variable {B : Set ℝ} {q : ℝ}

theorem memLp_two {f : ℝ → ℝ} (hf : Integrable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine (hf.bdd_mul hf.aestronglyMeasurable (.of_forall hC)).congr (.of_forall fun x => ?_)
  simp [sq]

/-- What is left of f after one step to k is taken away: f - q K_g k. -/
def rest (q g : ℝ) (f k : ℝ → ℝ) (x : ℝ) : ℝ := f x - q * smooth g k x

section
variable {f k : ℝ → ℝ} {g : ℝ}

theorem integrable_rest (hf : Integrable f) (hk : Measurable k) (hk' : Integrable k) :
    Integrable (rest q g f k) := hf.sub ((integrable_smooth hk hk' g).const_mul q)

theorem integral_rest (hf : Integrable f) (hk : Measurable k) (hk' : Integrable k) :
    ∫ x, rest q g f k x = (∫ x, f x) - q * ∫ x, k x := by
  simp only [rest]
  rw [integral_sub hf ((integrable_smooth hk hk' g).const_mul q), integral_const_mul,
    integral_smooth hk hk']

theorem norm_rest_le (hq : 0 ≤ q) (hf : ∀ x, ‖f x‖ ≤ 1) (hk : ∀ x, ‖k x‖ ≤ 1) (x : ℝ) :
    ‖rest q g f k x‖ ≤ 1 + q := by
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (.of_forall fun y => hk (x + √g * y))
  rw [probReal_univ, mul_one] at h
  refine (norm_sub_le _ _).trans (add_le_add (hf x) ?_)
  rw [norm_mul, Real.norm_of_nonneg hq]
  exact mul_le_of_le_one_right hq h

/-- With s = (2πξ)²/2 the transform is f̂ - e^{-(s g - log q)} k̂. -/
theorem ft_rest (hq : 0 < q) (hg : 0 ≤ g) (hf : Integrable f) (hk : Measurable k)
    (hk' : Integrable k) (ξ : ℝ) :
    𝓕 (fun x => (rest q g f k x : ℂ)) ξ = 𝓕 (fun x => (f x : ℂ)) ξ -
      Real.exp (-((2 * Real.pi * ξ) ^ 2 / 2 * g - Real.log q)) * 𝓕 (fun x => (k x : ℂ)) ξ := by
  have h1 : Real.exp (-((2 * Real.pi * ξ) ^ 2 / 2 * g - Real.log q)) =
      q * Real.exp (-((2 * Real.pi * ξ) ^ 2 * g / 2)) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hq]
    ring_nf
  have h2 : Integrable fun x => (smooth g k x : ℂ) := (integrable_smooth hk hk' g).ofReal
  rw [h1, ofReal_mul, mul_assoc, ← ft_smooth hk hk' hg]
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  have hb : ∀ {u : ℝ → ℂ}, Integrable u →
      Integrable fun x : ℝ => cexp (↑(-2 * Real.pi * x * ξ) * I) * u x := fun hu =>
    hu.bdd_mul (c := 1) (by fun_prop) (.of_forall fun p => (norm_exp_ofReal_mul_I _).le)
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_sub (hb hf.ofReal) ((hb h2).const_mul _))
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [rest]
  push_cast
  ring

end

theorem re_sub_mul_conj (c : ℝ) (z : ℂ) : ((z - c * z) * conj z).re = (1 - c) * normSq z := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

/-- Proposition 2 of the note. The gaps are g 0, g 1, ... with period n and mean ḡ, the number m of
steps has P(m = k) = (1-q) q^k, and B is any measurable set of finite length. The mean over the n
starting points i of the expected length of (B - S_0) ∪ ... ∪ (B - S_m) is at most its value for the
walk whose gaps are all ḡ. -/
theorem swept_le {n : ℕ} (hn : 0 < n) {g : ℕ → ℝ} (h0 : ∀ i, 0 ≤ g i)
    (hg : Function.Periodic g n) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {B : Set ℝ}
    (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) :
    (∑ i ∈ range n, ∑' m, (1 - q) * q ^ m * meanSwept B fun j : Fin m => g (i + j)) / n ≤
      ∑' m, (1 - q) * q ^ m * meanSwept B fun _ : Fin m => (∑ i ∈ range n, g i) / n := by
  set b := (∑ i ∈ range n, g i) / n with hb
  have hb0 : 0 ≤ b := div_nonneg (sum_nonneg fun i _ => h0 i) (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℕ → ℝ → ℝ := fun i => hit B q fun j => g (i + j) with hh
  set r : ℝ → ℝ := hit B q fun _ => b with hr
  have hnorm : ∀ u x, ‖hit B q u x‖ ≤ 1 := fun u x => by
    rw [Real.norm_of_nonneg (hit_nonneg hq hq1 u x)]; exact hit_le_one hq hq1 u x
  have hP := fun u => hit_props hq hq1 hB hB' u
  -- the functions e
  set e : ℕ → ℝ → ℝ := fun i => rest q (g i) (h i) (h (i + 1)) with he
  set d : ℝ → ℝ := rest q b r r with hd
  have he0 : ∀ i x, x ∉ B → e i x = 0 := fun i x hx => by
    have h1 := hit_step hq hq1 hB (fun j => g (i + j)) hx
    have h2 : (fun j => g (i + (j + 1))) = fun j => g (i + 1 + j) := by
      funext j; congr 1; omega
    simp only [add_zero, h2] at h1
    exact sub_eq_zero.2 h1
  have hd0 : ∀ x, x ∉ B → d x = 0 := fun x hx =>
    sub_eq_zero.2 (hit_step hq hq1 hB (fun _ => b) hx)
  have hone : ∀ (u : ℕ → ℝ) (f : ℝ → ℝ), (∀ x, x ∉ B → f x = 0) →
      ∫ x, f x * hit B q u x = ∫ x, f x := fun u f hf => by
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ B
    · simp [hit_mem hq hq1 u hx]
    · simp [hf x hx]
  have hei : ∀ i, Integrable (e i) := fun i => integrable_rest (hP _).2 (hP _).1 (hP _).2
  have hdi : Integrable d := integrable_rest (hP _).2 (hP _).1 (hP _).2
  have he2 : ∀ i, MemLp (e i) 2 := fun i =>
    memLp_two (hei i) (norm_rest_le hq.le (hnorm _) (hnorm _))
  have hd2 : MemLp d 2 := memLp_two hdi (norm_rest_le hq.le (hnorm _) (hnorm _))
  have h2 : ∀ u, MemLp (hit B q u) 2 := fun u => memLp_two (hP u).2 (hnorm u)
  have p1 := fun i => integral_mul_eq (hei i) (he2 i) (hP fun _ => b).2 (h2 _)
  have p2 := fun i => integral_mul_eq (hei i) (he2 i) (hP fun j => g (i + j)).2 (h2 _)
  have p3 := integral_mul_eq hdi hd2 (hP fun _ => b).2 (h2 _)
  simp only [hone _ _ (he0 _), hone _ _ hd0] at p1 p2 p3
  have hper : h n = h 0 := by
    simp only [hh]
    congr 1
    funext j
    rw [zero_add, add_comm]; exact hg j
  -- the inequality at each frequency
  have key : ∑ i ∈ range n, ∫ x, e i x ≤ n * ∫ x, d x := by
    have p4 : ∀ i, Integrable fun ξ => 2 * (𝓕 (fun x => (e i x : ℂ)) ξ *
            conj (𝓕 (fun x => (r x : ℂ)) ξ)).re -
          (𝓕 (fun x => (e i x : ℂ)) ξ * conj (𝓕 (fun x => (h i x : ℂ)) ξ)).re :=
      fun i => ((p1 i).1.const_mul 2).sub (p2 i).1
    have e1 : ∑ i ∈ range n, ∫ x, e i x =
        ∫ ξ, ∑ i ∈ range n, (2 * (𝓕 (fun x => (e i x : ℂ)) ξ *
            conj (𝓕 (fun x => (r x : ℂ)) ξ)).re -
          (𝓕 (fun x => (e i x : ℂ)) ξ * conj (𝓕 (fun x => (h i x : ℂ)) ξ)).re) := by
      rw [integral_finsetSum _ fun i _ => p4 i]
      refine sum_congr rfl fun i _ => ?_
      refine Eq.trans ?_ (integral_sub ((p1 i).1.const_mul 2) (p2 i).1).symm
      rw [integral_const_mul, ← (p1 i).2, ← (p2 i).2]
      ring
    rw [e1, p3.2, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i _ => p4 i) (p3.1.const_mul _) fun ξ => ?_
    dsimp only
    have hlog := Real.log_nonpos hq.le hq1.le
    have hs : 0 ≤ (2 * Real.pi * ξ) ^ 2 / 2 := by positivity
    have c := cyclic_le hn (x := fun i => (2 * Real.pi * ξ) ^ 2 / 2 * g i - Real.log q)
      (fun i => by have := mul_nonneg hs (h0 i); linarith)
      (v := fun i => 𝓕 (fun x => (h i x : ℂ)) ξ) (by simp only [hper])
      (𝓕 (fun x => (r x : ℂ)) ξ)
    have hmean : (∑ i ∈ range n, ((2 * Real.pi * ξ) ^ 2 / 2 * g i - Real.log q)) / n =
        (2 * Real.pi * ξ) ^ 2 / 2 * b - Real.log q := by
      rw [sum_sub_distrib, ← mul_sum, hb]
      simp only [sum_const, card_range, nsmul_eq_mul]
      field_simp
    rw [hmean] at c
    have f1 : ∀ i, 𝓕 (fun x => (e i x : ℂ)) ξ = _ := fun i =>
      ft_rest hq (h0 i) (hP _).2 (hP _).1 (hP _).2 ξ
    have f2 : 𝓕 (fun x => (d x : ℂ)) ξ = _ :=
      ft_rest hq hb0 (hP _).2 (hP _).1 (hP _).2 ξ
    simp only [f1, f2]
    refine c.trans_eq ?_
    congr 1
    exact (re_sub_mul_conj _ _).symm
  -- back to the lengths
  have hsum : ∑ i ∈ range n, ∫ x, e i x = (1 - q) * ∑ i ∈ range n, ∫ x, h i x := by
    have h1 : ∀ i, ∫ x, e i x = (∫ x, h i x) - q * ∫ x, h (i + 1) x := fun i =>
      integral_rest (hP _).2 (hP _).1 (hP _).2
    have h3 : ∑ i ∈ range n, ∫ x, h (i + 1) x = ∑ i ∈ range n, ∫ x, h i x := by
      have h4 := sum_range_succ (fun i => ∫ x, h i x) n
      rw [sum_range_succ', hper] at h4
      exact add_right_cancel h4
    rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, ← mul_sum, h3]
    ring
  have hdd : ∫ x, d x = (1 - q) * ∫ x, r x := by
    rw [hd, integral_rest (hP _).2 (hP _).1 (hP _).2]
    ring
  rw [hsum, hdd, mul_left_comm] at key
  have key2 := le_of_mul_le_mul_left key (by linarith : 0 < 1 - q)
  rw [div_le_iff₀' hn']
  simpa only [hh, hr, integral_hit hq hq1 hB hB'] using key2

end OracleCount.EqualSpacing
