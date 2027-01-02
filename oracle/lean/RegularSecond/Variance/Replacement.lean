module

public import RegularSecond.LineFormula.Far

/-! # The effect of replacing one observation

Removing an observation from an overfull bin only helps. For an underfull
bin the observed frequency is bounded by its true probability. This bounds
the sum of the squared positive influences directly by the observed loss
and a diagonal term. No maximal bound over intervals is needed. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Influence

variable {n : ℕ} {f : ℝ → ℝ} {h a F : ℝ}

def resid (f : ℝ → ℝ) (h a : ℝ) (X : Fin n → ℝ) (j : ℤ) :=
  (count h a X j : ℝ) / (n*h) - mass f h a j / h

theorem mass_bound (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hh : 0 < h) (j : ℤ) :
    mass f h a j ≤ F*h := by
  have hu : IntegrableOn (fun _ => F) (cell h a j) :=
    integrableOn_const (by unfold cell; exact measure_Ioc_lt_top.ne)
  refine (setIntegral_mono_on hf.integrable.integrableOn hu (measurableSet_cell _ _ _)
    (fun x _ => hF x)).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, cell, Real.volume_real_Ioc_of_le (by linarith)]; ring

private theorem count_update (h a : ℝ) (X : Fin n → ℝ) (i : Fin n) (y : ℝ) (j : ℤ) :
    (count h a (Function.update X i y) j : ℝ) =
    (count h a X j : ℝ) + (if j = bin h a y then 1 else 0) -
      (if j = bin h a (X i) then 1 else 0) := by
  rw [count_eq_sum, count_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => if bin h a (X k) = j then (1:ℝ) else 0) (Finset.mem_univ i)]
  simp only [Function.update_self, @eq_comm ℤ (bin h a y) j, @eq_comm ℤ (bin h a (X i)) j]
  have hs : ∑ k ∈ Finset.univ.erase i, (if bin h a (Function.update X i y k) = j then (1:ℝ) else 0) =
      ∑ k ∈ Finset.univ.erase i, (if bin h a (X k) = j then (1:ℝ) else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hs]; ring

theorem change_le (hf : WeakDensity f) (hn : 0 < n) (hh : 0 < h)
    (X : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    loss f h a (Function.update X i y) - loss f h a X ≤
      2 / (n:ℝ) * (resid f h a X (bin h a y) - resid f h a X (bin h a (X i)) + 1/(n*h)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [loss_eq hh hf.sq, loss_eq hh hf.sq, add_sub_add_left_eq_sub]
  let r := resid f h a X
  set u := bin h a y
  set v := bin h a (X i)
  let A := 2/(n:ℝ)*r u + 1/((n:ℝ)^2*h)
  let B := 2/(n:ℝ)*r v - 1/((n:ℝ)^2*h)
  have hl := (noise_eq_tsum (a := a) hh hf.sq (Function.update X i y)).sub
    (noise_eq_tsum (a := a) hh hf.sq X)
  have hu := (hasSum_ite_eq u A).sub (hasSum_ite_eq v B)
  have eq : A - B = 2 / (n:ℝ) * (r u - r v + 1/(n*h)) := by
    unfold A B; field_simp; ring
  rw [← eq]
  refine hasSum_le (fun j => ?_) hl hu
  simp only [count_update, u, v, A, B, r, resid]
  split_ifs with hy hx hx
  · rw [← hy, ← hx]
    field_simp; nlinarith
  · rw [← hy]
    field_simp; exact le_of_eq (by ring)
  · rw [← hx]
    field_simp; exact le_of_eq (by ring)
  · simp

private theorem remove (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 ≤ F)
    (hn : 0 < n) (hh : 0 < h) (X : Fin n → ℝ) :
    ∑ i, max (-resid f h a X (bin h a (X i))) 0 ^ 2 ≤ n * F * noise f h a X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine hasSum_le (fun j => ?_) (hasSum_count h a X fun j => max (-resid f h a X j) 0 ^ 2)
    ((noise_eq_tsum hh hf.sq X).mul_left (n*F))
  change _ ≤ n*F * (h * resid f h a X j ^ 2)
  rcases le_total (resid f h a X j) 0 with r|r
  · rw [max_eq_left (by linarith : 0 ≤ -resid f h a X j), neg_sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [resid, sub_nonpos, div_le_div_iff₀ (by positivity) hh] at r
    refine le_of_mul_le_mul_right ?_ hh
    calc _ ≤ mass f h a j * (n*h) := r
      _ ≤ (F*h) * (n*h) := by gcongr; exact mass_bound hf hF hh j
      _ = _ := by ring
  · rw [max_eq_right (neg_nonpos.mpr r), zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

private theorem insert (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hh : 0 < h)
    (X : Fin n → ℝ) (i : Fin n) :
    Integrable (fun Y => resid f h a X (bin h a (Y i)) ^ 2) (sampleLaw f n) ∧
    ∫ Y, resid f h a X (bin h a (Y i)) ^ 2 ∂sampleLaw f n ≤ F * noise f h a X := by
  have hu : Measurable fun x => resid f h a X (bin h a x) ^ 2 :=
    measurable_step h a fun j => resid f h a X j ^ 2
  constructor
  · have := hf.isProbability_sample n
    refine Integrable.of_bound (hu.comp (measurable_pi_apply i)).aestronglyMeasurable
      ((n / ((n:ℝ)*h) + 1/h)^2) (ae_of_all _ fun Y => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    unfold resid
    have hl := density_mass_nonneg_weak hf h a (bin h a (Y i))
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (count h a X (bin h a (Y i)):ℝ) / (n*h)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ mass f h a (bin h a (Y i)) / h)]
    gcongr
    · exact count_le _ _ _ _
    · exact density_mass_le_one_weak hf _ _ _
  · rw [integral_eval_weak hf hu, noise, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hf.nonneg x) (sq_nonneg _))
      (((memLp_hist hh X).sub (memLp_avg hh hf.sq)).integrable_sq.const_mul F) ?_
    exact ae_of_all _ fun x => mul_le_mul_of_nonneg_right (hF x) (sq_nonneg _)

/-- Squared positive change at one replacement. -/
def cost (T : (Fin n → ℝ) → ℝ) (i : Fin n) (X Y : Fin n → ℝ) :=
  max (T (Function.update X i (Y i)) - T X) 0 ^ 2

private theorem square_plus {r x y z e t : ℝ} (hr : 0 ≤ r)
    (ht : t ≤ r * (x - y + z) + e) :
    max t 0 ^2 ≤ 4 * r^2 * (x^2 + max (-y) 0 ^ 2 + z^2) + 4 * e^2 := by
  by_cases h : t ≤ 0
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]; positivity
  rw [max_eq_left (le_of_not_ge h)]
  let b := max (-y) 0
  have ht' : t ≤ r*x + r*b + (r*z + e) :=
    ht.trans (by linarith [mul_le_mul_of_nonneg_left (show -y ≤ b from le_max_left _ _) hr])
  calc
    _ ≤ (r*x + r*b + (r*z + e))^2 := by gcongr; linarith
    _ ≤ _ := by
      change _ ≤ 4 * r^2 * (x^2 + b^2 + z^2) + 4 * e^2
      nlinarith only [sq_nonneg (r*x + r*b - (r*z + e)), sq_nonneg (r*x - r*b), sq_nonneg (r*z-e)]

/-- Use a grid within ε of the least loss. The same grid is used for
all replacements of this sample, with no measurable choice required. -/
theorem total (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 ≤ F)
    (hn : 0 < n) (hh : 0 < h) {T : (Fin n → ℝ) → ℝ}
    (hle : ∀ Y, T Y ≤ loss f h a Y) {X : Fin n → ℝ} {ε : ℝ}
    (hnear : loss f h a X ≤ T X + ε) :
    ∑ i, ∫ Y, cost T i X Y ∂sampleLaw f n ≤
      32 * F * loss f h a X / n + 16 / ((n:ℝ)^3 * h^2) + 4 * n * ε^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have := hf.isProbability_sample n
  let c := 4 * (2/(n:ℝ))^2
  let D := 1/((n:ℝ)*h)
  let b (i : Fin n) := max (-resid f h a X (bin h a (X i))) 0 ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have bound (i : Fin n) : ∫ Y, cost T i X Y ∂sampleLaw f n ≤
      c * (F * noise f h a X + b i + D^2) + 4*ε^2 := by
    obtain ⟨hi,hb⟩ := insert (a := a) hf hF hh X i
    have H := ((((hi.add (integrable_const (b i))).add (integrable_const (D^2))).const_mul c).add
      (integrable_const (4*ε^2)))
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) H
      (ae_of_all _ fun Y => ?_)) ?_
    · apply square_plus (by positivity)
      linarith only [hle (Function.update X i (Y i)),hnear,change_le (a := a) hf hn hh X i (Y i)]
    · rw [integral_add' ((hi.add (integrable_const (b i))).add
        (integrable_const (D^2)) |>.const_mul c) (integrable_const _), integral_const_mul,
        integral_add' (hi.add (integrable_const _)) (integrable_const _),
        integral_add' hi (integrable_const _)]
      simp only [integral_const,probReal_univ,one_smul]
      gcongr
  refine le_trans (Finset.sum_le_sum (fun i _ => bound i)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : ∑ i, b i ≤ n*F*noise f h a X := remove hf hF hF0 hn hh X
  have hl : noise f h a X ≤ loss f h a X := by rw [loss_eq hh hf.sq]; exact le_add_of_nonneg_left (bias_nonneg f h a)
  calc
    _ ≤ c * (n * (F * loss f h a X) + n*F*loss f h a X + n*D^2) + n*(4*ε^2) := by
      have hw := hs.trans (mul_le_mul_of_nonneg_left hl (by positivity))
      gcongr
    _ = _ := by unfold c D; field_simp; ring

end OracleCount.RegularSecond.Influence
