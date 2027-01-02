module

public import RegularSecond.LineSpline.Dq
public import RegularSecond.Shared.Loss

/-! # The criteria are the loss, a common term, and two small terms -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v e u g : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {C δ h x y : ℝ} {j : ℤ} {n : ℕ} {X : Fin n → ℝ}

theorem hist_pair_at (b : ℝ) (hh : 0 < h) (X : Fin n → ℝ) (he : MemLp e 2 volume) :
    ∫ x, hist h b X x * e x = (∑ i, avg e h b (X i)) / n := by
  have hi : Integrable fun x => hist h b X x * e x := (memLp_hist hh X).integrable_mul he
  have h1 := hasSum_cells (a := b) hh hi
  have h2 := hasSum_count h b X fun j => mass e h b j / (n * h)
  refine (h1.unique ?_).trans (b := ∑ i, mass e h b (bin h b (X i)) / (n * h)) ?_
  · convert h2 using 1
    ext j
    simp only [hist]
    rw [setIntegral_step hh fun j x => count h b X j / (n * h) * e x, integral_const_mul, mass]; ring
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [avg, div_div, mul_comm]

theorem hist_pair (hh : 0 < h) (X : Fin n → ℝ) (he : MemLp e 2 volume) :
    ∫ x, hist h 0 X x * e x = (∑ i, avg e h 0 (X i)) / n :=
  hist_pair_at 0 hh X he

/-- $\rho$ for an error function e. -/
def rho (f : ℝ → ℝ) (h : ℝ) (e : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  (∑ i, dev e h (X i)) / n - ∫ x, f x * dev e h x

def cross (f : ℝ → ℝ) (h : ℝ) (e : ℝ → ℝ) : ℝ := ∫ x, dev f h x * dev e h x

theorem cross_eq (hh : 0 < h) (hf : MemLp f 2 volume) (he : MemLp e 2 volume) :
    cross f h e = ∫ x, f x * dev e h x := by
  have h1 := step_orth (a := 0) hh (G := fun j => mass f h 0 j / h) (memLp_avg hh hf) he
  have i1 : Integrable fun x => f x * dev e h x := hf.integrable_mul (dev_memLp hh he)
  have i2 : Integrable fun x => avg f h 0 x * dev e h x := (memLp_avg hh hf).integrable_mul (dev_memLp hh he)
  have h2 : ∫ x, avg f h 0 x * dev e h x = 0 := h1
  rw [← sub_zero (∫ x, f x * dev e h x), ← h2, ← integral_sub i1 i2, cross]
  congr 1; ext x; simp only [dev]; ring

/-- The common term. -/
def base (f g : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  (∫ x, (g x ^ 2 - f x ^ 2)) - 2 * ((∑ i, (g (X i) - f (X i))) / n)

theorem sum_dev (e : ℝ → ℝ) (h : ℝ) (X : Fin n → ℝ) :
    (∑ i, dev e h (X i)) / n = (∑ i, e (X i)) / n - (∑ i, avg e h 0 (X i)) / n := by
  simp only [dev, Finset.sum_sub_distrib]; ring

/-- **The plain criterion.** -/
theorem crit_eq (hh : 0 < h) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (X : Fin n → ℝ) :
    ∫ x, (hist h 0 X x - g x) ^ 2 = loss f h 0 X + base f g X + 2 * cross f h (fun x => g x - f x) +
      2 * rho f h (fun x => g x - f x) X := by
  set e : ℝ → ℝ := fun x => g x - f x with hed
  have he : MemLp e 2 volume := hg.sub hf
  have hH := memLp_hist (a := 0) hh X
  rw [cross_eq hh hf he, rho, loss]
  have i1 : Integrable fun x => (hist h 0 X x - f x) ^ 2 := (hH.sub hf).integrable_sq
  have i2 : Integrable fun x => g x ^ 2 - f x ^ 2 := hg.integrable_sq.sub hf.integrable_sq
  have i3 : Integrable fun x => hist h 0 X x * e x := hH.integrable_mul he
  have i4 : Integrable fun x => (hist h 0 X x - f x) ^ 2 + (g x ^ 2 - f x ^ 2) := i1.add i2
  have h1 : ∫ x, (hist h 0 X x - g x) ^ 2 =
      (∫ x, (hist h 0 X x - f x) ^ 2) + (∫ x, (g x ^ 2 - f x ^ 2)) - 2 * ∫ x, hist h 0 X x * e x := by
    rw [← integral_add i1 i2, ← integral_const_mul, ← integral_sub i4 (i3.const_mul 2)]
    congr 1; ext x; simp only [hed]; ring
  rw [h1, hist_pair hh X he, sum_dev, base]
  ring

/-- The common term of the version without the diagonal. -/
def baseOut (f g : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  2 / (n:ℝ) ^ 2 * (∑ i, k (X i) (X i)) - (∫ x, f x ^ 2) - 2 * ((∑ i, (g (X i) - f (X i))) / n)

/-- $\rho$ without the diagonal. -/
def rhoOut (f : ℝ → ℝ) (h : ℝ) (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  rho f h (fun x => linePilot k X x - f x) X - (∑ i, dq k h (X i) (X i)) / (n:ℝ) ^ 2

theorem pilot_avg (hk : ∀ y, MemLp (fun x => k x y) 2 volume) (h x : ℝ) (X : Fin n → ℝ) :
    avg (linePilot k X) h 0 x = (∑ j, avg (fun z => k z (X j)) h 0 x) / n := by
  simp only [avg, mass, linePilot]
  rw [integral_div, integral_finsetSum _ fun i _ => memLp_cell (hk (X i)) _ _, ← Finset.sum_div]
  ring

/-- **The criterion without the diagonal.** -/
theorem critOut_eq (hh : 0 < h) (hf : MemLp f 2 volume) (hk : ∀ y, MemLp (fun x => k x y) 2 volume)
    (hg : MemLp (linePilot k X) 2 volume) :
    (∫ x, hist h 0 X x ^ 2) - 2 / (n:ℝ) ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i,
      avg (fun u => k u (X j)) h 0 (X i) = loss f h 0 X + baseOut f (linePilot k X) k X +
        2 * cross f h (fun x => linePilot k X x - f x) + 2 * rhoOut f h k X := by
  set g := linePilot k X with hgd
  set e : ℝ → ℝ := fun x => g x - f x with hed
  have he : MemLp e 2 volume := hg.sub hf
  have hH := memLp_hist (a := 0) hh X
  have h1 := crit_eq hh hf hg X
  have i1 : Integrable fun x => hist h 0 X x ^ 2 := hH.integrable_sq
  have i2 : Integrable fun x => hist h 0 X x * g x := hH.integrable_mul hg
  have i3 : Integrable fun x => g x ^ 2 := hg.integrable_sq
  have i4 : Integrable fun x => hist h 0 X x ^ 2 - 2 * (hist h 0 X x * g x) := i1.sub (i2.const_mul 2)
  have h2 : ∫ x, (hist h 0 X x - g x) ^ 2 =
      (∫ x, hist h 0 X x ^ 2) - 2 * (∫ x, hist h 0 X x * g x) + ∫ x, g x ^ 2 := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul 2), ← integral_add i4 i3]
    congr 1; ext x; ring
  have h3 : ∑ i, ∑ j ∈ Finset.univ.erase i, avg (fun u => k u (X j)) h 0 (X i) =
      (∑ i, ∑ j, avg (fun u => k u (X j)) h 0 (X i)) - ∑ i, avg (fun u => k u (X i)) h 0 (X i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_erase_eq_sub (Finset.mem_univ i)
  have h4 : ∫ x, hist h 0 X x * g x = (∑ i, ∑ j, avg (fun u => k u (X j)) h 0 (X i)) / (n:ℝ) ^ 2 := by
    rw [hist_pair hh X hg]
    simp only [hgd, pilot_avg hk]
    rw [← Finset.sum_div, div_div, ← pow_two]
  have h5 : ∑ i, dq k h (X i) (X i) =
      (∑ i, k (X i) (X i)) - ∑ i, avg (fun u => k u (X i)) h 0 (X i) := by
    rw [← Finset.sum_sub_distrib]; rfl
  have h6 : base f g X = (∫ x, g x ^ 2) - (∫ x, f x ^ 2) - 2 * ((∑ i, (g (X i) - f (X i))) / n) := by
    rw [base, integral_sub i3 hf.integrable_sq]
  rw [h2, h4, h6] at h1
  rw [h3, rhoOut, h5, baseOut]
  linear_combination h1

end OracleCount.RegularSecond.LineSpline
