module

public import RegularSecond.LineSpline.Ident
public import RegularSecond.LineSpline.Pilot

/-! # The tail of $\rho$ without the diagonal -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Spline (Bdd rowMean colMean allMean bdd_int mean_abs mean_sq core pairSum
  pairSum_abs tail_four mean_tail)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {f v e u g p : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {C T δ h x y : ℝ} {j : ℤ} {n : ℕ}
  {X : Fin n → ℝ}
namespace Shift

variable {a : ℝ}

def rho (a : ℝ) (f : ℝ → ℝ) (h : ℝ) (e : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  (∑ i, dev a e h (X i)) / n - ∫ x, f x * dev a e h x

def rhoOut (a : ℝ) (f : ℝ → ℝ) (h : ℝ) (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  rho a f h (fun x => linePilot k X x - f x) X - (∑ i, dq a k h (X i) (X i)) / (n:ℝ) ^ 2

theorem dev_sub (a : ℝ) (he : MemLp e 2 volume) (hu : MemLp u 2 volume) (h x : ℝ) :
    dev a (fun x => e x - u x) h x = dev a e h x - dev a u h x := by
  simp only [dev, avg, mass]
  rw [integral_sub (memLp_cell a he _ _) (memLp_cell a hu _ _)]; ring

theorem dev_smul (a : ℝ) (c : ℝ) (e : ℝ → ℝ) (h x : ℝ) : dev a (fun x => c * e x) h x = c * dev a e h x := by
  simp only [dev, avg, mass, integral_const_mul]; ring

theorem dev_sum (a : ℝ) {ι : Type*} (S : Finset ι) {β : ι → ℝ → ℝ} (H : ∀ i ∈ S, MemLp (β i) 2 volume)
    (h x : ℝ) : dev a (fun x => ∑ i ∈ S, β i x) h x = ∑ i ∈ S, dev a (β i) h x := by
  simp only [dev, avg, mass]
  rw [integral_finsetSum _ fun i hi => memLp_cell a (H i hi) _ _, Finset.sum_sub_distrib,
    Finset.sum_div]

variable (D : Dens U f v C) (K : Ker U δ k) (H : Proj U δ f p) (hδ : 0 < δ) (hh : 0 < h)
include D K H hδ

omit hδ in
theorem proj_law (x : ℝ) : p x = ∫ y, k x y ∂law f := by rw [H.eq K D.h1.sq, D.int_law]

/-- The row means of q. -/
theorem dq_rowMean (h x : ℝ) : rowMean (law f) (dq a k h) x = dev a p h x := by
  have hP := D.prob
  have hm := K.meas D.dom hδ
  set S := cell h a (bin h a x)
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using (volume_cell_ne_top _).lt_top⟩
  have i1 : Integrable (fun y => k x y) (law f) := bdd_int (K.meas_right D.dom x) (K.sup D.dom hδ x)
  have i2 : Integrable (Function.uncurry fun y z => k z y) ((law f).prod (volume.restrict S)) :=
    Integrable.of_bound (hm.comp measurable_swap).aestronglyMeasurable (4 / δ)
      (.of_forall fun q => K.sup D.dom hδ _ _)
  have i3 : Integrable (fun y => (∫ z in S, k z y) / h) (law f) := i2.integral_prod_left.div_const h
  change ∫ y, (k x y - (∫ z in S, k z y) / h) ∂law f = p x - (∫ z in S, p z) / h
  rw [integral_sub i1 i3, integral_div, integral_integral_swap i2, ← proj_law D K H]
  simp only [← proj_law D K H]

omit H hδ in
theorem pilot_dev (h x : ℝ) (X : Fin n → ℝ) : dev a (fun x => linePilot k X x - f x) h x =
    (∑ j, dq a k h x (X j)) / n - dev a f h x := by
  rw [dev_sub a (H1.sq (pilot_spl K X)) D.h1.sq]
  have e : linePilot k X = fun x => ∑ i, 1 / (n:ℝ) * k x (X i) := by
    ext x; rw [linePilot, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, dev_sum a _ fun i _ => (H1.sq (K.spl (X i))).const_mul _, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [dev_smul]; simp only [dq]; ring

variable (ha : Aligned U a)
include hh ha

/-- **Splitting.** -/
theorem rho_split (hn : 0 < n) (X : Fin n → ℝ) : rhoOut a f h k X =
    pairSum (core (law f) (dq a k h)) X / n ^ 2 -
      (∑ i, (rowMean (law f) (dq a k h) (X i) + colMean (law f) (dq a k h) (X i))) / n ^ 2 +
      ((∑ i, dev a (fun x => p x - f x) h (X i)) / n - ∫ x, dev a (fun x => p x - f x) h x ∂law f) +
      allMean (law f) (dq a k h) / n := by
  have hP := D.prob
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hB := dq_bdd K D.dom hδ hh ha D
  have hg : ∀ x, dev a (fun x => p x - f x) h x = rowMean (law f) (dq a k h) x - dev a f h x := fun x => by
    rw [dev_sub a (H1.sq H.spl) D.h1.sq, dq_rowMean D K H hδ]
  have i4 : Integrable (rowMean (law f) (dq a k h)) (law f) := bdd_int hB.row_meas hB.row_abs
  have hfd : MemLp (dev a f h) 2 volume := dev_memLp a hh D.h1.sq
  have i5 : Integrable (dev a f h) (law f) := by
    refine bdd_int (b := √(h * ∫ t, v t ^ 2)) (dev_meas a (D.h1.meas D.dom) h) fun x => ?_
    exact abs_le_sqrt (osc_sup D.dom D.h1 hh ha x)
  have h3 : ∫ x, dev a (fun x => p x - f x) h x ∂law f =
      allMean (law f) (dq a k h) - ∫ x, f x * dev a f h x := by
    simp only [hg]; rw [integral_sub i4 i5, D.int_law (dev a f h)]; rfl
  have h1 : (∑ i, dev a (fun x => linePilot k X x - f x) h (X i)) / n =
      (∑ i, ∑ j, dq a k h (X i) (X j)) / n ^ 2 - (∑ i, dev a f h (X i)) / n := by
    simp only [pilot_dev D K, Finset.sum_sub_distrib]
    rw [← Finset.sum_div, sub_div, div_div, ← pow_two]
  have i1 (j : Fin n) : Integrable fun x => 1 / (n:ℝ) * (f x * dq a k h x (X j)) :=
    (D.h1.sq.integrable_mul (dq_memLp K hh a (X j))).const_mul _
  have i2 : Integrable fun x => f x * dev a f h x := D.h1.sq.integrable_mul hfd
  have h2 : ∫ x, f x * dev a (fun x => linePilot k X x - f x) h x =
      (∑ j, colMean (law f) (dq a k h) (X j)) / n - ∫ x, f x * dev a f h x := by
    rw [Finset.sum_div]
    have e (j : Fin n) : colMean (law f) (dq a k h) (X j) / n =
        ∫ x, 1 / (n:ℝ) * (f x * dq a k h x (X j)) := by
      rw [integral_const_mul, colMean, D.int_law fun x => dq a k h x (X j)]; ring
    simp only [e]
    rw [← integral_finsetSum _ fun j _ => i1 j, ← integral_sub (integrable_finsetSum _ fun j _ => i1 j) i2]
    congr 1; ext x
    rw [pilot_dev D K, mul_sub, Finset.sum_div, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have h5 : ∑ i, dev a (fun x => p x - f x) h (X i) =
      ∑ i, rowMean (law f) (dq a k h) (X i) - ∑ i, dev a f h (X i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hg _
  rw [rhoOut, rho, h1, h2, h3, h5, Bdd.split (P := law f) hn X]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  field_simp
  ring

/-- **Tail.** -/
theorem rho_tail (h1 : δ ≤ 1) (hn : 0 < n) {t b R V s : ℝ} (ht : 0 < t)
    (hb : b = 7 * h / δ ^ 2) (hR : R = top v * (48 * h ^ 2 / δ ^ 3)) (hs : s = √(h * (196 * C * δ)))
    (hV : V = top v * (h ^ 2 * (196 * C * δ))) :
    sampleLaw f n {X | 2 * t + 3 * √R / n < |rhoOut a f h k X|} ≤
      ENNReal.ofReal (16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) /
        (n ^ 2) ^ 4 / t ^ 4) +
      ENNReal.ofReal ((4 * V ^ 2 / n ^ 2 + 12 * s ^ 2 * V / n ^ 3) / t ^ 4) := by
  have hP := D.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF := top_pos v
  have hQ := dq_bdd K D.dom hδ hh ha D
  rw [← hb, ← hR] at hQ
  have hcm : Measurable fun X : Fin n → ℝ => pairSum (core (law f) (dq a k h)) X := by
    unfold pairSum
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const
    · have h3 : Measurable fun Y : Fin n → ℝ => (Y i, Y j) := by fun_prop
      exact hQ.core_meas.comp h3
  have t1 := tail_four (μ := sampleLaw f n) (t := t)
    (U := fun X => pairSum (core (law f) (dq a k h)) X / n ^ 2)
    (B := 16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) / (n ^ 2) ^ 4)
    (hcm.div_const _).aemeasurable (by
      have := D.weak.isProbability_sample n
      refine bdd_int (b := (n * (n * (4 * b)) / n ^ 2) ^ 4) ((hcm.div_const _).pow_const 4) fun X => ?_
      rw [abs_pow, abs_div, abs_of_pos (by positivity : (0:ℝ) < n ^ 2)]
      exact pow_le_pow_left₀ (by positivity) (by gcongr; exact pairSum_abs hQ.core_abs X) 4) ht (by
      simp only [div_pow]
      rw [integral_div]
      gcongr
      exact hQ.core_four n)
  obtain ⟨w, hw, hw2⟩ := H.slope D hδ h1
  have hsup (x : ℝ) : |dev a (fun x => p x - f x) h x| ≤ s := by
    rw [hs]
    exact abs_le_sqrt ((osc_sup D.dom hw hh ha x).trans (mul_le_mul_of_nonneg_left hw2 hh.le))
  have hsq : ∫ x, dev a (fun x => p x - f x) h x ^ 2 ∂law f ≤ V := by
    rw [hV]
    exact (D.int_le (fun _ => sq_nonneg _) (dev_memLp a hh hw.sq).integrable_sq).trans
      (mul_le_mul_of_nonneg_left ((osc_sq D.dom hw hh ha).trans (mul_le_mul_of_nonneg_left hw2
        (by positivity))) hF.le)
  have t3 := mean_tail (P := law f) (dev_meas a (hw.meas D.dom) h) hsup hsq hn ht
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add t1 t3))
  intro X hlt
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hlt
  obtain ⟨h2, h3⟩ := hcon
  have hrow (x : ℝ) : |rowMean (law f) (dq a k h) x| ≤ √R :=
    abs_le_sqrt ((mean_sq (hQ.sec x) (hQ.sup x)).1.trans (hQ.row x))
  have hcol (x : ℝ) : |colMean (law f) (dq a k h) x| ≤ √R :=
    abs_le_sqrt ((mean_sq (hQ.swap.sec x) (hQ.swap.sup x)).1.trans (hQ.col x))
  have hall : |allMean (law f) (dq a k h)| ≤ √R := mean_abs hrow
  have h6 : |allMean (law f) (dq a k h) / n| ≤ √R / n := by rw [abs_div, abs_of_pos hn']; gcongr
  have h7 : |(∑ i, (rowMean (law f) (dq a k h) (X i) + colMean (law f) (dq a k h) (X i))) / (n:ℝ) ^ 2| ≤
      2 * √R / n := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < n ^ 2), div_le_iff₀ (by positivity)]
    refine (Spline.sum_abs_le (b := 2 * √R) (φ := fun x => rowMean (law f) (dq a k h) x +
      colMean (law f) (dq a k h) x) (fun x => (abs_add_le _ _).trans (by linarith [hrow x, hcol x])) X).trans_eq ?_
    field_simp
  rw [rho_split D K H hδ hh ha hn X] at hlt
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp h7
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp h6
  have e : 3 * √R / (n:ℝ) = 2 * √R / n + √R / n := by ring
  rw [e] at hlt
  refine absurd hlt (not_lt.mpr (abs_le.mpr ⟨?_, ?_⟩)) <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

end Shift

variable (D : Dens U f v C) (K : Ker U δ k) (H : Proj U δ f p) (hδ : 0 < δ) (hh : 0 < h)
include D K H hδ

omit hδ in
theorem proj_law (x : ℝ) : p x = ∫ y, k x y ∂law f :=
  Shift.proj_law D K H x

theorem dq_rowMean (h x : ℝ) : rowMean (law f) (dq k h) x = dev p h x :=
  Shift.dq_rowMean (a := 0) D K H hδ h x

omit H hδ in
theorem pilot_dev (h x : ℝ) (X : Fin n → ℝ) : dev (fun x => linePilot k X x - f x) h x =
    (∑ j, dq k h x (X j)) / n - dev f h x :=
  Shift.pilot_dev (a := 0) D K h x X

include hh

theorem rho_split (hn : 0 < n) (X : Fin n → ℝ) : rhoOut f h k X =
    pairSum (core (law f) (dq k h)) X / n ^ 2 -
      (∑ i, (rowMean (law f) (dq k h) (X i) + colMean (law f) (dq k h) (X i))) / n ^ 2 +
      ((∑ i, dev (fun x => p x - f x) h (X i)) / n - ∫ x, dev (fun x => p x - f x) h x ∂law f) +
      allMean (law f) (dq k h) / n :=
  Shift.rho_split D K H hδ hh (Or.inl rfl : Aligned U 0) hn X

theorem rho_tail (h1 : δ ≤ 1) (hn : 0 < n) {t b R V s : ℝ} (ht : 0 < t)
    (hb : b = 7 * h / δ ^ 2) (hR : R = top v * (48 * h ^ 2 / δ ^ 3)) (hs : s = √(h * (196 * C * δ)))
    (hV : V = top v * (h ^ 2 * (196 * C * δ))) :
    sampleLaw f n {X | 2 * t + 3 * √R / n < |rhoOut f h k X|} ≤
      ENNReal.ofReal (16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) /
        (n ^ 2) ^ 4 / t ^ 4) +
      ENNReal.ofReal ((4 * V ^ 2 / n ^ 2 + 12 * s ^ 2 * V / n ^ 3) / t ^ 4) :=
  Shift.rho_tail D K H hδ hh (Or.inl rfl : Aligned U 0) h1 hn ht hb hR hs hV

end OracleCount.RegularSecond.LineSpline
