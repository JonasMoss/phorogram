module
public import RegularSecond.LineSpline.Rho
public import RegularSecond.Shared.Risk

/-! # The mean plain score after subtracting the loss and a common term

The score depends on the same sample as the histogram. In the pair
sum the n diagonal pairs and the n(n−1) off-diagonal pairs contribute
different means. Both contributions are kept in the exact identity. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {f f' v p : ℝ → ℝ} {C c η h δ : ℝ} {n m : ℕ} {k : ℝ → ℝ → ℝ}
open ProbabilityTheory
open Spline (Bdd rowMean allMean bdd_int)

/-- The deterministic part of the plain criterion minus loss. The
subtracted term is the same for all candidate resolutions. -/
def drift (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (n m : ℕ) : ℝ :=
  ∫ X, lineCrit k m X - lossAt f m X - base f (linePilot k X) X ∂sampleLaw f n

private theorem pair_int (D : LineSpline.Dens U f v C) {q : ℝ → ℝ → ℝ} {B R : ℝ}
    (H : Bdd (law f) q B R) {i j : Fin n} (hij : i ≠ j) :
    ∫ X, q (X i) (X j) ∂sampleLaw f n = allMean (law f) q := by
  have := D.prob
  have hs := D.weak.isProbability_sample n
  have hind : IndepFun (fun X : Fin n → ℝ => X i) (fun X => X j) (sampleLaw f n) :=
    (iIndepFun_pi (μ := fun _ : Fin n => law f) (X := fun _ x => x)
      fun _ => aemeasurable_id).indepFun hij
  have hm : (sampleLaw f n).map (fun X => (X i, X j)) = (law f).prod (law f) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp hind]
    congr 1
    · exact (measurePreserving_eval (fun _ : Fin n => law f) i).map_eq
    · exact (measurePreserving_eval (fun _ : Fin n => law f) j).map_eq
  have hi : Integrable (Function.uncurry q) ((law f).prod (law f)) :=
    Integrable.of_bound H.meas.aestronglyMeasurable B (.of_forall fun x => H.sup x.1 x.2)
  calc _ = ∫ z, Function.uncurry q z ∂(sampleLaw f n).map (fun X => (X i, X j)) := by
          rw [integral_map (by fun_prop) H.meas.aestronglyMeasurable]
          rfl
       _ = _ := by rw [hm, integral_prod _ hi]; rfl

private theorem pair_i (D : LineSpline.Dens U f v C) {q : ℝ → ℝ → ℝ} {B R : ℝ}
    (H : Bdd (law f) q B R) (i j : Fin n) : Integrable (fun X => q (X i) (X j)) (sampleLaw f n) := by
  have := D.weak.isProbability_sample n
  have hm : Measurable (fun X : Fin n → ℝ => q (X i) (X j)) :=
    H.meas.comp (f := fun X : Fin n → ℝ => (X i, X j)) (by fun_prop)
  exact Integrable.of_bound hm.aestronglyMeasurable B (.of_forall fun X => H.sup (X i) (X j))

private theorem pair_average (D : LineSpline.Dens U f v C) {q : ℝ → ℝ → ℝ} {B R : ℝ}
    (H : Bdd (law f) q B R) (hn : 0 < n) :
    (∫ X, (∑ i, ∑ j, q (X i) (X j)) / (n:ℝ)^2 ∂sampleLaw f n) =
      (∫ x, f x * q x x) / n + allMean (law f) q - allMean (law f) q / n := by
  have := D.weak.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e1 (i : Fin n) : ∑ j, ∫ X, q (X i) (X j) ∂sampleLaw f n =
      (∫ x, f x * q x x) + (n - 1) * allMean (law f) q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · exact integral_eval_weak D.weak (u := fun x => q x x)
        (H.meas.comp (measurable_id.prodMk measurable_id)) i
    · rw [Finset.sum_congr rfl fun j hj => pair_int D H (Finset.ne_of_mem_erase hj).symm]
      simp [Finset.card_erase_of_mem, Nat.cast_sub (Nat.succ_le_of_lt hn)]
  rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => pair_i D H i j,
    Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => pair_i D H i j).trans (e1 i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem score_eq (D : LineSpline.Dens U f v C) (K : Ker U δ k) (hm : 0 < m)
    (X : Fin n → ℝ) :
    lineCrit k m X - lossAt f m X - base f (linePilot k X) X =
      2 * ((∑ i, ∑ j, dq k (1 / m) (X i) (X j)) / (n:ℝ)^2 -
      (∑ i, dev f (1 / m) (X i)) / n) := by
  have hg : MemLp (linePilot k X) 2 volume := (pilot_spl K X).sq
  have he : MemLp (fun x => linePilot k X x - f x) 2 volume := hg.sub D.h1.sq
  have hh : 0 < (1:ℝ) / m := by positivity
  rw [lineCrit, lossAt, crit_eq hh D.h1.sq hg, cross_eq hh D.h1.sq he, rho]
  simp only [pilot_dev D K, Finset.sum_sub_distrib]
  rw [← Finset.sum_div]
  ring

/-- The deterministic bias term and both parts of the pair-sum correction. -/
theorem drift_eq (D : LineSpline.Dens U f v C) (K : Ker U δ k)
    (H : Proj U δ f p) (hδ : 0 < δ) (hn : 0 < n) (hm : 0 < m) :
    drift f k n m = 2 * cross f (1 / m) (fun x => p x - f x) -
      2 * (allMean (law f) (dq k (1 / m)) / n) + 2 * ((∫ x, f x * dq k (1 / m) x x) / n) := by
  have hp := D.prob
  have hs := D.weak.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let h := 1 / (m:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have B := dq_bdd K D.dom hδ hh D
  have hdm := dev_meas (D.h1.meas D.dom) h
  have idv : Integrable (dev f h) (law f) :=
    bdd_int (b := √(h * ∫ t, v t ^ 2)) hdm fun x => abs_le_sqrt (D.h1.osc_sup D.dom hh x)
  have idX (i : Fin n) : Integrable (fun X => dev f h (X i)) (sampleLaw f n) :=
    bdd_int (b := √(h * ∫ t, v t ^ 2)) (hdm.comp (measurable_pi_apply i))
      fun X => abs_le_sqrt (D.h1.osc_sup D.dom hh (X i))
  have i1 := integrable_finsetSum Finset.univ fun (i : Fin n) _ =>
    integrable_finsetSum Finset.univ fun (j : Fin n) _ => pair_i D B i j
  have i2 := integrable_finsetSum Finset.univ fun (i : Fin n) _ => idX i
  have e (i : Fin n) : ∫ X, dev f h (X i) ∂sampleLaw f n = ∫ x, dev f h x ∂law f := by
    rw [D.int_law]; exact integral_eval_weak D.weak hdm i
  have hpe : MemLp (fun x => p x - f x) 2 volume := (H1.sq H.spl).sub D.h1.sq
  have cr : cross f h (fun x => p x - f x) =
      allMean (law f) (dq k h) - ∫ x, dev f h x ∂law f := by
    rw [cross_eq hh D.h1.sq hpe, ← D.int_law, allMean,
      ← integral_sub (bdd_int B.row_meas B.row_abs) idv]
    congr 1
    ext x
    rw [dev_sub (H1.sq H.spl) D.h1.sq, dq_rowMean D K H hδ]
  unfold drift
  simp_rw [score_eq D K hm]
  rw [integral_const_mul, integral_sub (i1.div_const _) (i2.div_const _), pair_average D B hn,
    integral_div, integral_finsetSum _ fun i _ => idX i, Finset.sum_congr rfl fun i _ => e i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cr]
  unfold h
  field_simp
  ring

end OracleCount.RegularSecond.Parity
