module
public import RegularSecond.Spline.Pair
public import RegularSecond.Shared.Risk

/-! # Uniform histogram noise up to n² bins per unit length

The fourth moment of the degenerate pair sum gives a summable tail in
the bin count. This controls all nested refinements of the pilot menu. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot
open Spline

variable {f : ℝ → ℝ} {h F : ℝ} {m n : ℕ}

private def law (f : ℝ → ℝ) := volume.withDensity fun x => ENNReal.ofReal (f x)
private def collision (h x y : ℝ) : ℝ := if bin h 0 y = bin h 0 x then 1 else 0

private theorem collision_mean (hf : WeakDensity f) (hh : 0 < h) (x : ℝ) :
    rowMean (law f) (collision h) x = mass f h 0 (bin h 0 x) := by
  have eq : collision h x = (cell h 0 (bin h 0 x)).indicator (1 : ℝ → ℝ) := by
    ext y
    by_cases hy : y ∈ cell h 0 (bin h 0 x)
    · rw [indicator_of_mem hy,collision,ite_eq_left ((bin_eq_iff hh).mpr hy)]; rfl
    · rw [indicator_of_notMem hy,collision,ite_eq_right fun e => hy ((bin_eq_iff hh).mp e)]
  rw [rowMean,eq,integral_indicator_one (measurableSet_cell _ _ _)]
  exact hf.law_real (measurableSet_cell _ _ _)

private theorem collision_bdd (hf : WeakDensity f) (hb : ∀ x, f x ≤ F) (hh : 0 < h) :
    Bdd (law f) (collision h) 1 (F*h) := by
  have eq (x y) : collision h x y ^ 2 = collision h x y := by
    unfold collision; split <;> norm_num
  have eq' (x y) : collision h y x = collision h x y := by
    simp only [collision, eq_comm]
  have row (x) : ∫ y, collision h x y ^ 2 ∂law f ≤ F*h := by
    simp only [eq]
    refine (collision_mean hf hh x).le.trans ?_
    rw [mul_comm, ← setIntegral_const_cell (a := 0) hh F (bin h 0 x)]
    exact setIntegral_mono_on hf.integrable.integrableOn
      (integrableOn_const (volume_cell_ne_top _)) (measurableSet_cell _ _ _) fun x _ => hb x
  refine ⟨?_,fun x y => ?_,row,fun y => ?_⟩
  · exact Measurable.ite (measurableSet_eq_fun ((measurable_bin h 0).comp measurable_snd)
      ((measurable_bin h 0).comp measurable_fst)) measurable_const measurable_const
  · unfold collision; split <;> norm_num
  · simpa only [eq' y] using row y

private theorem noise_le (hf : WeakDensity f) (hb : ∀ x, f x ≤ F)
    (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ)
    (hp : |pairSum (core (law f) (collision h)) X| ≤ n) :
    noise f h 0 X ≤ 5 / (n*h) := by
  have hn' : (0:ℝ) < n := by positivity
  have : IsProbabilityMeasure (law f) := hf.isProbability
  have B := collision_bdd hf hb hh
  have e (x) : colMean (law f) (collision h) x = rowMean (law f) (collision h) x := by
    simp only [rowMean,colMean,collision,eq_comm]
  have ea : allMean (law f) (collision h) = ∑' j, mass f h 0 j ^ 2 := by
    simp only [allMean,collision_mean hf hh]
    change ∫ x, mass f h 0 (bin h 0 x) ∂(volume.withDensity fun x => ENNReal.ofReal (f x)) = _
    rw [hf.integral_law,integral_mass_weak hf hh]
  have ha := (le_abs_self _).trans B.all_abs
  have hrow (i : Fin n) : 0 ≤ rowMean (law f) (collision h) (X i) := by
    rw [collision_mean hf hh]; exact mass_nonneg hf.nonneg _
  have hrow' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hrow i)
  have eq := Bdd.split (P := law f) (q := collision h) hn X
  simp only [e,collision_mean hf hh,collision, ite_true, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,ea] at eq
  simp only [collision_mean hf hh] at hrow'
  rw [ea] at ha
  have hq := ((le_abs_self _).trans hp)
  have e1 := loss_eq_sum (a := 0) hh hf.sq X
  rw [loss_eq hh hf.sq,bias_eq hh hf.sq] at e1
  field_simp at eq e1 ⊢
  apply le_of_mul_le_mul_left _ hn'
  linarith only [eq,e1,hq,hrow',mul_le_mul_of_nonneg_right ha hn'.le,hn']

private def tail (F : ℝ) (m : ℕ) := (16384*F^2 + 49152*F) * (1 / (m:ℝ) ^ (3/2:ℝ))

private theorem tail_bound (hF : 0 < F) (hm : 0 < m) (hn : 0 < n) (h2 : m ≤ n^2) :
    16 * n ^ 2 * (4 * n ^ 2 * (16 * (F*(1/(m:ℝ)))) ^ 2 +
      3 * n * (64 * (1:ℝ) ^ 2 * (16 * (F*(1/m))))) / n ^ 4 ≤ tail F m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by positivity
  have h3 : √(m:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn'.le,by exact_mod_cast h2⟩
  have h4 : √(m:ℝ) ≤ m := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [tail,show (3/2:ℝ) = 1+1/2 by norm_num,rpow_add (by positivity),rpow_one, ← sqrt_eq_rpow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (m:ℝ) by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ F*n by positivity)]

private theorem core_tail {P : Measure ℝ} [IsProbabilityMeasure P] {q : ℝ → ℝ → ℝ}
    {R : ℝ} (B : Bdd P q 1 R) (hn : 0 < n) :
    (Measure.pi fun _ : Fin n => P) {X | (n:ℝ) < |pairSum (core P q) X|} ≤
      ENNReal.ofReal (16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * (1:ℝ) ^ 2 * (16 * R))) / n ^ 4) := by
  have hcm : Measurable fun X : Fin n → ℝ => pairSum (core P q) X := by
    unfold pairSum
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const
    · have h3 : Measurable fun Y : Fin n → ℝ => (Y i, Y j) := by fun_prop
      exact B.core_meas.comp h3
  have hn' : (0:ℝ) < n := by positivity
  exact tail_four (μ := Measure.pi fun _ : Fin n => P) (U := fun X => pairSum (core P q) X) hcm.aemeasurable (by
      refine bdd_int (b := (n * (n * (4 * (1:ℝ)))) ^ 4) (hcm.pow_const 4) fun X => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (pairSum_abs B.core_abs X) 4) hn' (B.core_four n)

private theorem noise_prob (hf : WeakDensity f) (hF : 0 < F) (hb : ∀ x, f x ≤ F)
    (hm : 0 < m) (hn : 0 < n) (h2 : m ≤ n^2) :
    sampleLaw f n {X | 5 / (n*(1/(m:ℝ))) < noise f (1/m) 0 X} ≤ ENNReal.ofReal (tail F m) := by
  let h := 1/(m:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have : IsProbabilityMeasure (law f) := hf.isProbability
  have B := collision_bdd hf hb hh
  have h4 := core_tail B hn
  refine le_trans (measure_mono ?_) (h4.trans (ENNReal.ofReal_le_ofReal (tail_bound hF hm hn h2)))
  exact fun X hX => lt_of_not_ge fun hno => (not_lt_of_ge (noise_le hf hb hh hn X hno)) hX

/-- All refinements used in the deterministic estimate obey the same
variance bound outside an event with arbitrarily small probability. -/
def Quiet (f : ℝ → ℝ) (K : ℕ) (X : Fin n → ℝ) : Prop :=
  ∀ m : ℕ, K ≤ m → m ≤ n^2 → noise f (1/m) 0 X ≤ 5 / (n*(1/(m:ℝ)))

theorem quiet (hf : WeakDensity f) (hF : 0 < F) (hb : ∀ x, f x ≤ F)
    {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      sampleLaw f n {X | ¬ Quiet f K X} ≤ ENNReal.ofReal ε := by
  have hs : Summable (tail F) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left _
  obtain ⟨K,hK,h⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_sum_nat_add (tail F)).eventually_le_const hε)).exists
  refine ⟨K,hK,fun n hn => ?_⟩
  let bad (m : ℕ) := {X : Fin n → ℝ | m+K ≤ n^2 ∧
      5 / (n*(1/((m+K:ℕ):ℝ))) < noise f (1/((m+K:ℕ):ℝ)) 0 X}
  refine le_trans (measure_mono ?_) ((measure_iUnion_le bad).trans ?_)
  · intro X hX
    simp only [mem_ofPred_eq,Quiet,not_forall,not_le] at hX
    obtain ⟨m,hm,hN,hd⟩ := hX
    refine mem_iUnion.mpr ⟨m-K,?_⟩
    simpa only [bad,mem_ofPred_eq,Nat.sub_add_cancel hm] using And.intro hN hd
  · refine le_trans (b := ∑' m, ENNReal.ofReal (tail F (m+K))) (tsum_le_tsum fun m => ?_) ?_
    · by_cases hc : m+K ≤ n^2
      · exact le_trans (measure_mono fun _ hx => hx.2)
          (noise_prob hf hF hb (by omega : 0 < m+K) hn hc)
      · simp [bad,hc]
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold tail; positivity)
        ((summable_nat_add_iff K).mpr hs)]
      exact ENNReal.ofReal_le_ofReal h

end OracleCount.RegularSecond.Pilot
