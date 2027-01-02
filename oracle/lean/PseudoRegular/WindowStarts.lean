module

public import PseudoRegular.WindowGapMap
public import PseudoRegular.GapStarts
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private def gapLeft (a d : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then
    let j : Fin n := ⟨i.val - 1, by omega⟩
    a j + d j
  else 0

private theorem gapLeft_lt {a d : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hs : ∀ i j, i < j → a i + d i < a j) (i : Fin n) : gapLeft a d i < a i := by
  unfold gapLeft
  split
  · exact hs _ i (by simp only [Fin.lt_def]; omega)
  exact ha i

private theorem gapLeft_nonneg {a d : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hd : ∀ i, 0 < d i) (i : Fin n) : 0 ≤ gapLeft a d i := by
  unfold gapLeft
  split
  · exact (add_pos (ha _) (hd _)).le
  exact le_rfl

private theorem gapLeft_ge {a d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hs : ∀ i j, i < j → a i + d i < a j) {i j : Fin n} (hij : i < j) :
    a i + d i ≤ gapLeft a d j := by
  have hj : 0 < j.val := by omega
  let k : Fin n := ⟨j.val - 1,by omega⟩
  rw [gapLeft, dite_eq_left hj]
  change a i + d i ≤ a k + d k
  rcases (show i ≤ k by simp only [k,Fin.le_def]; omega).eq_or_lt with he | he
  · rw [he]
  exact (hs i k he).le.trans (le_add_of_nonneg_right (hd k).le)

private theorem sum_Iic_split (x : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.Iic i, x j = x i + ∑ j ∈ Finset.Iio i, x j := by
  have he : (Finset.Iic i).erase i = Finset.Iio i := by
    ext j
    simp [lt_iff_le_and_ne, and_comm]
  rw [← he]
  exact (Finset.add_sum_erase _ _ (by simp)).symm

/-- Each starting value collects the previous full windows and all the
gaps up to the current one. -/
private theorem gap_telescope (a d : Fin n → ℝ) (x : ℝ → ℝ) (h0 : x 0 = 0)
    (f g : Fin n → ℝ) (hf : ∀ i, f i = x (a i+d i) - x (a i))
    (hg : ∀ i, g i = x (a i) - x (gapLeft a d i)) (i : Fin n) :
    x (a i) = (∑ j ∈ Finset.Iio i, f j) + ∑ j ∈ Finset.Iic i, g j := by
  induction i using (wellFounded_lt (α := Fin n)).induction with
  | h i ih =>
    rw [sum_Iic_split, hg, gapLeft]
    split
    next hi =>
      let j : Fin n := ⟨i.val - 1,by omega⟩
      have hj : j < i := by simp only [j, Fin.lt_def]; omega
      have he : Finset.Iio i = Finset.Iic j := by
        ext k
        simp only [Finset.mem_Iio,Finset.mem_Iic,Fin.lt_def,Fin.le_def,j]
        omega
      rw [he,sum_Iic_split f,hf]
      dsimp only
      linarith [ih j hj]
    next hi =>
      have he : Finset.Iio i = ∅ := by
        ext k
        simp only [Finset.mem_Iio,Finset.notMem_empty,iff_false]
        omega
      rw [he,h0]
      simp

/-- For an arbitrary deterministic starting height, retain any statistic of the
increments within the ordered windows. The negated starting values have a joint
density relative to this path marginal times Lebesgue measure. -/
theorem window_start_ac_comp {Y : Type*} [MeasurableSpace Y] (h : IsBrownianReal W P) (z : ℝ) {a d : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) (hs : ∀ i j, i < j → a i + d i < a j)
    {k : (Fin n → C(unitInterval, ℝ)) → Y} (hk : Measurable k) :
    (P.map fun ω => (k (windowVec h a d ω), -(fun i => z + W (a i).toNNReal ω))) ≪
      (P.map (k ∘ windowVec h a d)).prod volume := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let b := gapLeft a d
  let e := fun i => a i - b i
  let G := fun ω i => windowMk h (b i) (e i) ω 1
  let c := fun (x : Fin n → C(unitInterval, ℝ)) i => z + ∑ j ∈ Finset.Iio i, x j 1
  have hb : ∀ i, 0 ≤ b i := gapLeft_nonneg ha hd
  have he : ∀ i, 0 < e i := fun i => sub_pos.mpr (gapLeft_lt ha hs i)
  have hbe (i : Fin n) : b i + e i = a i := by simp [e]
  have hab {i j : Fin n} (hij : i < j) : a i ≤ b j :=
    (le_add_of_nonneg_right (hd i).le).trans (gapLeft_ge hd hs hij)
  have hs' : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i := by
    intro i j hij
    exact hij.lt_or_gt.imp (fun hlt => (hs i j hlt).le) (fun hlt => (hs j i hlt).le)
  have ht : ∀ i j, i ≠ j → b i + e i ≤ b j ∨ b j + e j ≤ b i := by
    intro i j hij
    rw [hbe,hbe]
    exact hij.lt_or_gt.imp hab hab
  have hu : ∀ i j, a i + d i ≤ b j ∨ b j + e j ≤ a i := by
    intro i j
    rw [hbe]
    rcases lt_trichotomy i j with hlt|rfl|hgt
    · exact Or.inl (gapLeft_ge hd hs hlt)
    · exact Or.inr le_rfl
    exact Or.inr ((le_add_of_nonneg_right (hd j).le).trans (hs j i hgt).le)

  have hi : IndepFun (windowVec h a d) G P :=
    window_gap_indep h a d b e (fun i => (hd i).le) (fun i => (he i).le) hs' ht hu
  have hl := window_gap_law h b e hb (fun i => (he i).le) ht
  have hv : ∀ i, (e i).toNNReal ≠ 0 := fun i => (Real.toNNReal_pos.mpr (he i)).ne'
  have hm : Measurable G := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval (1 : unitInterval)).comp (windowMk_meas h (b i) (e i))
  have hc : Measurable c := Measurable.of_eval fun i => measurable_const.add
    (Finset.measurable_sum _ fun j _ =>
      (ContinuousMap.measurable_eval (1 : unitInterval)).comp (measurable_pi_apply j))
  refine gap_start_gaussian (windowVec_meas h a d).aemeasurable hm.aemeasurable hi hv hl hc
    hk (S := fun ω i => z + W (a i).toNNReal ω) ?_
  filter_upwards [windowVec_ae h a d,windowVec_ae h b e,h.eval_zero_ae_eq_zero] with ω hf hg h0 i
  have hw := gap_telescope a d (fun t => W t.toNNReal ω) (by simpa using h0)
    (fun j => windowVec h a d ω j 1) (G ω) (fun j => by simpa using hf j 1)
    (fun j => by simpa [G,windowVec,hbe,b] using hg j 1) i
  unfold c
  rw [hw,add_assoc]

/-- For an arbitrary deterministic starting height, retain all the increments
within each of the ordered windows. The negated starting values have a joint
density relative to this path marginal times Lebesgue measure. -/
theorem window_start_ac (h : IsBrownianReal W P) (z : ℝ) {a d : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) (hs : ∀ i j, i < j → a i + d i < a j) :
    (P.map fun ω => (windowVec h a d ω, -(fun i => z + W (a i).toNNReal ω))) ≪
      (P.map (windowVec h a d)).prod volume :=
  window_start_ac_comp h z ha hd hs measurable_id

end OracleCount.PseudoRegular
