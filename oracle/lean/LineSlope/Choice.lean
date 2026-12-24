module

public import LineSlope.Main

/-! # A measurable rule for every measurable slope on the line

`exists_slope_rule`: if s X x is measurable in (X,x), there is a rule that satisfies `LineSlopeRat`
for each sample and whose loss is measurable for every f. It takes the first fit of a list of all
finite sets of rational bins that is within τ of all the others. The criterion is bounded below,
because the gap has squared norm at most w. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open LineRisk
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w τ : ℝ}

theorem binGap_sq_le (X : Fin n → ℝ) {e : ℝ × ℝ} (he : e.1 < e.2) (x : ℝ) :
    binGap X e x ^ 2 ≤ (Ico e.1 e.2).indicator (fun _ => sampleMass X e.1 e.2) x := by
  by_cases hx : x ∈ Ico e.1 e.2
  · rw [binGap, indicator_of_mem hx, indicator_of_mem hx]
    have h0 : 0 ≤ sampleMass X e.1 x := by rw [sampleMass_card]; positivity
    have h1 : sampleMass X e.1 x + sampleMass X x e.2 = sampleMass X e.1 e.2 :=
      sampleMass_split X hx.1 hx.2.le
    have h2 : 0 ≤ sampleMass X x e.2 := by rw [sampleMass_card]; positivity
    have h3 := sampleMass_le_one X e.1 e.2
    have hw := sub_pos.mpr he
    set m := sampleMass X e.1 e.2
    have h4 : 0 ≤ sampleHeight X e.1 e.2 * (x - e.1) :=
      mul_nonneg (div_nonneg (by linarith) hw.le) (by linarith [hx.1])
    have h5 : sampleHeight X e.1 e.2 * (x - e.1) ≤ m := by
      rw [sampleHeight, div_mul_eq_mul_div, div_le_iff₀ hw]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by linarith)
    have h6 : (sampleMass X e.1 x - sampleHeight X e.1 e.2 * (x - e.1)) ^ 2 ≤ m ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    exact h6.trans (by nlinarith)
  · rw [binGap, indicator_of_notMem hx, indicator_of_notMem hx, zero_pow two_ne_zero]

theorem fit_mass (hB : LineFit X B) : ∑ e ∈ B, sampleMass X e.1 e.2 ≤ 1 := by
  let M := 1 + (∑ i, |X i|) + ∑ e ∈ B, |e.2|
  have h1 : leftCDF X M = ∑ e ∈ B, sampleMass X e.1 e.2 := by
    rw [leftCDF_fit hB]
    refine Finset.sum_congr rfl fun e he => ?_
    have h2 := Finset.single_le_sum (f := fun e : ℝ × ℝ => |e.2|) (fun _ _ => abs_nonneg _) he
    have h3 : 0 ≤ ∑ i, |X i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h4 : e.2 ≤ M := by simp only [M]; linarith [le_abs_self e.2]
    rw [min_eq_right h4, min_eq_right ((hB.proper e he).le.trans h4)]
  rw [← h1, leftCDF]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ (1:ℝ))).trans_eq (by simp)
  split <;> norm_num

/-- The squared norm of the gap is at most w for every sample. -/
theorem gap_trivial (hw : 0 ≤ w) (hB : LineShort X w B) : ∫ x, lineGap X B x ^ 2 ≤ w := by
  have hi (e : ℝ × ℝ) : Integrable ((Ico e.1 e.2).indicator fun _ => sampleMass X e.1 e.2) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  have h1 (x : ℝ) : lineGap X B x ^ 2 ≤
      ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => sampleMass X e.1 e.2) x := by
    have h0 (e : ℝ × ℝ) : 0 ≤ (Ico e.1 e.2).indicator (fun _ => sampleMass X e.1 e.2) x :=
      indicator_nonneg (fun _ _ => by rw [sampleMass_card]; positivity) _
    rw [lineGap_eq hB.1]
    by_cases hx : ∃ e ∈ B, x ∈ Ico e.1 e.2
    · obtain ⟨e, he, hx⟩ := hx
      have h2 : ∀ g ∈ B, g ≠ e → binGap X g x = 0 := fun g hg hne => indicator_of_notMem
        (fun hy => disjoint_left.mp (hB.1.disjoint hg he hne) hy hx) _
      rw [Finset.sum_eq_single_of_mem e he h2]
      exact (binGap_sq_le X (hB.1.proper e he) x).trans
        (Finset.single_le_sum (f := fun e : ℝ × ℝ =>
          (Ico e.1 e.2).indicator (fun _ => sampleMass X e.1 e.2) x) (fun e _ => h0 e) he)
    · push Not at hx
      have h2 : ∀ g ∈ B, binGap X g x = 0 := fun g hg => indicator_of_notMem (hx g hg) _
      rw [Finset.sum_eq_zero h2, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun e _ => h0 e
  refine (integral_mono (lineGap_memLp hB.1).integrable_sq
    (integrable_finsetSum _ fun e _ => hi e) h1).trans ?_
  rw [integral_finsetSum _ fun e _ => hi e]
  have h2 (e : ℝ × ℝ) (he : e ∈ B) :
      ∫ x, (Ico e.1 e.2).indicator (fun _ => sampleMass X e.1 e.2) x ≤
        w * sampleMass X e.1 e.2 := by
    rw [integral_indicator measurableSet_Ico, setIntegral_const,
      Real.volume_real_Ico_of_le (hB.1.proper e he).le, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hB.2 e he) (by rw [sampleMass_card]; positivity)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hw (fit_mass hB.1)

/-- The criterion is bounded below. -/
theorem crit_ge {s : ℝ → ℝ} (hs : MemLp s 2 volume) (hw : 0 ≤ w) (hB : LineShort X w B) :
    -(2 * (√w * √(∫ x, s x ^ 2))) ≤ lineCrit X s B := by
  have h1 := cauchy_line (lineGap_memLp hB.1) hs
  have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (gap_trivial hw hB))
    (Real.sqrt_nonneg (∫ x, s x ^ 2))
  have h3 : 0 ≤ ∫ x, histogram X B x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h4 := (abs_le.mp (h1.trans h2)).2
  rw [lineCrit]; linarith

theorem measurable_height (l r : ℝ) : Measurable fun X : Fin n → ℝ => sampleHeight X l r :=
  (KernelPilot.measurable_sampleMass l r).div_const _

theorem measurable_histogram (B : Bins) :
    Measurable fun p : (Fin n → ℝ) × ℝ => histogram p.1 B p.2 := by
  classical
  unfold histogram
  refine Finset.measurable_fun_sum _ fun e _ => ?_
  simp only [indicator_apply]
  exact Measurable.ite (measurable_snd measurableSet_Ico)
    ((measurable_height e.1 e.2).comp measurable_fst) measurable_const

theorem measurable_gap (B : Bins) : Measurable fun p : (Fin n → ℝ) × ℝ => lineGap p.1 B p.2 := by
  simp only [lineGap, histogram_prim]
  refine Measurable.sub ?_ (Finset.measurable_fun_sum _ fun e _ =>
    ((measurable_height e.1 e.2).comp measurable_fst).mul (by fun_prop))
  unfold leftCDF
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite (measurableSet_lt ((measurable_pi_apply i).comp measurable_fst)
    measurable_snd) measurable_const measurable_const

theorem measurable_crit {s : (Fin n → ℝ) → ℝ → ℝ}
    (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) (B : Bins) :
    Measurable fun X => lineCrit X (s X) B := by
  unfold lineCrit
  exact (((measurable_histogram B).pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable.sub ((((measurable_gap B).mul hs).stronglyMeasurable
      |>.integral_prod_right' (ν := volume)).measurable.const_mul 2)

theorem ratBins_knots (R : Finset (ℚ × ℚ)) : RatKnots (ratBins R) := fun e he => by
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp he
  exact ⟨⟨_, rfl⟩, _, rfl⟩

theorem RatKnots.exists_ratBins (h : RatKnots B) : ∃ R, ratBins R = B := by
  classical
  have h1 := fun e he => (h e he).1
  have h2 := fun e he => (h e he).2
  choose! a ha using h1
  choose! b hb using h2
  refine ⟨B.image fun e => (a e, b e), ?_⟩
  rw [ratBins, Finset.image_image]
  refine (Finset.image_congr fun e he => ?_).trans Finset.image_id
  exact Prod.ext (ha e he) (hb e he)

/-- There is a fit with short bins and rational knots. -/
theorem exists_short (hw : 0 < w) (X : Fin n → ℝ) : ∃ B, LineShort X w B ∧ RatKnots B := by
  obtain ⟨B, hB⟩ := exists_lineFit X
  obtain ⟨R, hR, -⟩ := hB.exists_rational (f := fun _ => 0) (by simp) (by simp) one_pos
  exact ⟨_, refine_short hw hR, refine_rat (ratBins_knots R)⟩

/-- **A measurable rule.** -/
theorem exists_slope_rule {s : (Fin n → ℝ) → ℝ → ℝ}
    (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) (hL : ∀ X, MemLp (s X) 2 volume)
    (hw : 0 < w) (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, (∀ X, LineSlopeRat X w (s X) τ (B X)) ∧
      ∀ f : ℝ → ℝ, Integrable f → (Integrable fun x => f x ^ 2) →
        Measurable fun X => lineLoss f X (B X) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℚ × ℚ))
  let p : (Fin n → ℝ) → ℕ → Prop := fun X i => LineShort X w (ratBins (e i)) ∧
    ∀ j, LineShort X w (ratBins (e j)) →
      lineCrit X (s X) (ratBins (e i)) ≤ lineCrit X (s X) (ratBins (e j)) + τ
  have hp (X) : ∃ i, p X i := by
    let V := {j // LineShort X w (ratBins (e j))}
    have hne : Nonempty V := by
      obtain ⟨B, h1, h2⟩ := exists_short hw X
      obtain ⟨R, rfl⟩ := h2.exists_ratBins
      obtain ⟨j, rfl⟩ := he R
      exact ⟨⟨j, h1⟩⟩
    have hb : BddBelow (range fun j : V => lineCrit X (s X) (ratBins (e j))) :=
      ⟨_, by rintro _ ⟨j, rfl⟩; exact crit_ge (hL X) hw.le j.2⟩
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
      (⨅ j : V, lineCrit X (s X) (ratBins (e j))) hτ)
    exact ⟨i, i.2, fun j hj => hi.le.trans (add_le_add (ciInf_le hb ⟨j, hj⟩) le_rfl)⟩
  have hS (i) : MeasurableSet {X : Fin n → ℝ | LineShort X w (ratBins (e i))} :=
    (measurableSet_lineFit _).inter (MeasurableSet.const _)
  have hm (i) : MeasurableSet {X | p X i} := by
    have h1 : {X : Fin n → ℝ | ∀ j, LineShort X w (ratBins (e j)) →
        lineCrit X (s X) (ratBins (e i)) ≤ lineCrit X (s X) (ratBins (e j)) + τ} =
        ⋂ j, ({X | LineShort X w (ratBins (e j))}ᶜ ∪ {X | lineCrit X (s X) (ratBins (e i)) ≤
          lineCrit X (s X) (ratBins (e j)) + τ}) := by
      ext X; simp [imp_iff_not_or]
    have h2 := MeasurableSet.iInter fun j => (hS j).compl.union
      (measurableSet_le (measurable_crit hs (ratBins (e i)))
        ((measurable_crit hs (ratBins (e j))).add_const τ))
    rw [← h1] at h2
    exact (hS i).inter h2
  have hN : Measurable fun X => Nat.find (hp X) := measurable_find hp hm
  refine ⟨fun X => ratBins (e (Nat.find (hp X))), fun X => ?_, fun f hf hf2 => ?_⟩
  · obtain ⟨a, b⟩ := Nat.find_spec (hp X)
    refine ⟨a, fun C hC hr => ?_⟩
    obtain ⟨R, rfl⟩ := hr.exists_ratBins
    obtain ⟨j, rfl⟩ := he R
    exact b j hC
  · let F : ℕ × (Fin n → ℝ) → ℝ := fun q =>
      (∫ x, f x ^ 2) + ∑ b ∈ ratBins (e q.1), binValue f q.2 b.1 b.2
    have hF : Measurable F := measurable_from_prod_countable_right fun i =>
      measurable_lossSum (g := fun _ => f) measurable_const (fun _ _ => measurable_const)
        (ratBins (e i))
    have heq : (fun X => lineLoss f X (ratBins (e (Nat.find (hp X))))) =
        fun X => F (Nat.find (hp X), X) :=
      funext fun X => (Nat.find_spec (hp X)).1.1.loss_eq hf hf2
    rw [heq]
    exact hF.comp (hN.prodMk measurable_id)

end OracleCount.LineSlope
