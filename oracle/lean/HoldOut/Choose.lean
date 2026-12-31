import HoldOut.Rule
import ShortBins.Main

/-! # Hold-out against hindsight, for every least width

The mean loss of the rule is at most (1+e)/(1-e) times the mean of the least loss of the training
fits, plus an error of order log(1/w) (1 + log(1/w)/(b w)) / v. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve

variable {f : ℝ → ℝ} {n b v : ℕ} {F w τ e : ℝ} {a : ∀ k : Numbers w, (Fin b → ℝ) → Fin (k + 1) → ℝ}
  {s : Fin b ⊕ Fin v → Fin n} {K : (Fin n → ℝ) → Numbers w}

theorem numbers_card (hw : 0 < w) [Fintype (Numbers w)] : (Fintype.card (Numbers w) : ℝ) ≤ 1/w := by
  have h1 : Fintype.card (Numbers w) ≤ ⌊1/w⌋₊ := by
    rw [← Fintype.card_fin ⌊1/w⌋₊]
    refine Fintype.card_le_of_injective (fun k => ⟨(k:ℕ)-1, ?_⟩) fun k j hkj => ?_
    · have := Nat.le_floor ((le_div_iff₀ hw).mpr k.2.2)
      have := k.2.1
      omega
    · have h2 : (k:ℕ)-1 = (j:ℕ)-1 := congrArg Fin.val hkj
      have := k.2.1; have := j.2.1
      exact Subtype.ext (by omega)
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))

/-- One variable U bounds the errors of all differences of two fits on the validation data. -/
theorem all_pairs (h : H1Density f) (hF : ∀ x, ext f x ≤ F) (hF0 : 0 < F) (hw : 0 < w) (hw1 : w ≤ 1)
    (hb : 0 < b) (hv : 0 < v) (ha : Fits w τ a) (he : 0 < e) :
    ∃ U : (Fin b → ℝ) × (Fin v → ℝ) → ℝ, Integrable U ((sampleLaw f b).prod (sampleLaw f v)) ∧
      ∫ p, U p ∂((sampleLaw f b).prod (sampleLaw f v)) ≤
        8*Real.log (1/w)*(F/e + 6*F + 3*(Real.log (1/w+1) + 1)/(b*w))/v ∧
      ∀ Y Z k j, 2*err (densLaw f) (fun x => histogram Y (cutBins (a k Y)) x - histogram Y (cutBins (a j Y)) x) Z ≤
        2*U (Y, Z) + e*(listLoss f a k Y + listLoss f a j Y) := by
  classical
  have := h.prob
  have := sampleLaw_prob h b
  have := sampleLaw_prob h v
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have := numbers_finite hw
  have := Fintype.ofFinite (Numbers w)
  have : Nonempty (Numbers w) := ⟨⟨1, le_rfl, by simpa using hw1⟩⟩
  set P := densLaw f
  obtain ⟨H, Hm, H0, Hi, HI, Hall⟩ := heights h hF hb hw
  let N : ℝ := (Fintype.card (Numbers w) : ℝ)
  have hN1 : 1 ≤ N := by simp only [N]; exact_mod_cast Fintype.card_pos
  have hN : N ≤ 1/w := numbers_card hw
  let q := fun Y => 4*F/e + 4*H Y
  have q0 : ∀ Y, 0 < q Y := fun Y => by have := H0 Y; positivity
  have qm : Measurable q := (Hm.const_mul 4).const_add _
  have hC : ∀ k Y, BinNumber.Cuts (a k Y) := fun k Y => (ha.near k Y).wide.cuts hw
  let g := fun k Y x => histogram Y (cutBins (a k Y)) x
  let V := fun k j Y => 2*F*(listLoss f a k Y + listLoss f a j Y)
  let W := fun (p : Numbers w × Numbers w) (Y : Fin b → ℝ) (Z : Fin v → ℝ) =>
    Real.exp (1/q Y*v*(err P (fun x => g p.1 Y x - g p.2 Y x) Z - 1/q Y*V p.1 p.2 Y))
  have gm : ∀ k, Measurable (Function.uncurry (g k)) := fun k => hist_joint (ha.meas k) (hC k)
  have hWm : ∀ p, Measurable (Function.uncurry (W p)) := fun p => by
    have hd : Measurable fun z : (Fin b → ℝ) × ℝ => g p.1 z.1 z.2 - g p.2 z.1 z.2 := (gm p.1).sub (gm p.2)
    have m1 : Measurable fun z : (Fin b → ℝ) × (Fin v → ℝ) =>
        (∑ i, (g p.1 z.1 (z.2 i) - g p.2 z.1 (z.2 i)))/(v:ℝ) :=
      (Finset.measurable_sum _ fun i _ => hd.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).div_const _
    have m2 : Measurable fun Y : Fin b → ℝ => ∫ x, (g p.1 Y x - g p.2 Y x) ∂P :=
      hd.stronglyMeasurable.integral_prod_right.measurable
    have m3 : Measurable (V p.1 p.2) :=
      ((ha.loss_meas hw h p.1).add (ha.loss_meas hw h p.2)).const_mul _
    have m4 : Measurable fun Y => 1/q Y := qm.const_div 1
    exact Real.measurable_exp.comp (((m4.comp measurable_fst).mul_const _).mul
      ((m1.sub (m2.comp measurable_fst)).sub ((m4.mul m3).comp measurable_fst)))
  have hW : ∀ p Y, Integrable (W p Y) (sampleLaw f v) ∧ ∫ Z, W p Y Z ∂sampleLaw f v ≤ 1 := fun p Y => by
    refine err_exp (M := 2*H Y) hv ((histogram_meas _ _).sub (histogram_meas _ _)) (fun x => ?_)
      (diff_var h hF Y _ _) (by have := q0 Y; positivity) ?_
    · have h1 := Hall Y _ _ (ha.near p.1 Y).wide x
      have h2 := Hall Y _ _ (ha.near p.2 Y).wide x
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · rw [div_mul_eq_mul_div, div_le_one (q0 Y)]
      have : 0 ≤ 4*F/e := by positivity
      simp only [q]; linarith
  let c := fun Y => q Y/v
  have c0 : ∀ Y, 0 ≤ c Y := fun Y => div_nonneg (q0 Y).le hv'.le
  have qi : Integrable q (sampleLaw f b) := (integrable_const _).add (Hi.const_mul 4)
  have ci : Integrable c (sampleLaw f b) := qi.div_const _
  have cW := fun p => cond_int (ν := sampleLaw f v) ci c0 (hWm p) (fun _ _ => (Real.exp_pos _).le) (hW p)
  have iS : Integrable (fun z : (Fin b → ℝ) × (Fin v → ℝ) => 1/N^2*∑ p, c z.1*W p z.1 z.2)
      ((sampleLaw f b).prod (sampleLaw f v)) := (integrable_finsetSum _ fun p _ => (cW p).1).const_mul _
  have iC : Integrable (fun z : (Fin b → ℝ) × (Fin v → ℝ) => (Real.log (N^2) - 1)*c z.1)
      ((sampleLaw f b).prod (sampleLaw f v)) := (ci.comp_fst _).const_mul _
  refine ⟨fun z => (Real.log (N^2) - 1)*c z.1 + 1/N^2*∑ p, c z.1*W p z.1 z.2, iC.add iS, ?_, fun Y Z k j => ?_⟩
  · have hN2 : 0 < N^2 := by positivity
    rw [integral_add iC iS, integral_const_mul, integral_const_mul, integral_finsetSum _ fun p _ => (cW p).1]
    have e1 : ∫ z : (Fin b → ℝ) × (Fin v → ℝ), c z.1 ∂((sampleLaw f b).prod (sampleLaw f v)) =
        ∫ Y, c Y ∂sampleLaw f b := by
      have := integral_fun_fst (μ := sampleLaw f b) (ν := sampleLaw f v) c
      simpa using this
    rw [e1]
    have h1 : ∑ p, ∫ z : (Fin b → ℝ) × (Fin v → ℝ), c z.1*W p z.1 z.2 ∂((sampleLaw f b).prod (sampleLaw f v)) ≤
        N^2*∫ Y, c Y ∂sampleLaw f b := by
      refine (Finset.sum_le_sum fun p _ => (cW p).2).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
      simp only [N]; push_cast; ring
    have h2 : 1/N^2*∑ p, ∫ z : (Fin b → ℝ) × (Fin v → ℝ), c z.1*W p z.1 z.2 ∂((sampleLaw f b).prod (sampleLaw f v)) ≤
        ∫ Y, c Y ∂sampleLaw f b := by
      rw [one_div, inv_mul_le_iff₀ hN2]; exact h1
    have h3 : ∫ Y, c Y ∂sampleLaw f b ≤ 4*(F/e + 6*F + 3*(Real.log (1/w+1) + 1)/(b*w))/v := by
      simp only [c, q]
      rw [integral_div, integral_add (integrable_const _) (Hi.const_mul 4), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      refine div_le_div_of_nonneg_right ?_ hv'.le
      have : 4*F/e = 4*(F/e) := by ring
      linarith
    have h4 : Real.log (N^2) ≤ 2*Real.log (1/w) := by
      rw [Real.log_pow]; push_cast
      have := Real.log_le_log (by linarith) hN
      linarith
    have h5 : 0 ≤ Real.log (N^2) := Real.log_nonneg (one_le_pow₀ hN1)
    have h6 : 0 ≤ ∫ Y, c Y ∂sampleLaw f b := integral_nonneg c0
    calc _ ≤ Real.log (N^2)*∫ Y, c Y ∂sampleLaw f b := by linarith
      _ ≤ (2*Real.log (1/w))*(4*(F/e + 6*F + 3*(Real.log (1/w+1) + 1)/(b*w))/v) :=
          mul_le_mul h4 h3 h6 (h5.trans h4)
      _ = _ := by ring
  · have hq := q0 Y
    set x := 1/q Y*v*(err P (fun x => g k Y x - g j Y x) Z - 1/q Y*V k j Y) with hx
    have h1 : W (k, j) Y Z ≤ ∑ p, W p Y Z := Finset.single_le_sum (f := fun p => W p Y Z)
      (fun p _ => (Real.exp_pos _).le) (Finset.mem_univ (k, j))
    have h2 := Real.add_one_le_exp (x - Real.log (N^2))
    rw [Real.exp_sub, Real.exp_log (by positivity)] at h2
    change _ ≤ W (k, j) Y Z/N^2 at h2
    have h3 : W (k, j) Y Z/N^2 ≤ 1/N^2*∑ p, W p Y Z := by rw [div_eq_inv_mul, one_div]; gcongr
    have h4 : err P (fun x => g k Y x - g j Y x) Z = c Y*x + 1/q Y*V k j Y := by
      rw [hx]; simp only [c]; field_simp; ring
    have h5 := mul_le_mul_of_nonneg_left (show x ≤ (Real.log (N^2) - 1) + 1/N^2*∑ p, W p Y Z by linarith) (c0 Y)
    have h6 : 1/q Y*V k j Y ≤ e/2*(listLoss f a k Y + listLoss f a j Y) := by
      have l0 : 0 ≤ listLoss f a k Y + listLoss f a j Y :=
        add_nonneg (histLoss_nonneg _ _ _) (histLoss_nonneg _ _ _)
      have h7 : 1/q Y*(2*F) ≤ e/2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hq]
        have : e/2*(4*F/e) = 2*F := by field_simp; ring
        have h8 : 0 ≤ e/2*(4*H Y) := by have := H0 Y; positivity
        simp only [q]; linarith
      calc _ = 1/q Y*(2*F)*(listLoss f a k Y + listLoss f a j Y) := by simp only [V]; ring
        _ ≤ _ := by gcongr
    have h9 : c Y*(1/N^2*∑ p, W p Y Z) = 1/N^2*∑ p, c Y*W p Y Z := by rw [← Finset.mul_sum]; ring
    change 2*err P (fun x => g k Y x - g j Y x) Z ≤ 2*((Real.log (N^2) - 1)*c Y + 1/N^2*∑ p, c Y*W p Y Z) + _
    rw [h4, ← h9]
    linarith

/-- The error of the selection. -/
def slack (F e w : ℝ) (b v : ℕ) : ℝ :=
  16*Real.log (1/w)*(F/e + 6*F + 3*(Real.log (1/w+1) + 1)/(b*w))/v

/-- **Selection by hold-out, for every least width.** -/
theorem selection (h : H1Density f) (hF : ∀ x, ext f x ≤ F) (hF0 : 0 < F) (hw : 0 < w) (hw1 : w ≤ 1)
    (hb : 0 < b) (hv : 0 < v) (ha : Fits w τ a) (hs : Function.Injective s) (hK : Rule a s K) (he : 0 < e) :
    Integrable (fun X => listLoss f a (K X) (train s X)) (sampleLaw f n) ∧
    ∫ Y, hindsight f a Y ∂sampleLaw f b ≤ ∫ X, listLoss f a (K X) (train s X) ∂sampleLaw f n ∧
    (1-e)*∫ X, listLoss f a (K X) (train s X) ∂sampleLaw f n ≤
      (1+e)*(∫ Y, hindsight f a Y ∂sampleLaw f b) + slack F e w b v := by
  have := sampleLaw_prob h n
  have := sampleLaw_prob h b
  have := sampleLaw_prob h v
  have := numbers_finite hw
  let o : Numbers w := ⟨1, le_rfl, by simpa using hw1⟩
  obtain ⟨U, Ui, Um, hU⟩ := all_pairs (v := v) h hF hF0 hw hw1 hb hv ha he
  have T := split_law (n := n) h hs
  have T₁ : MeasurePreserving (train s) (sampleLaw f n) (sampleLaw f b) := measurePreserving_fst.comp T
  have hi := ShortBins.hind_int h hw hw1 ha
  obtain ⟨i1, e1⟩ := pull_int T₁ hi
  obtain ⟨i2, e2⟩ := pull_int T Ui
  have hm : Measurable fun X => listLoss f a (K X) (train s X) := by
    intro S hS
    have e : (fun X => listLoss f a (K X) (train s X)) ⁻¹' S =
        ⋃ k, {X | K X = k} ∩ (fun X => listLoss f a k (train s X)) ⁻¹' S := by ext X; simp
    rw [e]
    exact MeasurableSet.iUnion fun k => (hK.meas k).inter (((ha.loss_meas hw h k).comp T₁.measurable) hS)
  obtain ⟨M, hM⟩ := ShortBins.los_bound h hw one_pos ha
  have i3 : Integrable (fun X => listLoss f a (K X) (train s X)) (sampleLaw f n) := by
    refine Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ listLoss f a _ _ from histLoss_nonneg _ _ _)]
    have := hM (K X) (train s X)
    rwa [ShortBins.los, div_one] at this
  refine ⟨i3, ?_, ?_⟩
  · rw [← e1]; exact integral_mono i1 i3 fun X => hindsight_le _ _
  have hpt : ∀ X, (1-e)*listLoss f a (K X) (train s X) ≤
      (1+e)*hindsight f a (train s X) + 2*U (train s X, valid s X) := fun X => by
    obtain ⟨j, hj⟩ := hindsight_attained (f := f) (c := a) hw (train s X) o
    have h1 := hK.best X j
    rw [valid_eq h, valid_eq h] at h1
    have h2 := hU (train s X) (valid s X) (K X) j
    have h3 : err (densLaw f) (fun x => histogram (train s X) (cutBins (a (K X) (train s X))) x -
        histogram (train s X) (cutBins (a j (train s X))) x) (valid s X) =
        err (densLaw f) (histogram (train s X) (cutBins (a (K X) (train s X)))) (valid s X) -
        err (densLaw f) (histogram (train s X) (cutBins (a j (train s X)))) (valid s X) := by
      have := h.prob
      have hg : ∀ C : Bins, Integrable (histogram (train s X) C) (densLaw f) := fun C =>
        integrable_finsetSum _ fun i _ => (integrable_const _).indicator measurableSet_Ico
      unfold err
      rw [integral_sub (hg _) (hg _), Finset.sum_sub_distrib]; ring
    rw [h3] at h2
    rw [← hj]
    unfold listLoss at h2 ⊢
    linarith
  have h4 := integral_mono (i3.const_mul (1-e)) ((i1.const_mul (1+e)).add (i2.const_mul 2)) hpt
  simp only [Pi.add_apply] at h4
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    e1, e2] at h4
  unfold slack
  refine h4.trans ?_
  have : 16*Real.log (1/w)*(F/e + 6*F + 3*(Real.log (1/w+1) + 1)/(b*w))/v =
    2*(8*Real.log (1/w)*(F/e + 6*F + 3*(Real.log (1/w+1) + 1)/(b*w))/v) := by ring
  linarith

end OracleCount.HoldOut
