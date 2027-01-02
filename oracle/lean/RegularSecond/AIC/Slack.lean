module
public import RegularSecond.AIC.Window

/-! # Noise and score errors relative to the fixed risk gap
See oracle/notes/regular-ranking.md section 15.3. -/
open Filter MeasureTheory Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC
variable {f f' : ℝ → ℝ} {n m : ℕ} {S : Contrast}

def excess (f : ℝ → ℝ) (n m : ℕ) := riskAt f n m - unitRisk f n

theorem allowance (hf : UnitDensity f f') :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
      tiltRate f f' n * (bias f (1/m) 0 + m/n) ≤
        4 * unitScale f f' n + tiltRate f f' n * excess f n m := by
  let B := ∫ x, f x ^ 2
  have hb : 0 ≤ B := by unfold B; positivity
  filter_upwards [unitRisk_near hf one_pos, rate_small hf.toUnitH1 one_pos,
    unitScale_pos hf.toUnitH1, eventually_gt_atTop 0,
    (tendsto_bestCount hf.nonuniform).eventually_ge_atTop B] with n r a g hn b m hm
  have e := riskAt_eq' hf.toUnitH1 hm hn
  have v : (B-bias f (1/m) 0)/n ≤ bestCount f' n / n := by
    gcongr; linarith [bias_nonneg f (1/m) 0]
  have d : tiltRate f f' n * (bestCount f' n / n) = unitScale f f' n := by
    have p := bestCount_pos hf.nonuniform hn
    unfold tiltRate; field_simp
  have u : bias f (1/m) 0 + m/n ≤ excess f n m + unitScale f f' n +
      5/2 * (bestCount f' n / n) := by
    have z := (abs_le.mp r).2
    unfold excess
    rw [floorRisk,mul_div_assoc] at z
    unfold B at v
    linarith
  linarith [mul_le_mul_of_nonneg_left u a.1.le,mul_le_of_le_one_left g.le a.2]

theorem moderate (hf : UnitDensity f f') :
    ∃ C : ℝ, 0 < C ∧ Strong f fun n X => ∀ m : ℕ, 0 < m → m ≤ n^4 →
      |Q f m X| + |slopePart f m X| ≤ C * unitScale f f' n + excess f n m / 16 := by
  obtain ⟨C,hc,b⟩ := control hf.toUnitH1
  refine ⟨5*C,by positivity,Strong.mono hf.toUnitH1 b ?_⟩
  filter_upwards [allowance hf,rate_small hf.toUnitH1
    (show 0 < 1/(16*C) by positivity)] with n a t
  refine .of_forall fun X hx m hm h => ?_
  have p : 0 ≤ excess f n m := sub_nonneg.mpr (risk_min f n hm)
  have z : C*tiltRate f f' n ≤ 1/16 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 16*C)).mp t.2]
  linarith [hx m hm h,mul_le_mul_of_nonneg_left (a m hm) hc.le,
    mul_le_mul_of_nonneg_right z p]

theorem per_sample (hf : UnitH1 f f') (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C/(n:ℝ) ≤ ε * unitScale f f' n := by
  filter_upwards [small_scale hf |C| he,(tendsto_bestCount hf.nonuniform).eventually_ge_atTop 1]
    with n a b
  rw [← mul_div_assoc] at a
  exact (div_le_div_of_nonneg_right ((le_abs_self C).trans
    (le_mul_of_one_le_right (abs_nonneg C) (one_le_sqrt.mpr b))) (Nat.cast_nonneg n)).trans a

def noiseScore (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  Q f m X + 2*slopePart f m X

theorem exact_split (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n)
    {X : Fin n → ℝ} (hx : Inside X) :
    exactScore f m X = critFree f 0 weights X + riskAt f n m - noiseScore f m X := by
  have h := lagCrit_split hf 0 weights 2 hm hn hx
  rw [leading,form,critMean,crossPart] at h
  have e : lagTotal 0 weights = -1 := by norm_num [lagTotal,weights]
  have q : quadPart 0 weights f m X = -Q f m X := by
    simp [Q,quadPart,e,lagTotal_loss]
    ring
  simp only [q,e,zero_lt_one,Icc_eq_empty_of_lt,sum_empty,mul_zero,neg_zero,sub_zero,
    add_zero] at h
  rw [riskAt_eq' hf hm hn,noiseScore,exactScore,perfect,population,sum_pr_sq hf hm]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem cv_split (hf : UnitH1 f f') (hm : 0 < m) (hn : 1 < n)
    {X : Fin n → ℝ} (hx : Inside X) :
    lscv m X = critFree f 0 weights X + 2/((n:ℝ)-1)*
      (critFree f 0 weights X + ∫ x, f x ^ 2) + riskAt f n m -
      (1+2/((n:ℝ)-1))*noiseScore f m X := by
  have h := exact_split hf hm (by omega) hx
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have b : 0 < (n:ℝ)-1 := by linarith
  rw [exactScore,perfect,population,sum_pr_sq hf hm,riskAt_eq' hf hm (by omega)] at h
  rw [lscv,penalty,riskAt_eq' hf hm (by omega),show energy m X =
      2*(m-((∫ x, f x ^ 2)-bias f (1/m) 0))/n -
        (critFree f 0 weights X + (bias f (1/m) 0 + m/n -
          ((∫ x, f x ^ 2)-bias f (1/m) 0)/n) - noiseScore f m X) by linarith]
  field_simp
  ring

def gain (f : ℝ → ℝ) (d t : ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  d*noiseScore f m X + t*Q f m X - (1-t)*excess f n m

theorem score_gain (hf : UnitH1 f f') (hs : EitherScore f S) (hn : 1 < n) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ 1+2/((n:ℝ)-1) ∧ ∀ X : Fin n → ℝ, Inside X →
      ∀ k : ℕ, 0 < k → ∀ m : ℕ, 0 < m → ∀ t : ℝ,
      S k X - S m X + t * (lossAt f m X - unitRisk f n) =
        gain f d t m X - gain f d 0 k X := by
  have a : (1:ℝ) < n := by exact_mod_cast hn
  have b : 0 < (n:ℝ)-1 := by linarith
  rcases hs with h|h
  · refine ⟨1+2/((n:ℝ)-1), le_add_of_nonneg_right (by positivity), le_rfl,fun X hx k hk m hm t => ?_⟩
    have e (j : ℕ) : S j X = lscv j X := h j X
    rw [e k,e m,cv_split hf hk hn hx,cv_split hf hm hn hx,lossAt_split hf hm (by omega) hx]
    unfold gain excess Q
    ring
  · refine ⟨1,le_rfl,le_add_of_nonneg_right (by positivity),fun X hx k hk m hm t => ?_⟩
    have e (j : ℕ) : S j X = exactScore f j X := h j X
    rw [e k,e m,exact_split hf hk (by omega) hx,exact_split hf hm (by omega) hx,
      lossAt_split hf hm (by omega) hx]
    unfold gain excess Q
    ring

end OracleCount.RegularSecond.AIC
