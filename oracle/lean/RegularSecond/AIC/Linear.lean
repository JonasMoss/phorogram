module
public import RegularSecond.AIC.Upper

/-! # Linear empirical noise at every count through n^4
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {n m : ℕ} {F θ : ℝ}

theorem linear_tail (hf : UnitH1 f f') (_hF : 1 ≤ F) (hb : ∀ y, f y ≤ F)
    (ht : 0 < θ) (ht' : 2*θ*F ≤ 1) (hn : 0 < n) (hm : 0 < m) (x : ℝ) :
    (sampleLaw f n).real {X | θ*F*bias f (1/m) 0 + x/θ/n ≤ |slopePart f m X|} ≤
      2*exp (-x) := by
  let g := fun y => avg f (1/m) 0 y - f y
  have hh : (0:ℝ) < 1/m := by positivity
  have hg : Measurable g :=
    (measurable_step (1/m) 0 (fun j => mass f (1/m) 0 j / (1/m))).sub hf.measurable
  have b (y : ℝ) : |g y| ≤ F := by
    have a : 0 ≤ avg f (1/m) 0 y :=
      div_nonneg (integral_nonneg hf.nonneg) hh.le
    have c : avg f (1/m) 0 y ≤ F := by
      unfold avg mass
      apply (div_le_iff₀ hh).mpr
      refine (setIntegral_mono hf.integrable.integrableOn
        (integrableOn_const (volume_cell_ne_top _)) hb).trans_eq ?_
      rw [setIntegral_const, volume_cell hh,smul_eq_mul,mul_comm]
    unfold g
    exact abs_le.mpr ⟨by linarith [hb y], by linarith [hf.nonneg y]⟩
  have v : (∫ y, f y * g y ^ 2) ≤ F*bias f (1/m) 0 := by
    have i := (hf.memLp.sub (memLp_avg (a := 0) hh hf.memLp)).integrable_sq
    unfold bias
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun y =>
      mul_nonneg (hf.nonneg y) (sq_nonneg _)) (i.const_mul F) ?_
    refine .of_forall fun y => ?_
    change f y * (avg f (1/m) 0 y - f y)^2 ≤ F * (f y - avg f (1/m) 0 y)^2
    rw [sub_sq_comm]
    exact mul_le_mul_of_nonneg_right (hb y) (sq_nonneg _)
  have t := hf.sum_tail hg b ht.le ht' n (n*θ*F*bias f (1/m) 0 + x/θ)
  have := hf.isProbability_sample n
  refine (measureReal_mono ?_).trans (t.trans ?_)
  · intro X hX
    have e : (∑ i, g (X i)) - n * ∫ y, f y * g y = n * slopePart f m X := by
      rw [hf.integral_eq (g := fun y => f y * g y) (by intro y hy; simp [hy]),slopePart]
      simp only [g, mul_comm (f _)]
      have hn' : (n:ℝ) ≠ 0 := by positivity
      field_simp
    change _ ≤ |(∑ i, g (X i)) - n * ∫ y, f y * g y|
    rw [e,abs_mul,Nat.abs_cast]
    have a := mul_le_mul_of_nonneg_left hX.out (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [mul_add,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at a
    linarith
  · gcongr
    rw [mul_add θ,mul_div_cancel₀ _ ht.ne']
    linarith [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (n:ℝ)*θ^2)]

theorem uniform_linear (hf : UnitH1 f f') (hF : 1 ≤ F) (hb : ∀ y, f y ≤ F)
    (ht : 0 < θ) (ht' : 2*θ*F ≤ 1) (hn : 0 < n) :
    (sampleLaw f n).real {X | ∃ m : ℕ, 0 < m ∧ m ≤ n^4 ∧
      θ*F*bias f (1/m) 0 + 20*log n/θ/n ≤ |slopePart f m X|} ≤ 2/(n:ℝ)^16 := by
  have := hf.isProbability_sample n
  let A := fun m : ℕ => {X : Fin n → ℝ |
    θ*F*bias f (1/m) 0 + 20*log n/θ/n ≤ |slopePart f m X|}
  refine (measureReal_mono (s₂ := ⋃ m ∈ Icc 1 (n^4), A m) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun m hm =>
      linear_tail hf hF hb ht ht' hn (mem_Icc.mp hm).1 (20*log n)).trans_eq ?_))
  · rintro X ⟨m,a,b,c⟩
    exact Set.mem_iUnion₂.mpr ⟨m,mem_Icc.mpr ⟨a,b⟩,c⟩
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_pow,exp_neg,
      show 20*log n = log ((n:ℝ)^20) by rw [log_pow]; norm_num, exp_log (by positivity)]
    field_simp

end OracleCount.RegularSecond.AIC
