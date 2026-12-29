module
public import GridCounts.ConeSampleExample
public import GridH1.CountOrder
import Mathlib.Tactic

/-! # From count errors on scale J to the ratio of occupied counts

For oracle/notes/ratio-one-general.md, §§1 and 5, conclusion of
Theorem 1. The lower bound for the least oracle count works for
every tied minimizer. Its constant may depend on the failure probability.
We use outer probabilities, so no measurable tie breaking is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open SharpRisk GeneralPilot

/-- The count difference is o_P(J) simultaneously over all pairs of fits. -/
def CountClose (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (G : ℕ → ℕ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop,
    (iidLaw (densLaw f) n).real {X | ∃ B D, GridFit f X (G n) B ∧ GridFit (g n X) X (G n) D ∧
      ε * (cubeTime n * ((G n:ℝ)/cubeTime n)^((1:ℝ)/5)) <
        |(occupied X D:ℝ) - occupied X B|} ≤ η

/-- The pilot to oracle ratio converges in probability to one, including all ties. -/
def RatioOne (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (G : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
    (iidLaw (densLaw f) n).real {X | ∃ B D, GridFit f X (G n) B ∧ GridFit (g n X) X (G n) D ∧
      ε < |(occupied X D:ℝ) / occupied X B - 1|}) atTop (𝓝 0)

variable {f : ℝ → ℝ} {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {G : ℕ → ℕ}

/-- For every large sample size and every sample both sets of fits are nonempty. -/
theorem SampleRegime.gridFit_pair_exists (hG : SampleRegime cubeTime (fun n => G n))
    (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) :
    ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, ∃ B D, GridFit f X (G n) B ∧ GridFit (g n X) X (G n) D := by
  filter_upwards [hG.size] with n hn X
  obtain ⟨B,hB⟩ := GridH1.gridFit_exists f X (Nat.cast_pos.mp hn)
  obtain ⟨D,hD⟩ := GridH1.gridFit_exists (g n X) X (Nat.cast_pos.mp hn)
  exact ⟨B,D,hB,hD⟩

private theorem gridFit_event {n k : ℕ} {q : (Fin n → ℝ) → ℝ → ℝ}
    (hq : ∀ B, Measurable fun X => histLoss (q X) X B) (B : ↥(gridPartitions k)) :
    MeasurableSet {X | GridFit (q X) X k B.val} := by
  have he : {X | GridFit (q X) X k B.val} =
      ⋂ C : ↥(gridPartitions k), {X | histLoss (q X) X B.val ≤ histLoss (q X) X C.val} := by
    ext X
    simp only [mem_iInter,mem_ofPred_eq]
    exact ⟨fun h C => h.2 _ (mem_gridPartitions.mp C.2),
      fun h => ⟨mem_gridPartitions.mp B.2,fun C hC => h ⟨C,mem_gridPartitions.mpr hC⟩⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun C => measurableSet_le (hq B.val) (hq C.val)

/-- For a jointly measurable pilot, the event in `RatioOne` is measurable.
Take `measurable_kernelPilot` for the reflected Gaussian pilot. -/
theorem measurableSet_ratio_bad {n : ℕ} {q : (Fin n → ℝ) → ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hq : Measurable (Function.uncurry q)) (k : ℕ) (ε : ℝ) :
    MeasurableSet {X | ∃ B D, GridFit f X k B ∧ GridFit (q X) X k D ∧
      ε < |(occupied X D:ℝ) / occupied X B - 1|} := by
  have he : {X | ∃ B D, GridFit f X k B ∧ GridFit (q X) X k D ∧
      ε < |(occupied X D:ℝ) / occupied X B - 1|} =
      ⋃ B : ↥(gridPartitions k), ⋃ D : ↥(gridPartitions k),
        {X : Fin n → ℝ | GridFit f X k B.val} ∩ ({X | GridFit (q X) X k D.val} ∩
          {X | ε < |(occupied X D.val:ℝ) / occupied X B.val - 1|}) := by
    ext X
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun ⟨B,D,hB,hD,hbad⟩ =>
      ⟨⟨B,mem_gridPartitions.mpr hB.1⟩,⟨D,mem_gridPartitions.mpr hD.1⟩,hB,hD,hbad⟩,
      fun ⟨B,D,hBD⟩ => ⟨B.val,D.val,hBD⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iUnion fun D =>
    (gridFit_event (q := fun _ => f) (measurable_histLoss_fixed hf) B).inter
      ((gridFit_event (measurable_histLoss hq) D).inter (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp
          (((measurable_occupied n D.val).div (measurable_occupied n B.val)).sub_const 1))))

private theorem count_scale_eq {n : ℕ} (k : ℕ) (hn : (0:ℝ) < n) :
    cubeTime n * ((k:ℝ)/cubeTime n)^((1:ℝ)/5) = (n:ℝ)^(4/15:ℝ)*(k:ℝ)^(1/5:ℝ) := by
  unfold cubeTime
  rw [div_rpow (by positivity) (by positivity),← rpow_mul hn.le]
  rw [← mul_div_assoc,mul_comm,mul_div_assoc,← rpow_sub hn,mul_comm]
  norm_num

/-- With arbitrarily high probability all oracle fits have at least c J occupied bins. -/
theorem oracle_count_lower (hf : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hG : SampleRegime cubeTime (fun n => G n))
    (hupper : ∀ᶠ n in atTop, (G n:ℝ) ≤ (n:ℝ)^(3/4:ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real
      {X | ∃ B, GridFit f X (G n) B ∧
        (occupied X B:ℝ) < c * (cubeTime n * ((G n:ℝ)/cubeTime n)^((1:ℝ)/5))} ≤ η := by
  have := hf.prob
  obtain ⟨c,hc,hl⟩ := GridH1.grid_lower_probability hf h0 hne hη
  refine ⟨c,hc,?_⟩
  filter_upwards [hl,hG.fine.eventually_ge_atTop 1,hG.root,hupper,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with n hl hfine ht hu hn
  refine (measureReal_mono ?_).trans (hl (G n) ((one_le_div ht).mp hfine) hu)
  rintro X ⟨B,hB,hlt⟩
  rw [count_scale_eq _ hn] at hlt
  exact (GridH1.gridFit_between hB).1.trans_lt hlt

/-- Discard the event where some oracle denominator is small. On its complement
an error greater than ε in any ratio costs more than ε c J bins. -/
theorem CountClose.ratioOne_of_upper (h : CountClose f g G) (hf : H1Density f)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hG : SampleRegime cubeTime (fun n => G n))
    (hu : ∀ᶠ n in atTop, (G n:ℝ) ≤ (n:ℝ)^(3/4:ℝ)) : RatioOne f g G := by
  have := hf.prob
  intro ε hε
  refine tendsto_order.mpr ⟨fun x hx => .of_forall fun _ => hx.trans_le measureReal_nonneg,?_⟩
  intro η hη
  have hδ := div_pos hη (by norm_num : (0:ℝ) < 3)
  obtain ⟨c,hc,hl⟩ := oracle_count_lower hf h0 hne hG hu hδ
  filter_upwards [hl,h (ε*c) _ (mul_pos hε hc) hδ,hG.root,hG.size] with n hl he ht hg
  have hu := (measureReal_union_le (μ := iidLaw (densLaw f) n) _ _).trans (add_le_add hl he)
  refine (measureReal_mono ?_).trans_lt (hu.trans_lt (by linarith))
  rintro X ⟨B,D,hB,hD,hbad⟩
  by_cases hsmall : (occupied X B:ℝ) < c * (cubeTime n * ((G n:ℝ)/cubeTime n)^((1:ℝ)/5))
  · exact Or.inl ⟨B,hB,hsmall⟩
  have hlow := le_of_not_gt hsmall
  have hb : 0 < (occupied X B:ℝ) := lt_of_lt_of_le (by positivity) hlow
  refine Or.inr ⟨B,D,hB,hD,?_⟩
  rw [div_sub_one hb.ne',abs_div,abs_of_pos hb,lt_div_iff₀ hb] at hbad
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hlow hε.le).trans_lt hbad

theorem CountClose.ratioOne (h : CountClose f g G) (hf : H1Density f)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hG : SampleRegime cubeTime (fun n => G n)) {a : ℝ} (ha : a < 22/51)
    (hGa : ∀ᶠ n in atTop, (G n:ℝ) ≤ (n:ℝ)^a) : RatioOne f g G := by
  have hu : ∀ᶠ n in atTop, (G n:ℝ) ≤ (n:ℝ)^(3/4:ℝ) := by
    filter_upwards [hGa,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n hle hn
    exact hle.trans (rpow_le_rpow_of_exponent_le hn (by linarith))
  exact h.ratioOne_of_upper hf h0 hne hG hu

end OracleCount.GridCone
