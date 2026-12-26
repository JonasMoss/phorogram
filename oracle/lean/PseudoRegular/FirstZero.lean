module

public import PseudoRegular.FirstZeroTime
public import PseudoRegular.FuturePair
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # Exclusion of triples anchored at the first hit -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


local notation "Path" => C(unitInterval, ℝ)

private theorem split_indep (h : IsBrownianReal W P) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    IndepFun (windowMk h 0 t) (windowMk h t (1-t)) P := by
  let a : Bool → ℝ := fun i => if i then t else 0
  let d : Bool → ℝ := fun i => if i then 1-t else t
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    cases i <;> simp [d] <;> linarith
  have hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i := by
    intro i j
    cases i <;> cases j <;> simp [a,d]
  have hi := (windowMk_indep h hd hs).indepFun (show false ≠ true by decide)
  simpa only [a,d,Bool.false_eq_true, ite_false, ite_true] using hi

private theorem avoid_given_future (h : IsBrownianReal W P)
    {t z c : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz : 0 ≤ z) (hzt : z ≤ t) :
    ∀ᵐ ω ∂P, ((z,c),windowMk h t (1-t) ω) ∉ futurePairEvent t := by
  filter_upwards [future_pair h t ht ht1 z hz hzt c,windowMk_ae h t (1-t)] with ω hω hw
  rintro ⟨u,v,hu,hv,he,hf⟩
  change t + (1-t)*v.val = 2*(t + (1-t)*u.val) - z at hv
  change windowMk h t (1-t) ω u = c at he
  change windowMk h t (1-t) ω v = c at hf
  let s := t+(1-t)*u.val-z
  have h1 : t < z+s := by unfold s; nlinarith
  have h2 : z+2*s = t+(1-t)*v.val := by unfold s; linarith
  have h3 : z+2*s ≤ 1 := by rw [h2]; nlinarith [v.property.2]
  rcases hω s (by linarith) h1 h3 with h4|h4
  · rw [show z+s = t+(1-t)*u.val by unfold s; ring, ← hw] at h4
    exact h4 he
  rw [h2, ← hw] at h4
  exact h4 hf

private theorem avoid_first_future (h : IsBrownianReal W P) (b : ℝ)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∀ᵐ ω ∂P, ((t*firstAt b (windowMk h 0 t ω), b - windowMk h 0 t ω 1),
      windowMk h t (1-t) ω) ∉ futurePairEvent t := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let F := windowMk h 0 t
  let G := windowMk h t (1-t)
  let E := {p : Path × Path | ((t*firstAt b p.1,b-p.1 1),p.2) ∉ futurePairEvent t}
  have hm : MeasurableSet E := by
    have he : Measurable (fun p : Path × Path => ((t*firstAt b p.1,b-p.1 1),p.2)) :=
      ((measurable_const.mul ((firstAt_meas b).comp measurable_fst)).prodMk
        (measurable_const.sub ((ContinuousMap.measurable_eval 1).comp measurable_fst))).prodMk
        measurable_snd
    exact he (futurePairEvent_meas t).compl
  have hF := windowMk_meas h 0 t
  have hG := windowMk_meas h t (1-t)
  have hm' : ∀ᵐ p ∂P.map (fun ω => (F ω,G ω)), p ∈ E := by
    unfold F G
    rw [(split_indep h ht ht1).map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable]
    refine (Measure.ae_prod_iff_ae_ae hm).mpr (Eventually.of_forall fun f => ?_)
    refine (ae_map_iff hG.aemeasurable (measurable_prodMk_left (x := f) hm)).mpr ?_
    have hz := mul_le_of_le_one_right ht.le (firstAt_mem b f).2
    exact avoid_given_future (c := b - f 1) h ht ht1 (mul_nonneg ht.le (firstAt_mem b f).1) hz
  exact ae_of_ae_map (hF.prodMk hG).aemeasurable hm'

private theorem firstAt_eq {b t : ℝ} (ht : 0 < t) (ht1 : t < 1) (g : ℝ → ℝ)
    {z : ℝ} (hz : IsLeast {x ∈ Icc (0:ℝ) 1 | g x = b} z) (hzt : z ≤ t)
    (f : Path) (hf : ∀ u, f u = g (t*u.val)) : t * firstAt b f = z := by
  obtain ⟨⟨⟨hz0,-⟩,hzb⟩,hmin⟩ := hz
  let u : unitInterval := ⟨z/t,div_nonneg hz0 ht.le,(div_le_iff₀ ht).mpr (by linarith)⟩
  have hu : t*u.val = z := mul_div_cancel₀ z ht.ne'
  have hbu : f u = b := by rw [hf,hu,hzb]
  obtain ⟨hm,hl⟩ := firstAt_least b f
  refine le_antisymm ((mul_le_mul_of_nonneg_left
    (hl (show u.val ∈ _ from Or.inr ⟨u,hbu,rfl⟩)) ht.le).trans_eq hu) ?_
  rcases hm with h | ⟨v,hv,hv'⟩
  · rw [h,mul_one]; exact hzt
  rw [← hv']
  exact hmin ⟨⟨mul_nonneg ht.le v.property.1,
    (mul_le_of_le_one_right ht.le v.property.2).trans ht1.le⟩,(hf v).symm.trans hv⟩

private theorem cut_first_zero (h : IsBrownianReal W P) (b : ℝ)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∀ᵐ ω ∂P, let Z := {x ∈ Icc (0:ℝ) 1 | W x.toNNReal ω = b}
      ∀ z, IsLeast Z z → ∀ s : ℝ, z ≤ t → t < z+s → z+s ∈ Z → z+2*s ∉ Z := by
  have hzero : ∀ᵐ ω ∂P, W 0 ω = 0 := by
    apply HasLaw.ae_eq_of_dirac
    rw [← gaussianReal_zero_var]
    exact h.hasLaw_eval 0
  filter_upwards [hzero,avoid_first_future h b ht ht1,windowMk_ae h 0 t,
    windowMk_ae h t (1-t)] with ω hw ha hf hg
  intro Z z hz s hzt hts h1 h2
  have he (u : unitInterval) : windowMk h 0 t ω u = W (t*u.val).toNNReal ω := by
    simp [hf,hw]
  have h3 := firstAt_eq ht ht1 (fun x => W x.toNNReal ω) hz hzt _ he
  rw [h3,he,show (1:unitInterval).val = 1 by rfl,mul_one] at ha
  have hpos := sub_pos.mpr ht1
  let u : unitInterval := ⟨(z+s-t)/(1-t), div_nonneg (by linarith) hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith [h1.1.2])⟩
  let v : unitInterval := ⟨(z+2*s-t)/(1-t), div_nonneg (by linarith) hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith [h2.1.2])⟩
  have hu : t+(1-t)*u.val = z+s := by simp [u,mul_div_cancel₀ _ hpos.ne']
  have hv : t+(1-t)*v.val = z+2*s := by simp [v,mul_div_cancel₀ _ hpos.ne']
  apply ha
  refine ⟨u,v,div_pos (by linarith) hpos,?_,?_,?_⟩
  · dsimp only; linarith
  · dsimp only; rw [hg,hu,h1.2]
  · dsimp only; rw [hg,hv,h2.2]

/-- Almost surely no equally spaced triple of hits of b in [0,1]
starts at the first hit. Reveal the past up to a rational cut strictly
between the first and second times. -/
theorem first_zero_exclusion (h : IsBrownianReal W P) (b : ℝ) :
    ∀ᵐ ω ∂P, let Z := {x ∈ Icc (0:ℝ) 1 | W x.toNNReal ω = b}
      ∀ z, IsLeast Z z → ∀ s : ℝ, 0 < s → z+s ∈ Z → z+2*s ∉ Z := by
  have hh := ae_all_iff.mpr (fun t : {t : ℚ // 0 < (t:ℝ) ∧ (t:ℝ) < 1} =>
    cut_first_zero h b t.property.1 t.property.2)
  filter_upwards [hh] with ω hω
  intro Z z hz s hs h1
  obtain ⟨t,ht,hst⟩ := exists_rat_btwn (show z < z+s by linarith)
  exact hω ⟨t,hz.1.1.1.trans_lt ht,hst.trans_le h1.1.2⟩ z hz s ht.le hst h1

end OracleCount.PseudoRegular
