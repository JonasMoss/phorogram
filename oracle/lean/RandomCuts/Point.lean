import RandomCuts.Local

/-! # The mean loss at a point

The mean over the sample and the candidates converges too, and the limit is the mean cost in a local
model that depends on the slope and the height of the density at the point. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open SharpRisk BrownianRange

variable {f g : ℝ → ℝ} {x L b c α β : ℝ} {n M : ℕ} {l w : ℕ → ℝ}

/-! ### Joint measurability -/

/-- Costs that depend on a parameter in a measurable way. -/
def CostMeas {Ω : Type} [MeasurableSpace Ω] (K : Ω → ℝ → ℝ → ℝ) : Prop :=
  ∀ u v : Ω → ℝ, Measurable u → Measurable v → Measurable fun o => K o (u o) (v o)

theorem grow_joint {Ω : Type} [MeasurableSpace Ω] {K : Ω → ℝ → ℝ → ℝ} (hK : CostMeas K) (d : ℕ) :
    ∀ {V : Ω → Tree (Fin M → ℝ)} {u v : Ω → ℝ}, Measurable V → Measurable u → Measurable v →
    Measurable fun o => grow (K o) d (V o) (u o) (v o) := by
  induction d with
  | zero => intro V u v _ hu hv; exact hK u v hu hv
  | succ d ih =>
    intro V u v hV hu hv
    have hU : Measurable fun o => V o [] := (measurable_pi_apply []).comp hV
    have hp (i) : Measurable fun o => place (u o) (v o) (V o [] i) :=
      hu.add ((hv.sub hu).mul ((measurable_pi_apply i).comp hU))
    have ha (i) := (hK _ _ hu (hp i)).add (hK _ _ (hp i) hv)
    refine atBest_meas (fun i => ?_)
      (fun i => (ih ((below_meas _).comp hV) hu (hp i)).add (ih ((below_meas _).comp hV) (hp i) hv)) (hK u v hu hv)
    have e : {o | BestCut (K o) (u o) (v o) (V o []) i} =
        {o | K o (u o) (place (u o) (v o) (V o [] i)) + K o (place (u o) (v o) (V o [] i)) (v o) < K o (u o) (v o)} ∩
        ⋂ j, {o | K o (u o) (place (u o) (v o) (V o [] i)) + K o (place (u o) (v o) (V o [] i)) (v o) ≤
          K o (u o) (place (u o) (v o) (V o [] j)) + K o (place (u o) (v o) (V o [] j)) (v o)} := by
      ext o; simp [BestCut]
    rw [e]
    exact (measurableSet_lt (ha i) (hK u v hu hv)).inter
      (MeasurableSet.iInter fun j => measurableSet_le (ha i) (ha j))

theorem lastCost_joint {Ω : Type} [MeasurableSpace Ω] {K : Ω → ℝ → ℝ → ℝ} (hK : CostMeas K)
    {V : Ω → Tree (Fin M → ℝ)} (hV : Measurable V) (a c : ℝ) :
    Measurable fun o => lastCost (K o) (V o) a c :=
  Measurable.iInf fun d => grow_joint hK d hV measurable_const measurable_const

theorem binLoss_formula (hf : Continuous f) (X : Fin n → ℝ) (s t : ℝ) :
    binLossOf f X s t = (prim (fun u => f u^2) t - prim (fun u => f u^2) s)
        - 2*sampleHeight X s t * (prim f t - prim f s) + (t-s)*sampleHeight X s t^2 := by
  have h2 : Continuous fun u => f u^2 := hf.pow 2
  rw [binLossOf, prim_sub hf, prim_sub h2]
  have i1 : IntervalIntegrable (fun u => f u^2) volume s t := (hf.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => 2*sampleHeight X s t * f u) volume s t :=
    (hf.const_mul _).intervalIntegrable _ _
  have e (u : ℝ) : (f u - sampleHeight X s t)^2 = f u^2 - 2*sampleHeight X s t * f u + sampleHeight X s t^2 := by ring
  simp only [e]
  rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]

theorem binLoss_meas (hf : Continuous f) (n : ℕ) {Ω : Type} [MeasurableSpace Ω] {X : Ω → Fin n → ℝ}
    (hX : Measurable X) : CostMeas fun o => binLossOf f (X o) := by
  intro u v hu hv
  have hm : Measurable fun o => sampleMass (X o) (u o) (v o) := by
    unfold sampleMass
    refine (Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const).div_const _
    have hi : Measurable fun o => X o i := (measurable_pi_apply i).comp hX
    exact (measurableSet_le hu hi).inter (measurableSet_lt hi hv)
  have hh : Measurable fun o => sampleHeight (X o) (u o) (v o) := hm.div (hv.sub hu)
  have p1 := (prim_cont hf).measurable
  have p2 := (prim_cont (hf.pow 2)).measurable
  have a1 := p1.comp hu
  have a2 := p1.comp hv
  have a3 := p2.comp hu
  have a4 := p2.comp hv
  simp only [binLoss_formula hf]
  exact ((a4.sub a3).sub ((hh.const_mul 2).mul (a2.sub a1))).add ((hv.sub hu).mul (hh.pow_const 2))

theorem winCost_meas (hf : Continuous f) (n : ℕ) (l w : ℝ) {Ω : Type} [MeasurableSpace Ω] {X : Ω → Fin n → ℝ}
    (hX : Measurable X) : CostMeas fun o => winCost f (X o) l w := fun _ _ hu hv =>
  (binLoss_meas hf n hX _ _ ((hu.const_mul w).const_add l) ((hv.const_mul w).const_add l)).const_mul _

theorem mix_meas (α β : ℝ) {Ω : Type} [MeasurableSpace Ω] {W : Ω → Path} (hW : Measurable W) :
    CostMeas fun o => mix α β (W o) := by
  intro u v hu hv
  have ev {φ : Ω → ℝ} (h : Measurable φ) : Measurable fun o => W o (φ o) := eval_joint.comp (h.prodMk hW)
  exact ((((hv.sub hu).pow_const 3).const_mul α).div_const 12).add
    (((((ev hv).sub (ev hu)).pow_const 2).const_mul β).div (hv.sub hu))

/-! ### Many rounds -/

theorem last_near {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → ℝ → ℝ → ℝ}
    {B : ℝ → ℝ → ℝ} {N : Ω → ℝ → ℝ → ℝ} {q : ℝ → ℝ} (hK : ∀ s t, Measurable fun o => K o s t)
    (h : ∀ o, Parts (K o) B (N o) q) (hi : Integrable (fun o => K o 0 1) P) {V : Tree (Fin M → ℝ)}
    (hV : Inside V) (d : ℕ) :
    Integrable (fun o => lastCost (K o) V 0 1) P ∧ 0 ≤ ∫ o, lastCost (K o) V 0 1 ∂P ∧
    ∫ o, lastCost (K o) V 0 1 ∂P ≤ ∫ o, grow (K o) d V 0 1 ∂P ∧
    ∫ o, grow (K o) d V 0 1 ∂P ≤ ∫ o, lastCost (K o) V 0 1 ∂P + longest d V^2 * (q 1 - q 0) := by
  have mem (o) := lastCost_mem (h o).nonneg hV le_rfl one_pos le_rfl
  have i1 : Integrable (fun o => lastCost (K o) V 0 1) P :=
    hi.mono' (lastCost_measurable hK V 0 1).aestronglyMeasurable (ae_of_all _ fun o => by
      rw [Real.norm_of_nonneg (mem o 0).1]; exact (mem o 0).2)
  have i2 : Integrable (fun o => grow (K o) d V 0 1) P :=
    hi.mono' (grow_measurable hK d V 0 1).aestronglyMeasurable (ae_of_all _ fun o => by
      rw [Real.norm_of_nonneg (grow_nonneg (h o).nonneg d hV le_rfl one_pos le_rfl)]
      exact grow_anti _ V 0 1 (Nat.zero_le d))
  refine ⟨i1, integral_nonneg fun o => (mem o 0).1, integral_mono i1 i2 fun o => (mem o d).2, ?_⟩
  refine (integral_mono i2 (i1.add (integrable_const _)) fun o => (h o).grow_near hV d).trans_eq ?_
  rw [integral_add' i1 (integrable_const _)]; simp

/-- The limit for fixed candidates. -/
theorem last_limit (hD : Dens f g) (h : Zoom l w x L) (hd : HasDerivAt f b x) (hv : 0 < f x)
    (hq : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u^2) c x)
    {V : Tree (Fin M → ℝ)} (hV : Inside V) (hA : Apart V) (hl : Tendsto (fun d => longest d V) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ X : Fin n → ℝ, lastCost (winCost f X (l n) (w n)) V 0 1 ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ W : Path, lastCost (mix (L*b^2) (f x) W) V 0 1 ∂wiener)) := by
  have := hD.prob
  have hL : 0 ≤ L := ge_of_tendsto' h.cube fun n => by have := h.pos n; positivity
  have hα : 0 ≤ L*b^2 := by positivity
  have a1 (n d : ℕ) := last_near (P := iidLaw (densLaw f) n) (fun s t => winCost_measurable hD.cont n (l n) (w n) s t)
    (fun X => win_parts hD X (l := l n) (h.pos n)) (root_mean hD n (h.pos n) (h.left n) (h.right n)).1 hV d
  have a2 (d : ℕ) := last_near (P := wiener) (K := fun W : Path => mix (L*b^2) (f x) W)
    (fun s t => mix_meas (L*b^2) (f x) measurable_id _ _ measurable_const measurable_const)
    (fun W => mix_parts hα hv.le W) (mix_root _ _).1 hV d
  have hQ := h.energy hq
  set Q : ℕ → ℝ := fun n => n*w n^2 * (∫ u in (0:ℝ)..(l n+w n*1), g u^2) - n*w n^2 * ∫ u in (0:ℝ)..(l n+w n*0), g u^2
  have hc : 0 ≤ L*c := ge_of_tendsto' hQ fun n => by
    have hw := h.pos n
    have : 0 ≤ ∫ u in (l n+w n*0)..(l n+w n*1), g u^2 :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
    rw [← intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _)] at this
    simp only [Q]; rw [← mul_sub]; positivity
  set R := max (L*c+1) (L*b^2) + 1 with hR
  have hR0 : 0 < R := by have := le_max_left (L*c+1) (L*b^2); linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : Tendsto (fun d => longest d V^2 * R) atTop (𝓝 0) := by
    have := (hl.pow 2).mul_const R
    simpa using this
  obtain ⟨d, hd1⟩ := (h2.eventually_lt_const (show 0 < ε/3 by positivity)).exists
  have h3 := grow_limit hD h hd hv hV hA d
  filter_upwards [Metric.tendsto_nhds.mp h3 (ε/3) (by positivity), hQ.eventually_lt_const (lt_add_one _)] with n e1 e2
  obtain ⟨-, -, b2, b3⟩ := a1 n d
  obtain ⟨-, -, c2, c3⟩ := a2 d
  have e3 : longest d V^2 * Q n ≤ longest d V^2 * R :=
    mul_le_mul_of_nonneg_left (by have := le_max_left (L*c+1) (L*b^2); linarith) (sq_nonneg _)
  have e4 : longest d V^2 * (L*b^2*1 - L*b^2*0) ≤ longest d V^2 * R :=
    mul_le_mul_of_nonneg_left (by have := le_max_right (L*c+1) (L*b^2); linarith) (sq_nonneg _)
  have b3' := b3.trans (add_le_add le_rfl e3)
  have c3' := c3.trans (add_le_add le_rfl e4)
  rw [Real.dist_eq, abs_lt] at e1 ⊢
  constructor <;> linarith [e1.1, e1.2]

/-! ### The mean over the candidates -/

/-- The mean cost of greedy splitting in the local model on [0,1] with bias α(t-s)³/12 and noise
β(w t - w s)²/(t-s). -/
def modelCost (M : ℕ) (α β : ℝ) : ℝ := ∫ V, ∫ W : Path, lastCost (mix α β W) V 0 1 ∂wiener ∂cutLaw M

/-- The mean loss of greedy splitting on a window of a sample, times n. -/
def windowRisk (M : ℕ) (f : ℝ → ℝ) (n : ℕ) (l w : ℝ) : ℝ :=
  ∫ V, ∫ X : Fin n → ℝ, lastCost (winCost f X l w) V 0 1 ∂iidLaw (densLaw f) n ∂cutLaw M

/-- An upper bound for the loss of one bin. -/
def rootBound (f g : ℝ → ℝ) (n : ℕ) (l w : ℝ) : ℝ :=
  n * w^2 * (∫ u in l..(l+w), g u^2) + (prim f (l+w) - prim f l)/w

theorem inner_bound (hD : Dens f g) (n : ℕ) {l w : ℝ} (hw : 0 < w) (hl : 0 ≤ l) (hr : l + w ≤ 1)
    {V : Tree (Fin M → ℝ)} (hV : Inside V) :
    Integrable (fun X : Fin n → ℝ => lastCost (winCost f X l w) V 0 1) (iidLaw (densLaw f) n) ∧
    0 ≤ ∫ X : Fin n → ℝ, lastCost (winCost f X l w) V 0 1 ∂iidLaw (densLaw f) n ∧
    ∫ X : Fin n → ℝ, lastCost (winCost f X l w) V 0 1 ∂iidLaw (densLaw f) n ≤ rootBound f g n l w := by
  have := hD.prob
  have h1 := root_mean hD n hw hl hr
  obtain ⟨i, a, b, -⟩ := last_near (P := iidLaw (densLaw f) n) (fun s t => winCost_measurable hD.cont n l w s t)
    (fun X => win_parts hD X (l := l) hw) h1.1 hV 0
  refine ⟨i, a, b.trans (h1.2.trans (add_le_add ?_ le_rfl))⟩
  have h2 := mul_le_mul_of_nonneg_left (bias_le_energy hD (show l ≤ l+w by linarith)) (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_zero, mul_one, add_zero]
  exact h2.trans_eq (by ring)

theorem rootBound_nonneg (hD : Dens f g) (n : ℕ) {l w : ℝ} (hw : 0 < w) : 0 ≤ rootBound f g n l w := by
  have h1 := sub_nonneg.mpr (hD.mono (show l ≤ l+w by linarith))
  have h2 : 0 ≤ ∫ u in l..(l+w), g u^2 := intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  unfold rootBound; positivity

theorem windowRisk_mem (hD : Dens f g) (n : ℕ) {l w : ℝ} (hw : 0 < w) (hl : 0 ≤ l) (hr : l + w ≤ 1) :
    0 ≤ windowRisk M f n l w ∧ windowRisk M f n l w ≤ rootBound f g n l w := by
  have h := inside_ae.mono fun V (hV : Inside V) => (inner_bound (M := M) hD n hw hl hr hV).2
  refine ⟨integral_nonneg_of_ae (h.mono fun V hV => hV.1), ?_⟩
  refine (integral_mono_of_nonneg (h.mono fun V hV => hV.1) (integrable_const (rootBound f g n l w))
    (h.mono fun V hV => hV.2)).trans_eq (by simp)

theorem rootBound_tendsto (hD : Dens f g) (h : Zoom l w x L)
    (hq : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u^2) c x) :
    Tendsto (fun n => rootBound f g n (l n) (w n)) atTop (𝓝 (L*c + f x)) := by
  have h1 := h.mass hD.cont (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one] at h1
  refine ((h.energy hq).add h1).congr fun n => ?_
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _), rootBound, mul_zero, mul_one,
    add_zero]

theorem mix_bound (hα : 0 ≤ α) (hβ : 0 ≤ β) {V : Tree (Fin M → ℝ)} (hV : Inside V) :
    Integrable (fun W : Path => lastCost (mix α β W) V 0 1) wiener ∧
    0 ≤ ∫ W : Path, lastCost (mix α β W) V 0 1 ∂wiener ∧
    ∫ W : Path, lastCost (mix α β W) V 0 1 ∂wiener ≤ α/12 + β := by
  obtain ⟨i, a, b, -⟩ := last_near (P := wiener) (K := fun W : Path => mix α β W)
    (fun s t => mix_meas α β measurable_id _ _ measurable_const measurable_const)
    (fun W => mix_parts hα hβ W) (mix_root _ _).1 hV 0
  exact ⟨i, a, b.trans_eq (mix_root _ _).2⟩

theorem modelCost_mem (hα : 0 ≤ α) (hβ : 0 ≤ β) : 0 ≤ modelCost M α β ∧ modelCost M α β ≤ α/12 + β := by
  have h := inside_ae.mono fun V (hV : Inside V) => (mix_bound (M := M) hα hβ hV).2
  refine ⟨integral_nonneg_of_ae (h.mono fun V hV => hV.1), ?_⟩
  exact (integral_mono_of_nonneg (h.mono fun V hV => hV.1) (integrable_const (α/12+β))
    (h.mono fun V hV => hV.2)).trans_eq (by simp)

/-- **The mean loss near a point** converges to the mean cost in the local model. -/
theorem point_limit (hD : Dens f g) (h : Zoom l w x L) (hd : HasDerivAt f (g x) x)
    (hq : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u^2) (g x^2) x) :
    Tendsto (fun n => windowRisk M f n (l n) (w n)) atTop (𝓝 (modelCost M (L*g x^2) (f x))) := by
  have hr := rootBound_tendsto hD h hq
  rcases (hD.nonneg x).eq_or_lt with h0 | h0
  · -- the density vanishes, and so does its derivative
    have hg : g x = 0 := by
      have hm : IsLocalMin f x := Eventually.of_forall fun y => by rw [← h0]; exact hD.nonneg y
      exact hm.hasDerivAt_eq_zero hd
    have e : modelCost M (L*g x^2) (f x) = 0 := by
      have := modelCost_mem (M := M) (α := L*g x^2) (β := f x) (by simp [hg]) (hD.nonneg x)
      rw [hg, ← h0] at this ⊢
      norm_num at this ⊢; linarith
    rw [e]
    rw [hg, ← h0] at hr
    exact squeeze_zero (fun n => (windowRisk_mem hD n (h.pos n) (h.left n) (h.right n)).1)
      (fun n => (windowRisk_mem hD n (h.pos n) (h.left n) (h.right n)).2) (by simpa using hr)
  obtain ⟨C, hC⟩ := hr.bddAbove_range
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const C) (fun n => ?_) ?_
  · have hm : Measurable fun p : Tree (Fin M → ℝ) × (Fin n → ℝ) => lastCost (winCost f p.2 (l n) (w n)) p.1 0 1 :=
      lastCost_joint (winCost_meas hD.cont n (l n) (w n) measurable_snd) measurable_fst 0 1
    have := hD.prob
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards [inside_ae] with V hV
    obtain ⟨-, a, b⟩ := inner_bound (M := M) hD n (h.pos n) (h.left n) (h.right n) hV
    rw [Real.norm_of_nonneg a]
    exact b.trans (hC ⟨n, rfl⟩)
  · filter_upwards [inside_ae, apart_ae, longest_tendsto M] with V h1 h2 h3
    exact last_limit hD h hd h0 hq h1 h2 h3

end OracleCount.RandomCuts
