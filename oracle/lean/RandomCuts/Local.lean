import RandomCuts.Window

/-! # Greedy splitting of a small window of a sample

For fixed candidates the mean loss of greedy splitting on a window around x converges to the mean
cost in the local model. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open SharpRisk BrownianRange

variable {f g : ℝ → ℝ} {x L b c α β : ℝ} {n M : ℕ} {l w : ℕ → ℝ} {S : Finset ℝ}

/-- Extension by zero. -/
def val (y : EuclideanSpace ℝ S) (s : ℝ) : ℝ := if h : s ∈ S then y ⟨s, h⟩ else 0

theorem val_continuous (s : ℝ) : Continuous fun y : EuclideanSpace ℝ S => val y s := by
  unfold val; split_ifs <;> fun_prop

/-- Bias B plus the noise of the values y. -/
def vecCostOf (B : ℝ → ℝ → ℝ) (y : EuclideanSpace ℝ S) (s t : ℝ) : ℝ := B s t + (val y t - val y s)^2/(t-s)

theorem vecCostOf_continuous (B : ℝ → ℝ → ℝ) (s t : ℝ) :
    Continuous fun y : EuclideanSpace ℝ S => vecCostOf B y s t := by
  have := val_continuous (S := S) s
  have := val_continuous (S := S) t
  unfold vecCostOf; fun_prop

theorem grow_measurable {Ω : Type*} [MeasurableSpace Ω] {K : Ω → ℝ → ℝ → ℝ}
    (hK : ∀ s t, Measurable fun o => K o s t) (d : ℕ) : ∀ (V : Tree (Fin M → ℝ)) a c,
    Measurable fun o => grow (K o) d V a c := by
  induction d with
  | zero => exact fun _ a c => hK a c
  | succ d ih =>
    intro V a c
    have ha (i : Fin M) := (hK a (place a c (V [] i))).add (hK (place a c (V [] i)) c)
    refine table_meas (Φ := fun T o => atBest (· ∈ T) (fun i => grow (K o) d (below false V) a (place a c (V [] i)) +
        grow (K o) d (below true V) (place a c (V [] i)) c) (K o a c))
      (B := fun o => BestCut (K o) a c (V [])) (fun i => ?_) fun T => ?_
    · have e : {o | BestCut (K o) a c (V []) i} =
          {o | K o a (place a c (V [] i)) + K o (place a c (V [] i)) c < K o a c} ∩
          ⋂ j, {o | K o a (place a c (V [] i)) + K o (place a c (V [] i)) c ≤
            K o a (place a c (V [] j)) + K o (place a c (V [] j)) c} := by ext o; simp [BestCut]
      rw [e]
      exact (measurableSet_lt (ha i) (hK a c)).inter (MeasurableSet.iInter fun j => measurableSet_le (ha i) (ha j))
    · rcases atBest_cases (· ∈ T) with ⟨i, _, e⟩ | ⟨_, e⟩ <;> simp only [e]
      exacts [(ih _ _ _).add (ih _ _ _), hK a c]

theorem noTie_measurable {Ω : Type*} [MeasurableSpace Ω] {K : Ω → ℝ → ℝ → ℝ}
    (hK : ∀ s t, Measurable fun o => K o s t) (d : ℕ) : ∀ (V : Tree (Fin M → ℝ)) a c,
    MeasurableSet {o | NoTie (K o) d V a c} := by
  induction d with
  | zero => exact fun _ _ _ => MeasurableSet.univ
  | succ d ih =>
    intro V a c
    have ha (i : Fin M) := (hK a (place a c (V [] i))).add (hK (place a c (V [] i)) c)
    simp only [NoTie, ofPred_and, ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => (measurableSet_eq_fun (ha i) (hK a c)).compl)
      (MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (ha i) (ha j)).compl) (MeasurableSet.iInter fun i => (ih _ _ _).inter (ih _ _ _)))

theorem lastCost_measurable {Ω : Type*} [MeasurableSpace Ω] {K : Ω → ℝ → ℝ → ℝ}
    (hK : ∀ s t, Measurable fun o => K o s t) (V : Tree (Fin M → ℝ)) (a c : ℝ) :
    Measurable fun o => lastCost (K o) V a c := Measurable.iInf fun d => grow_measurable hK d V a c

theorem winCost_measurable (hf : Continuous f) (n : ℕ) (l w s t : ℝ) :
    Measurable fun X : Fin n → ℝ => winCost f X l w s t := by
  rcases eq_or_ne (l+w*t) (l+w*s) with e | e
  · simp [winCost, binLossOf, e]
  · have : (fun X : Fin n → ℝ => winCost f X l w s t) = fun X : Fin n → ℝ => n * ((∫ u in (l+w*s)..(l+w*t), f u^2)
        - 2*sampleHeight X (l+w*s) (l+w*t) * (prim f (l+w*t) - prim f (l+w*s))
        + ((l+w*t)-(l+w*s))*sampleHeight X (l+w*s) (l+w*t)^2) := by
      funext X
      rw [winCost, binLossOf, prim_sub hf]
      have i1 : IntervalIntegrable (fun u => f u^2) volume (l+w*s) (l+w*t) := (hf.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun u => 2*sampleHeight X (l+w*s) (l+w*t) * f u) volume (l+w*s) (l+w*t) :=
        (hf.const_mul _).intervalIntegrable _ _
      have e (u : ℝ) : (f u - sampleHeight X (l+w*s) (l+w*t))^2 = f u^2 -
        2*sampleHeight X (l+w*s) (l+w*t) * f u + sampleHeight X (l+w*s) (l+w*t)^2 := by ring
      simp only [e]
      rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    rw [this]
    have hs : Measurable fun X : Fin n → ℝ => sampleHeight X (l+w*s) (l+w*t) :=
      (measurable_sampleMass n _ _).div_const _
    fun_prop

/-- One bin on the window. -/
theorem root_mean (hD : Dens f g) (n : ℕ) {l w : ℝ} (hw : 0 < w) (hl : 0 ≤ l) (hr : l + w ≤ 1) :
    Integrable (fun X : Fin n → ℝ => winCost f X l w 0 1) (iidLaw (densLaw f) n) ∧
    ∫ X : Fin n → ℝ, winCost f X l w 0 1 ∂iidLaw (densLaw f) n ≤
      n * bias f (l+w*0) (l+w*1) + (prim f (l+w) - prim f l)/w := by
  have := hD.prob
  have hF : 0 ≤ (prim f (l+w) - prim f l)/w := div_nonneg (sub_nonneg.mpr (hD.mono (by linarith))) hw.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · simp [winCost]
    · simpa [winCost] using hF
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := hD.mass_var hn hl (show l ≤ l+w by linarith) hr
  have e (X : Fin n → ℝ) : winCost f X l w 0 1 = n * bias f (l+w*0) (l+w*1) + n/w * massErr f X l (l+w)^2 := by
    rw [winCost, binLossOf_bias hD.cont X (by linarith)]
    simp only [mul_zero, mul_one, add_zero, add_sub_cancel_left]
    ring
  simp only [e]
  refine ⟨(integrable_const _).add (h1.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (h1.const_mul _), integral_const, integral_const_mul]
  simp only [probReal_univ, one_smul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  field_simp

theorem mix_root (α β : ℝ) : Integrable (fun W : Path => mix α β W 0 1) wiener ∧
    ∫ W : Path, mix α β W 0 1 ∂wiener = α/12 + β := by
  have h1 : Integrable (fun W : Path => W 1 * W 1) wiener := (eval_L2 zero_le_one).integrable_mul (eval_L2 zero_le_one)
  have e : (fun W : Path => mix α β W 0 1) =ᵐ[wiener] fun W => α/12 + β*(W 1 * W 1) := by
    filter_upwards [start_zero] with W h
    rw [mix, h]; ring
  refine ⟨((integrable_const _).add (h1.const_mul _)).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_add (integrable_const _) (h1.const_mul _), integral_const_mul,
    eval_cov zero_le_one zero_le_one]
  simp

/-- The limit for finitely many rounds and fixed candidates. -/
theorem grow_limit (hD : Dens f g) (h : Zoom l w x L) (hd : HasDerivAt f b x) (hv : 0 < f x)
    {V : Tree (Fin M → ℝ)} (hV : Inside V) (hA : Apart V) (d : ℕ) :
    Tendsto (fun n => ∫ X : Fin n → ℝ, grow (winCost f X (l n) (w n)) d V 0 1 ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ W : Path, grow (mix (L*b^2) (f x) W) d V 0 1 ∂wiener)) := by
  have := hD.prob
  set S := spots d V 0 1 with hSd
  have hS : ∀ s ∈ S, s ∈ Icc (0:ℝ) 1 := fun s hs => spots_mem d hV le_rfl one_pos le_rfl hs
  have h0S := (spots_ends d V 0 1).1
  have h1S := (spots_ends d V 0 1).2
  have hL : 0 ≤ L := ge_of_tendsto' h.cube fun n => by have := h.pos n; positivity
  let μ (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ S) :=
    ⟨(iidLaw (densLaw f) n).map (devVec f S (l n) (w n)),
      inferInstance⟩
  let ν : ProbabilityMeasure (EuclideanSpace ℝ S) :=
    ⟨wiener.map (pathVec (f x) S), inferInstance⟩
  have hμν : Tendsto μ atTop (𝓝 ν) := devVec_tendsto hD h hS (fun _ => rfl) rfl
  let B' (s t : ℝ) : ℝ := L*b^2*(t-s)^3/12
  let B (n : ℕ) (s t : ℝ) : ℝ := if 0 ≤ s ∧ s < t ∧ t ≤ 1 then (n:ℝ) * bias f (l n + w n*s) (l n + w n*t) else B' s t
  have hB (s t : ℝ) : Tendsto (fun n => B n s t) atTop (𝓝 (B' s t)) := by
    simp only [B]
    split_ifs with hst
    · exact h.bias_limit hD.cont hd hst.1 hst.2.1 hst.2.2
    · exact tendsto_const_nhds
  have hlt (n : ℕ) {s t : ℝ} (hst : s < t) : l n + w n*s < l n + w n*t := by
    have := mul_lt_mul_of_pos_left hst (h.pos n); linarith
  have hB0 (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : 0 ≤ B n s t := by
    simp only [B, ite_eq_left (show 0 ≤ s ∧ s < t ∧ t ≤ 1 from ⟨hs, hst, ht⟩)]
    exact mul_nonneg n.cast_nonneg (intervalIntegral.integral_nonneg_of_forall (hlt n hst).le fun _ => sq_nonneg _)
  have hB0' (s t : ℝ) (_ : 0 ≤ s) (hst : s < t) (_ : t ≤ 1) : 0 ≤ B' s t := by
    have := sub_pos.mpr hst
    simp only [B']; positivity
  have pos {A : ℝ → ℝ → ℝ} (hA : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → 0 ≤ A s t) (y : EuclideanSpace ℝ S) (s t : ℝ)
      (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : 0 ≤ vecCostOf A y s t := by
    have := sub_pos.mpr hst
    exact add_nonneg (hA s t hs hst ht) (by positivity)
  -- the vector gives the costs
  have eX (n : ℕ) (X : Fin n → ℝ) (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S) (hst : s < t) :
      vecCostOf (B n) (devVec f S (l n) (w n) X) s t = winCost f X (l n) (w n) s t := by
    have h1 := hS s hs
    have h2 := hS t ht
    rw [winCost_eq hD.cont X (h.pos n) h1.1 hst, vecCostOf]
    simp only [B, ite_eq_left (show 0 ≤ s ∧ s < t ∧ t ≤ 1 from ⟨h1.1, hst, h2.2⟩), val, dite_eq_left hs, dite_eq_left ht]
    rfl
  have eW (W : Path) (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S) :
      vecCostOf B' (pathVec (f x) S W) s t = mix (L*b^2) (f x) W s t := by
    simp only [vecCostOf, B', val, dite_eq_left hs, dite_eq_left ht, pathVec, mix]
    rw [← mul_sub, mul_pow, Real.sq_sqrt hv.le]
  have gX (n : ℕ) (X : Fin n → ℝ) : grow (vecCostOf (B n) (devVec f S (l n) (w n) X)) d V 0 1 =
      grow (winCost f X (l n) (w n)) d V 0 1 := (spots_congr d hV one_pos fun s hs t ht => eX n X s t hs ht).1
  have gW (W : Path) := spots_congr (K := vecCostOf B' (pathVec (f x) S W)) (K' := mix (L*b^2) (f x) W) d hV one_pos
    fun s hs t ht _ => eW W s t hs ht
  have cont (y : EuclideanSpace ℝ S) (s t : ℝ) : Tendsto (fun p : ℕ × EuclideanSpace ℝ S => vecCostOf (B p.1) p.2 s t)
      (atTop ×ˢ 𝓝 y) (𝓝 (vecCostOf B' y s t)) := by
    have h1 : Continuous fun y : EuclideanSpace ℝ S => (val y t - val y s)^2/(t-s) := by
      have := val_continuous (S := S) s
      have := val_continuous (S := S) t
      fun_prop
    exact ((hB s t).comp tendsto_fst).add ((h1.tendsto y).comp tendsto_snd)
  have mc {A : ℝ → ℝ → ℝ} (s t : ℝ) : Measurable fun y : EuclideanSpace ℝ S => vecCostOf A y s t :=
    (vecCostOf_continuous A s t).measurable
  have le0 {A : ℝ → ℝ → ℝ} (y : EuclideanSpace ℝ S) : grow (vecCostOf A y) d V 0 1 ≤ vecCostOf A y 0 1 :=
    grow_anti _ V 0 1 (Nat.zero_le d)
  have root (n : ℕ) := root_mean hD n (h.pos n) (h.left n) (h.right n)
  have hlim := weak_varying hμν (φ := fun n y => grow (vecCostOf (B n) y) d V 0 1)
    (G := fun n y => vecCostOf (B n) y 0 1) (φ' := fun y => grow (vecCostOf B' y) d V 0 1)
    (G' := fun y => vecCostOf B' y 0 1) (fun n => grow_measurable mc d V 0 1) (grow_measurable mc d V 0 1)
    (fun n => mc 0 1) (mc 0 1) (fun n y => grow_nonneg (pos (hB0 n) y) d hV le_rfl one_pos le_rfl)
    (fun y => grow_nonneg (pos hB0' y) d hV le_rfl one_pos le_rfl) (fun n y => le0 y) (fun y => le0 y) ?_
    (ae_of_all _ fun y => cont y 0 1) (fun n => ?_) ?_
    (b := fun n => (n:ℝ) * bias f (l n+w n*0) (l n+w n*1) + (prim f (l n+w n) - prim f (l n))/w n) (fun n => ?_) ?_
  · -- rewrite both sides
    have e1 (n : ℕ) : ∫ y, grow (vecCostOf (B n) y) d V 0 1 ∂(μ n : Measure (EuclideanSpace ℝ S)) =
        ∫ X : Fin n → ℝ, grow (winCost f X (l n) (w n)) d V 0 1 ∂iidLaw (densLaw f) n := by
      change ∫ y, _ ∂(iidLaw (densLaw f) n).map _ = _
      rw [integral_map (devVec_meas f S _ _).aemeasurable (grow_measurable mc d V 0 1).aestronglyMeasurable]
      simp only [gX]
    have e2 : ∫ y, grow (vecCostOf B' y) d V 0 1 ∂(ν : Measure (EuclideanSpace ℝ S)) =
        ∫ W : Path, grow (mix (L*b^2) (f x) W) d V 0 1 ∂wiener := by
      change ∫ y, _ ∂wiener.map _ = _
      rw [integral_map (pathVec_meas (f x) S).aemeasurable (grow_measurable mc d V 0 1).aestronglyMeasurable]
      simp only [fun W => (gW W).1]
    simp only [e1, e2] at hlim
    exact hlim
  · -- no ties
    have h1 : ∀ᵐ W : Path ∂wiener, NoTie (vecCostOf B' (pathVec (f x) S W)) d V 0 1 :=
      (noTie_ae hv d hV hA le_rfl one_pos).mono fun W hW => (gW W).2.mpr hW
    have h2 : ∀ᵐ y ∂(ν : Measure (EuclideanSpace ℝ S)), NoTie (vecCostOf B' y) d V 0 1 :=
      (ae_map_iff (pathVec_meas (f x) S).aemeasurable (noTie_measurable mc d V 0 1)).mpr h1
    exact h2.mono fun y hy => grow_continuous (cont y) d hy
  · change Integrable _ ((iidLaw (densLaw f) n).map _)
    rw [integrable_map_measure (mc 0 1).aestronglyMeasurable (devVec_meas f S _ _).aemeasurable]
    exact (root n).1.congr (ae_of_all _ fun X => (eX n X 0 1 h0S h1S one_pos).symm)
  · change Integrable _ (wiener.map _)
    rw [integrable_map_measure (mc 0 1).aestronglyMeasurable (pathVec_meas (f x) S).aemeasurable]
    exact (mix_root _ _).1.congr (ae_of_all _ fun W => (eW W 0 1 h0S h1S).symm)
  · change ∫ y, _ ∂(iidLaw (densLaw f) n).map _ ≤ _
    rw [integral_map (devVec_meas f S _ _).aemeasurable (mc 0 1).aestronglyMeasurable]
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun X => ?_)) (root n).2
    exact eX n X 0 1 h0S h1S one_pos
  · have e : ∫ y, vecCostOf B' y 0 1 ∂(ν : Measure (EuclideanSpace ℝ S)) = L*b^2/12 + f x := by
      change ∫ y, _ ∂wiener.map _ = _
      rw [integral_map (pathVec_meas (f x) S).aemeasurable (mc 0 1).aestronglyMeasurable, ← (mix_root _ _).2]
      exact integral_congr_ae (ae_of_all _ fun W => eW W 0 1 h0S h1S)
    rw [e]
    have h1 := h.bias_limit hD.cont hd le_rfl one_pos le_rfl
    have h2 := h.mass hD.cont (right_mem_Icc.mpr zero_le_one)
    simp only [mul_one] at h2
    have h3 := h1.add h2
    rwa [show L*b^2*(1-0)^3/12 = L*b^2/12 by ring] at h3

end OracleCount.RandomCuts
