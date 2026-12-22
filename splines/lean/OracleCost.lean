import PilotRisk

namespace Phorograms.Pilot
open MeasureTheory ProbabilityTheory Histogram Placement Set
noncomputable section

/-- The sharp integrand in terms of local squared-bias and variance coefficients. -/
def value (a b : ℝ) := 3/2 * (2*a*b^2)^((1:ℝ)/3)
def oracle (f g : ℝ → ℝ) := ∫ x in (0:ℝ)..1, value (g x^2/12) (f x)

lemma value_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    value a b = 3*b*best a b/2 := by
  have he : 2*a*b^2 = (b*best a b)^3 := by
    rw [mul_pow, cube a b ha hb]
    field_simp
  have ht : 0 ≤ best a b := by unfold best; positivity
  unfold value
  rw [he, ← Real.rpow_natCast_mul (by positivity)]
  norm_num
  ring

lemma value_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    value a b ≤ cost a b q := by
  rcases hb.eq_or_lt with e|h
  · subst b
    simp [value, cost]
    positivity
  rw [value_eq ha h]
  exact sharp ha h hq

lemma value_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    value a b ≤ value c d := by
  unfold value
  gcongr
  linarith

lemma value_cont {α : Type*} [TopologicalSpace α] {s : Set α} {a b : α → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x => value (a x) (b x)) s := by
  unfold value
  exact continuousOn_const.mul (((continuousOn_const.mul ha).mul (hb.pow 2)).rpow_const
    (fun _ _ => Or.inr (by norm_num)))

variable {f g d : ℝ → ℝ}

lemma cont_inc (hi : IntervalIntegrable g volume 0 1)
    (inc : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → f y - f x = ∫ t in x..y, g t) :
    ContinuousOn f (Icc 0 1) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hc
  apply (hc.add (continuousOn_const (c := f 0))).congr
  intro x hx
  simp [← inc 0 x le_rfl hx.1 hx.2]

/-- Uniform continuity with one parameter also covers regularization at zero. -/
lemma small_change (H : Density f g) (H2 : Second g d) {ε : ℝ} (he : 0 < ε) :
    ∃ τ ρ : ℝ, 0 < τ ∧ 0 < ρ ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ ρ →
      value (g x^2/12+τ) (f x+τ) ≤ value (g y^2/12) (f y) + ε ∧
      g y^2/12 ≤ g x^2/12+τ ∧ f y ≤ f x+τ := by
  let I := Icc (0:ℝ) 1
  have cf := cont_inc H.hd H.inc
  have cg := cont_inc H2.hd H2.inc
  have ca : ContinuousOn (fun x => g x^2/12) I := (cg.pow 2).div_const _
  have pr : MapsTo Prod.fst (I ×ˢ I) I := fun _ hx => hx.1
  have c1 : ContinuousOn (fun p : ℝ × ℝ => g p.1^2/12+p.2) (I ×ˢ I) :=
    (ca.comp continuous_fst.continuousOn pr).add continuous_snd.continuousOn
  have c2 : ContinuousOn (fun p : ℝ × ℝ => f p.1+p.2) (I ×ˢ I) :=
    (cf.comp continuous_fst.continuousOn pr).add continuous_snd.continuousOn
  obtain ⟨s,hs,hc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (value_cont c1 c2)) ε he
  let τ := min (s/2) 1
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨u,hu,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) τ ht
  obtain ⟨v,hv,hg⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ca) τ ht
  refine ⟨τ,min s (min u v)/2,ht,by positivity,?_⟩
  intro x hx y hy h
  have distxy : dist x y < min s (min u v) := by
    rw [Real.dist_eq]; linarith [show 0 < min s (min u v) by positivity]
  obtain ⟨hs',hu',hv'⟩ := (lt_min_iff.mp distxy).imp_right lt_min_iff.mp
  have hi := hc (x,τ) ⟨hx,ht.le,min_le_right _ _⟩ (y,0) ⟨hy,le_rfl,zero_le_one⟩
    (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq τ, sub_zero, abs_of_pos ht]
        exact ⟨hs',lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩)
  have hf' := hf x hx y hy hu'
  have hg' := hg x hx y hy hv'
  simp only [Real.dist_eq, abs_lt, add_zero] at hi hf' hg'
  exact ⟨by linarith,by linarith,by linarith⟩

theorem near_design (H : Density f g) (H2 : Second g d) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ m M : ℝ, 0 < ρ ∧ 0 < m ∧ ∀ P : Grid, (∀ j < P.m, P.width j ≤ ρ) →
      ∃ u : ℕ → ℝ, (∀ j < P.m, m ≤ u j ∧ u j ≤ M) ∧
         Refinement.designCost P f g u ≤ oracle f g + ε := by
  obtain ⟨τ,ρ,ht,hr,hc⟩ := small_change H H2 he
  let a := fun x => g x^2/12+τ
  let b := fun x => f x+τ
  let v := fun x => best (a x) (b x)
  let V := fun x => value (g x^2/12) (f x)
  have cf := cont_inc H.hd H.inc
  have cg := cont_inc H2.hd H2.inc
  have cb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < b x :=
    add_pos_of_nonneg_of_pos (H.nonneg _ hx) ht
  have ca (x : ℝ) : 0 < a x := by unfold a; positivity
  have cv : ContinuousOn v (Icc 0 1) := by
    unfold v best a b
    exact ((continuousOn_const.mul (((cg.pow 2).div_const _).add continuousOn_const)).div
      (cf.add continuousOn_const) (fun x hx => (cb x hx).ne')).rpow_const
        (fun _ _ => Or.inr (by norm_num))
  have pv (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < v x :=
    Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (ca x)) (cb x hx)) _
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cv
  obtain ⟨t,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cv
  refine ⟨ρ,v l,v t,hr,pv l hl,?_⟩
  intro P mesh
  have left (j : ℕ) (hj : j < P.m) : P.t j ∈ Icc (0:ℝ) 1 :=
    ⟨(P.ends j hj).1, (P.ends j hj).2.1.le.trans (P.ends j hj).2.2⟩
  refine ⟨fun j => v (P.t j),fun j hj =>
    ⟨hmin (left j hj),hmax (left j hj)⟩,?_⟩
  have hV : ContinuousOn V (Icc 0 1) := value_cont ((cg.pow 2).div_const _) cf
  have hVi : IntervalIntegrable V volume 0 1 := hV.intervalIntegrable_of_Icc zero_le_one
  have hi := hVi.add (intervalIntegrable_const (c := ε))
  have loc (j : ℕ) (hj : j ∈ Finset.range P.m) :
      cost (P.mass (fun x => g x ^ 2) j / 12) (P.mass f j) (v (P.t j)) ≤
        P.mass (fun x => V x + ε) j := by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨h0,hab,h1⟩ := P.ends j hj'
    let q := v (P.t j)
    have hq := pv _ (left j hj')
    have hopt : cost (a (P.t j)) (b (P.t j)) q = value (a (P.t j)) (b (P.t j)) := by
      rw [value_eq (ca _).le (cb _ (left j hj'))]
      exact (equality (ca _).le (cb _ (left j hj')) hq).mpr rfl
    have point (y : ℝ) (hy : y ∈ Icc (P.t j) (P.t (j+1))) :
        g y^2/12/q^2 + f y*q ≤ V y + ε := by
      obtain ⟨z,hg,hf⟩ := hc _ (left j hj') y ⟨h0.trans hy.1,hy.2.trans h1⟩
        (by rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]
            have hw := mesh j hj'
            unfold Grid.width at hw
            linarith [hy.2])
      apply le_trans _ (hopt.le.trans z)
      exact add_le_add (div_le_div_of_nonneg_right hg (sq_nonneg q))
        (mul_le_mul_of_nonneg_right hf hq.le)
    have hg := (((subint H.hd2 h0 hab.le h1).div_const 12).div_const (q^2))
    have hf := (subint H.hf h0 hab.le h1).mul_const q
    have hl' := intervalIntegral.integral_mono_on hab.le (hg.add hf) (subint hi h0 hab.le h1) point
    rw [intervalIntegral.integral_add hg hf, intervalIntegral.integral_div,
      intervalIntegral.integral_div, intervalIntegral.integral_mul_const] at hl'
    exact hl'
  apply (Finset.sum_le_sum loc).trans
  rw [P.total hi, intervalIntegral.integral_add hVi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  exact le_rfl


open intervalIntegral

/-- Uniform loss lower bound on a small cell. -/
lemma local_lower (H : Density f g) {a b x η : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hη : 0 < η)
    (osc : ∀ y ∈ Icc a b, |g y-g x| ≤ η) (c : ℝ) :
    (g x^2/12-(η^2+η))/(1+η) ≤ loss f a b c / (b-a)^3 := by
  let s := g x
  have hw := sub_pos.mpr hab
  have hf := subint H.hf ha hab.le hb
  have hf2 := subint H.hf2 ha hab.le hb
  have hfi : IntervalIntegrable (fun y => (f y-c)^2) volume a b := by
    simp_rw [show ∀ y, (f y-c)^2 = f y^2-2*c*f y+c^2 by intro y; ring]
    exact (hf2.sub (hf.const_mul _)).add intervalIntegrable_const
  let C := c-f a+s*a
  have hd (y : ℝ) (hy : y ∈ Icc a b) :
      |f y-c-(s*y-C)| ≤ η*(b-a) := by
    have ht : ∀ z ∈ Set.uIoc a y, ‖g z-s‖ ≤ η := by
      rw [Set.uIoc_of_le hy.1]
      exact fun z hz => osc z ⟨hz.1.le,hz.2.trans hy.2⟩
    have hv := norm_integral_le_of_norm_le_const ht
    rw [intervalIntegral.integral_sub (subint H.hd ha hy.1 (hy.2.trans hb))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      ← H.inc a y ha hy.1 (hy.2.trans hb), Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hy.1)] at hv
    unfold C
    convert hv.trans (mul_le_mul_of_nonneg_left (show y-a ≤ b-a by linarith [hy.2]) hη.le)
      using 2
    ring_nf
  have pt (y : ℝ) (hy : y ∈ Icc a b) :
      (s*y-C)^2 ≤ (1+η)*(f y-c)^2 + (1+1/η)*(η*(b-a))^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hd y hy) 2
    rw [sq_abs] at ht
    apply le_trans _ (add_le_add_right
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+1/η)) _)
    field_simp
    nlinarith [sq_nonneg (η*(f y-c) + (f y-c-(s*y-C)))]
  have hl : IntervalIntegrable (fun y => (s*y-C)^2) volume a b :=
    (by fun_prop : Continuous fun y : ℝ => (s*y-C)^2).intervalIntegrable _ _
  have hu := integral_mono_on hab.le hl ((hfi.const_mul (1+η)).add intervalIntegrable_const) pt
  rw [intervalIntegral.integral_add (hfi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hu
  have hv : (b-a)^3*s^2/12 ≤ loss (fun y => s*y) a b C := by
    rw [loss_expand
      ((by fun_prop : Continuous fun y : ℝ => s*y).intervalIntegrable a b)
      ((by fun_prop : Continuous fun y : ℝ => (s*y)^2).intervalIntegrable a b)]
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    norm_num
    nlinarith [mul_nonneg hw.le (sq_nonneg (2*C-s*(a+b)))]
  have hv' := hv.trans hu
  change (s^2/12-(η^2+η))/(1+η) ≤ _ / _
  unfold loss
  rw [show (b-a)*((1+1/η)*(η*(b-a))^2) = (b-a)^3*(η^2+η) by field_simp] at hv'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hv']


def down (s b t : ℝ) :=
  value (max 0 ((s^2/12-(t^2+t))/(1+t))) (max 0 (b-t))

theorem lower_design (H : Density f g) (H2 : Second g d) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ P : Grid, (∀ j < P.m, P.width j ≤ ρ) →
      ∀ r : ℝ, 0 < r → oracle f g - ε ≤
        ∑ j ∈ Finset.range P.m, P.width j *
          cost (P.bias f j / (P.width j)^3) (P.mass f j / P.width j) (1/(r*P.width j)) := by
  let I := Icc (0:ℝ) 1
  have cf := cont_inc H.hd H.inc
  have cg := cont_inc H2.hd H2.inc
  have pr : MapsTo Prod.fst (I ×ˢ I) I := fun _ hx => hx.1
  have co : ContinuousOn (fun p : ℝ × ℝ => down (g p.1) (f p.1) p.2) (I ×ˢ I) := by
    have ci : ContinuousOn (fun p : ℝ × ℝ => g p.1) (I ×ˢ I) :=
      cg.comp continuous_fst.continuousOn pr
    have cj : ContinuousOn (fun p : ℝ × ℝ => f p.1) (I ×ˢ I) :=
      cf.comp continuous_fst.continuousOn pr
    have ck : ContinuousOn (fun p : ℝ × ℝ => p.2) (I ×ˢ I) := continuous_snd.continuousOn
    unfold down
    apply value_cont
    · exact continuousOn_const.sup ((((ci.pow 2).div_const _).sub
        ((ck.pow 2).add ck)).div (continuousOn_const.add ck)
        (fun p hp => by linarith [show 0 ≤ p.2 from hp.2.1]))
    · exact continuousOn_const.sup (cj.sub ck)
  obtain ⟨s,hs,hc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous co) ε he
  let η := min (s/2) 1
  have ht : 0 < η := by unfold η; positivity
  obtain ⟨u,hu,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) η ht
  obtain ⟨v,hv,hg⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cg) η ht
  refine ⟨min u v/2,by positivity,?_⟩
  intro P mesh r hr
  let V := fun x => value (g x^2/12) (f x)
  have hV : ContinuousOn V (Icc 0 1) := value_cont ((cg.pow 2).div_const _) cf
  have hVi : IntervalIntegrable V volume 0 1 := hV.intervalIntegrable_of_Icc zero_le_one
  have hi := hVi.sub (intervalIntegrable_const (c := ε))
  have loc (j : ℕ) (hj : j ∈ Finset.range P.m) :
      P.mass (fun x => V x - ε) j ≤ P.width j *
          cost (P.bias f j / (P.width j)^3) (P.mass f j / P.width j) (1/(r*P.width j)) := by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha,hab,hb⟩ := P.ends j hj'
    have hw := P.pos hj'
    have point (x : ℝ) (hx : x ∈ Icc (P.t j) (P.t (j+1))) :
        V x - ε ≤ cost (P.bias f j / (P.width j)^3)
          (P.mass f j / P.width j) (1/(r*P.width j)) := by
      have hin : x ∈ I := ⟨ha.trans hx.1,hx.2.trans hb⟩
      have hval := hc (x,0) ⟨hin,le_rfl,zero_le_one⟩ (x,η) ⟨hin,ht.le,min_le_right _ _⟩
        (by rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht]
            exact ⟨hs,lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩)
      have h0 : down (g x) (f x) 0 = V x := by
        simp [down,V,max_eq_right (H.nonneg x hin),max_eq_right (show 0 ≤ g x^2/12 by positivity)]
      rw [Real.dist_eq, h0, abs_lt] at hval
      have close (y : ℝ) (hy : y ∈ Icc (P.t j) (P.t (j+1))) :
          |g y-g x| ≤ η ∧ f x-η ≤ f y := by
        have hwidth := mesh j hj'
        unfold Grid.width at hwidth
        have hd : dist y x < min u v := by
          rw [Real.dist_eq,abs_lt]
          constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,show 0 < min u v by positivity]
        have hy' : y ∈ I := ⟨ha.trans hy.1,hy.2.trans hb⟩
        have h1 := hg y hy' x hin (lt_min_iff.mp hd).2
        have h2 := hf y hy' x hin (lt_min_iff.mp hd).1
        rw [Real.dist_eq] at h1
        rw [Real.dist_eq, abs_lt] at h2
        exact ⟨h1.le,by linarith⟩
      have hlo := local_lower H ha hab hb ht (fun y hy => (close y hy).1)
        (P.mass f j/P.width j)
      have hmass := integral_mono_on hab.le (intervalIntegrable_const (c := f x-η))
        (subint H.hf ha hab.le hb) (fun y hy => (close y hy).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmass
      have hbp : 0 ≤ P.bias f j := intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
      have hmp : 0 ≤ P.mass f j :=
        intervalIntegral.integral_nonneg hab.le fun y hy => H.nonneg _ ⟨ha.trans hy.1,hy.2.trans hb⟩
      have hbd : f x-η ≤ P.mass f j/P.width j := by
        rw [le_div_iff₀ hw, mul_comm]; exact hmass
      apply le_trans (b := down (g x) (f x) η) (by linarith [hval.2])
      exact (value_mono (le_max_left _ _) (le_max_left _ _)
        (max_le (by positivity : 0 ≤ P.bias f j/P.width j^3) hlo)
        (max_le (by positivity) hbd)).trans (value_le (by positivity) (by positivity) (by positivity))
    have hz := integral_mono_on hab.le (subint hi ha hab.le hb) intervalIntegrable_const point
    rw [intervalIntegral.integral_const, smul_eq_mul] at hz
    exact hz
  apply le_trans _ (Finset.sum_le_sum loc)
  rw [P.total hi, intervalIntegral.integral_sub hVi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  exact le_rfl


variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

theorem small_mesh_lower (H : Density f g) (H2 : Second g d) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ P : Grid, (∀ j < P.m, P.width j ≤ ρ) →
      ∀ {N : ℕ} {Y : Fin N → Ξ → ℝ} (r : ℝ), 0 < r → r^3 = N → 0 < N → Sample ν Y f →
      oracle f g - ε - (∫ x in (0:ℝ)..1, f x ^ 2)/r ≤ r^2*ν[P.error Y f] := by
  obtain ⟨ρ,hρ,hl⟩ := lower_design H H2 he
  refine ⟨ρ,hρ,?_⟩
  intro P mesh N Y r hr hrN hn S
  have h := hl P mesh r hr
  rw [← scaled_risk P hn S H.hf H.hf2 hr hrN] at h
  have hm : (∑ j ∈ Finset.range P.m, P.mass f j ^ 2 / P.width j) ≤
      ∫ x in (0:ℝ)..1, f x ^ 2 := by
    rw [← P.total H.hf2]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨ha,hab,hb⟩ := P.ends j (Finset.mem_range.mp hj)
    rw [div_le_iff₀ (P.pos (Finset.mem_range.mp hj)),mul_comm]
    exact int_sq hab.le (subint H.hf ha hab.le hb) (subint H.hf2 ha hab.le hb)
  linarith [div_le_div_of_nonneg_right hm hr.le]
end
end Phorograms.Pilot

