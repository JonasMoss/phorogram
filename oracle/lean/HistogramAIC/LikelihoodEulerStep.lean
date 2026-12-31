module
public import HistogramAIC.LikelihoodDivergenceMoment
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic

/-! Straight displacements inside each transport fibre.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Euler

open Rate PoissonGrid Broad

open Growth MeasureTheory

variable {m n : ℕ}

def step (D : Transport n) (Z : Sample n) (t x : ℝ) := x + t * D.velocity (Z,x)

theorem fixed {D : Transport n} {Z : Sample n} {x : ℝ}
    (h : ∀ t, D.motion Z t x = x) (t : ℝ) : step D Z t x = x := by
  have hd := D.deriv Z x 0
  have hz : D.points Z 0 = Z := D.sampleBound.zero _
  rw [hz,h] at hd
  have e : D.velocity (Z,x) = 0 :=
    hd.unique (by rw [show (fun t => D.motion Z t x) = (fun _ => x) from funext h]
                  exact hasDerivAt_const _ _)
  simp [step,e]

theorem short_stable [NeZero n] {k : ℕ} {a b : Fin k → ℝ} {l r : ℝ}
    (g : Rule) (Z : Sample n) (_h : Rule.Layout a b l r) {t : ℝ}
    (ht : ∀ z, |t * (g.transport Z a b l r).velocity (Z,z)| ≤ g.δ/2) :
    Stable Z l r (step (g.transport Z a b l r) Z t) := by
  intro x y hl hxy hr hx hy
  let D := g.transport Z a b l r
  by_cases hs : |y-x-1/(n:ℝ)| ≤ g.δ
  · have off (z : ℝ) (hz : z ∈ Icc x y) : D.velocity (Z,z) = 0 := by
      apply Rule.stopped
      intro j
      apply or_iff_not_imp_right.mpr
      intro hn
      obtain ⟨h₁,h₂⟩ := not_not.mp hn
      rw [show g.guardAt Z (a j) (b j) l r Z = _ from
        g.guard_eq Z _ _ l r (f:=id) rfl rfl rfl rfl strictMono_id]
      apply gate_zero (mem_cuts ⟨hl,hxy.le.trans hr⟩ hx)
        (mem_cuts ⟨hl.trans hxy.le,hr⟩ hy) (by dsimp; linarith [(abs_le.mp hs).2,hz.2])
        hxy (by dsimp; linarith [(abs_le.mp hs).2,hz.1])
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) g.pos.le)
    change 1/(n:ℝ) ≤ step D Z t y - step D Z t x ↔ _
    simp [step,off x ⟨le_rfl,hxy.le⟩,off y ⟨hxy.le,le_rfl⟩]
  rw [abs_le] at hs
  unfold step
  constructor <;> intro e <;> by_contra he <;> push Not at he <;> apply hs <;>
    constructor <;> linarith [(abs_le.mp (ht x)).1,(abs_le.mp (ht x)).2,
      (abs_le.mp (ht y)).1,(abs_le.mp (ht y)).2,g.pos]

theorem short_map [NeZero n] {k : ℕ} {a b : Fin k → ℝ} {l r : ℝ}
    (g : Rule) (Z : Sample n) (h : Rule.Layout a b l r) {t : ℝ}
    (ht : ∀ z, |t * (g.transport Z a b l r).velocity (Z,z)| ≤ g.δ/2)
    (hm : StrictMono (step (g.transport Z a b l r) Z t)) :
    g.transport (step (g.transport Z a b l r) Z t ∘ Z) a b l r = g.transport Z a b l r := by
  have he := Rule.Layout.ends g Z a b l r h
  exact g.transport_map Z h hm (short_stable g Z h ht)
    (fixed (fun s => (he s).1) t) (fixed (fun s => (he s).2.1) t)
    (fun j => ⟨fixed (fun s => ((he s).2.2 j).1) t,fixed (fun s => ((he s).2.2 j).2) t⟩)

theorem small (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, |t| * C < δ :=
  (continuous_abs.mul continuous_const).continuousAt.eventually
    (gt_mem_nhds (by simpa : |(0:ℝ)| * C < δ))

theorem mono (D : Transport n) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ Z : Sample n, ‖Z‖ ≤ 2 →
      (∀ x, x ≤ 0 ∨ 1 ≤ x → step D Z t x = x) → StrictMono (step D Z t) := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Sample n × ℝ) 2) D.lip.locallyLipschitzOn
  filter_upwards [small K 1 zero_lt_one] with t ht Z hZ hf
  have mem (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (Z,x) ∈ Metric.closedBall (0 : Sample n × ℝ) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact max_le hZ (by linarith [hx.2])
  have hm : StrictMonoOn (step D Z t) (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    have h := hK.dist_le_mul (Z,x) (mem x hx) (Z,y) (mem y hy)
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,Real.dist_eq,
      abs_of_neg (sub_neg.mpr hxy)] at h
    have h' : |t * (D.velocity (Z,x) - D.velocity (Z,y))| < y - x := by
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left h (abs_nonneg t)).trans_lt
      rw [← mul_assoc,neg_sub]
      exact mul_lt_of_lt_one_left (sub_pos.mpr hxy) ht
    unfold step
    linarith [(abs_lt.mp h').2]
  have hr : StrictMonoOn (step D Z t) (Ici 1) := by
    intro x hx y hy he
    rwa [hf x (.inr hx),hf y (.inr hy)]
  have hl : StrictMonoOn (step D Z t) (Iic 0) := by
    intro x hx y hy he
    rwa [hf x (.inl hx),hf y (.inl hy)]
  apply hl.Iic_union_Ici
  simpa using hm.union hr (isGreatest_Icc zero_le_one) isLeast_Ici

theorem injective (v : Sample m → Sample m) (hv : LocallyLipschitz v) :
    ∀ᶠ t : ℝ in 𝓝 0, InjOn (fun x => x + t • v x) (Metric.closedBall 0 1) := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Sample m) 1) hv.locallyLipschitzOn
  filter_upwards [small K 1 zero_lt_one] with t ht
  intro x hx y hy he
  by_contra hn
  have e : x-y = t • (v y - v x) := by rw [smul_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  have h := hK.dist_le_mul _ hy _ hx
  rw [dist_eq_norm,dist_comm,dist_eq_norm] at h
  have h' := mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hn) ht
  have le := mul_le_mul_of_nonneg_left h (abs_nonneg t)
  rw [← mul_assoc,← Real.norm_eq_abs,← norm_smul,← e] at le
  exact h'.not_ge le

theorem pick_norm (a : Transport.Selector m n) (X : Sample m)
    (hx : ‖X‖ ≤ 1) : ‖Transport.pick a X‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro j
  unfold Transport.pick
  cases a j with
  | none => simp
  | some k => exact (norm_le_pi_norm X k).trans (by linarith)

variable [NeZero n] (A : Config n) (d : Fin 2) (i : Activation.Block n)

theorem same (Z : Sample n) {t : ℝ}
    (ht : ∀ z, |t * (transport A d i Z).velocity (Z,z)| ≤ (cell A).δ/2)
    (hm : StrictMono (step (transport A d i Z) Z t)) :
    transport A d i (step (transport A d i Z) Z t ∘ Z) = transport A d i Z := by
  have hl := fixed (edge A d i Z (start i) (.inl le_rfl)) t
  have hr := fixed (edge A d i Z (stop i) (.inr le_rfl)) t
  have he := count_eq hm Z (start i) (stop i)
  rw [hl,hr] at he
  by_cases hd : d = 0
  · rw [transport,ite_eq_left hd,Broad.choose,he,transport,ite_eq_left hd,Broad.choose]
  simp only [transport,hd,ite_false] at ht hm ⊢
  exact short_map (cell A) Z (layout i) ht hm

theorem into (p : Index A d i m) :
    ∀ᶠ t : ℝ in 𝓝 0, MapsTo (fun X => X + t • p.val.1.speed p.val.2 X)
      (domain A d i p) (fibre A d i p.val.1 p.val.2) := by
  let D := p.val.1
  let a := p.val.2
  obtain ⟨M,hM⟩ := D.bounded
  filter_upwards [mono D,small M ((cell A).δ/2) (half_pos (cell A).pos)] with t ht hs
  intro X hx
  obtain ⟨hi,hj,ha,hd⟩ := data A d i p hx
  let Z := localSample i X
  let f := step D Z t
  have he (x : ℝ) (h : x ≤ start i ∨ stop i ≤ x) : f x = x := by
    unfold f D Z
    rw [← hd]
    exact fixed (edge A d i _ _ h) _
  have ho (x : ℝ) (h : x ≤ 0 ∨ 1 ≤ x) : f x = x :=
    he x (h.imp (fun e => e.trans ((equal_blocks _).1.lo i))
      (fun e => ((equal_blocks _).1.hi i).trans e))
  have hm : StrictMono f := ht Z (by unfold Z; rw [← ha]; exact pick_norm a X (norm_le A d i hx)) ho
  have hp : f 2 = 2 := ho _ (.inr (by norm_num))
  have hdec : localSample i (f ∘ X) = f ∘ Z :=
    Transport.decode_map i X f hm (he _ (.inl le_rfl)) (he _ (.inr le_rfl)) hp
  have hstep : X + t • p.val.1.speed p.val.2 X = f ∘ X := by
    unfold Transport.speed
    rw [ha]
    rfl
  dsimp only
  rw [hstep]
  refine ⟨fun j => ⟨(ho _ (.inl le_rfl)).symm.trans_lt (hm (hi j).1),
    (hm (hi j).2).trans_eq (ho _ (.inr le_rfl))⟩,hm.injective.comp hj,?_,?_⟩
  · rw [hdec,show Z = Transport.pick p.val.2 X from ha.symm]
    funext j
    simp only [Transport.pick,Function.comp_apply]
    cases p.val.2 j with
    | none => exact hp.symm
    | some k => rfl
  rw [hdec]
  have eq : transport A d i Z = D := hd
  have ht' (z) : |t * (transport A d i Z).velocity (Z,z)| ≤ (cell A).δ/2 := by
    rw [eq,abs_mul,← Real.norm_eq_abs (D.velocity _)]
    exact (mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)).trans hs.le
  unfold f
  rw [← eq,same A d i Z ht' (by rwa [eq]),eq]

theorem fibre_ae (p : Index A d i m) :
    ∀ᵐ X ∂iid m, X ∈ fibre A d i p.val.1 p.val.2 → X ∈ domain A d i p := by
  filter_upwards [cover (m:=m) A d i] with X hx h
  obtain ⟨D,a,ha⟩ := hx
  obtain ⟨hi,hj,hk,hd⟩ := h
  obtain ⟨_,_,hu,he⟩ := (show X ∈ fibre A d i D a from interior_subset ha)
  have e := pick_unique hi hj (hk.trans hu.symm)
  unfold domain
  rw [e,← hd,he]
  exact ha

theorem mass (p : Index A d i m) {E : Set (Sample m)} (hm : MeasurableSet E)
    (hs : E ⊆ fibre A d i p.val.1 p.val.2) :
    (∫ X in E, jointDensity X) ≤ (iid m).real (domain A d i p) := by
  have sub : E ⊆ sampleCube m := fun x hx j _ => Ioo_subset_Ioc_self ((hs hx).1 j)
  have h : E ≤ᵐ[iid m] domain A d i p := by
    filter_upwards [fibre_ae A d i p] with X hx
    exact fun he => hx (hs he)
  have hle : (iid m).real E ≤ (iid m).real (domain A d i p) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
  refine le_trans (le_of_eq ?_) hle
  rw [← setIntegral_one_eq_measureReal, iid_density,restrict_withDensity hm,
    Measure.restrict_restrict_of_subset sub,integral_withDensity_eq_integral_toReal_smul
      DistanceCutoff.joint_lip.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun hm
  intro X hx
  have hp : 0 ≤ jointDensity X := Finset.prod_nonneg fun j _ => by
    unfold density
    linarith [((hs hx).1 j).1]
  simp [ENNReal.toReal_ofReal hp]

omit [NeZero n] in
theorem vector_ae {v : Sample m → Sample m} (h : LocallyLipschitz v) :
    ∀ᵐ X ∂volume, DifferentiableAt ℝ v X := by
  simp only [differentiableAt_pi,ae_all_iff]
  exact fun j => DistanceCutoff.locally_ae ((LipschitzWith.eval j).locallyLipschitz.comp h)

def jac (v : Sample m → Sample m) (t : ℝ) (X : Sample m) :=
  (ContinuousLinearMap.id ℝ (Sample m) + t • fderiv ℝ v X).det

theorem volume_bound (p : Index A d i m) :
    let v := p.val.1.speed p.val.2
    ∀ᶠ t : ℝ in 𝓝 0, (∫ X in domain A d i p, |jac v t X| * jointDensity (X + t • v X)) ≤
      (iid m).real (domain A d i p) := by
  let v := p.val.1.speed p.val.2
  let U := domain A d i p
  let S := U ∩ {x | DifferentiableAt ℝ v x}
  have hv := DistanceCutoff.speed_lip p.val.1 p.val.2
  have hm : MeasurableSet S := (show IsOpen U from isOpen_interior).measurableSet.inter
    (measurableSet_of_differentiableAt ℝ v)
  have he : U =ᵐ[volume] S := by
    filter_upwards [vector_ae hv] with X hx
    exact ⟨fun hu => ⟨hu,hx⟩,fun hu => hu.1⟩
  filter_upwards [into A d i p,injective v hv] with t hti hinj
  let F := fun X => X + t • v X
  let J := fun X => ContinuousLinearMap.id ℝ (Sample m) + t • fderiv ℝ v X
  have hj : InjOn F S := hinj.mono (fun X hx => by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_le A d i hx.1)
  have hd (X) (hx : X ∈ S) : HasFDerivWithinAt F (J X) S X :=
    ((hasFDerivAt_id X).add (hx.2.hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have hsub : F '' S ⊆ fibre A d i p.val.1 p.val.2 := by
    rintro _ ⟨X,hx,rfl⟩
    exact hti hx.1
  have h := mass A d i p (measurable_image_of_fderivWithin hm hd hj) hsub
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hj] at h
  rw [Measure.restrict_congr_set he]
  exact h

def ratio (v : Sample m → Sample m) (t : ℝ) (X : Sample m) :=
  jac v t X * jointDensity (X + t • v X) / jointDensity X

theorem mass_bound (p : Index A d i m) :
    ∀ᶠ t : ℝ in 𝓝 0, (∫ X in domain A d i p,
      |ratio (p.val.1.speed p.val.2) t X| ∂iid m) ≤ (iid m).real (domain A d i p) := by
  filter_upwards [volume_bound A d i p,into A d i p] with t h ht
  rw [integrate]
  refine le_trans (le_of_eq ?_) h
  apply setIntegral_congr_fun (show IsOpen (domain A d i p) from isOpen_interior).measurableSet
  intro X hx
  have hp := density_pos A d i p hx
  have hq : 0 ≤ jointDensity (X + t • p.val.1.speed p.val.2 X) :=
    Finset.prod_nonneg fun j _ => by
      unfold density
      linarith [((ht hx).1 j).1]
  dsimp only [ratio]
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg hq]
  field_simp
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Euler
