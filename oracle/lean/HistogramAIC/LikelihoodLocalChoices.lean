module
public import HistogramAIC.LikelihoodSpatial
public import HistogramAIC.LikelihoodDistanceCutoff
import Mathlib.Tactic

/-! Local constancy of the decoder indices and both transport choices.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices

open Rate PoissonGrid Broad

open Growth MeasureTheory

variable {m n : ℕ}

abbrev Form (m : ℕ) := Sample m →ᵃ[ℝ] ℝ

theorem level (f : Form m) (c : ℝ) :
    ∀ᵐ X ∂iid m, ∀ᶠ Y in 𝓝 X, (f Y < c ↔ f X < c) ∧ (c < f Y ↔ c < f X) := by
  by_cases h : ∀ X, f X = c
  · exact ae_of_all _ fun X => Eventually.of_forall fun Y => by simp [h]
  let S := AffineSubspace.comap f (affineSpan ℝ {c})
  have e (x) : x ∈ S ↔ f x = c :=
    AffineSubspace.mem_comap.trans (AffineSubspace.mem_affineSpan_singleton ℝ ℝ)
  have hs : S ≠ ⊤ := fun he => h fun X => (e X).mp (he ▸ AffineSubspace.mem_top ℝ (Sample m) X)
  have hn : ∀ᵐ X ∂volume, f X ≠ c := by
    rw [ae_iff]
    simpa [← e] using Measure.addHaar_affineSubspace volume S hs
  filter_upwards [(iid_ac m).ae_le hn] with X hx
  rcases hx.lt_or_gt with hl | hl
  · filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds hl)] with Y hy
    exact ⟨iff_of_true hy hl,iff_of_false (not_lt_of_ge (le_of_lt hy)) hl.not_gt⟩
  filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually
    (lt_mem_nhds hl)] with Y hy
  exact ⟨iff_of_false (not_lt_of_ge (le_of_lt hy)) hl.not_gt,iff_of_true hy hl⟩

def coord (r : Option (Fin m)) : Form m :=
  match r with
  | none => AffineMap.const ℝ _ 2
  | some i => (LinearMap.proj i : Sample m →ₗ[ℝ] ℝ).toAffineMap

theorem coord_pick (a : Transport.Selector m n) (X : Sample m) (k : Fin n) :
    coord (a k) X = Transport.pick a X k := by
  unfold Transport.pick
  cases a k <;> rfl

theorem order (c : ℝ) : ∀ᵐ X ∂iid m, ∀ᶠ Y in 𝓝 X, ∀ r s : Option (Fin m),
    coord r Y - coord s Y < c ↔ coord r X - coord s X < c := by
  simp only [eventually_all]
  intro r s
  filter_upwards [level (coord r -ᵥ coord s) c] with X h
  exact h.mono fun _ hy => hy.1

theorem endpoints (L R : ℝ) : ∀ᵐ X ∂iid m, ∀ᶠ Y in 𝓝 X, ∀ r : Option (Fin m),
    (L < coord r Y ↔ L < coord r X) ∧ (coord r Y < L ↔ coord r X < L) ∧
    (R < coord r Y ↔ R < coord r X) ∧ (coord r Y < R ↔ coord r X < R) := by
  simp only [eventually_all]
  intro r
  filter_upwards [level (coord r) L,level (coord r) R] with X hl hr
  filter_upwards [hl,hr] with Y h k
  exact ⟨h.2,h.1,k.2,k.1⟩

theorem ranks : ∀ᵐ X ∂iid m, ∀ᶠ Y in 𝓝 X, ∀ r s : Option (Fin m),
    coord r Y < coord s Y ↔ coord r X < coord s X := by
  simpa only [sub_neg] using order (m:=m) 0

theorem decoder (i : Activation.Block n) : ∀ᵐ X ∂iid m, ∃ a : Transport.Selector m n,
    ∀ᶠ Y in 𝓝 X, Transport.pick a Y = localSample i Y := by
  filter_upwards [endpoints (m:=m) (start i) (stop i),ranks] with X he hr
  let b : Fin m → Option (Fin m) := fun k =>
    if X k ∈ Ioc (start i) (stop i) then some k else none
  have hp : ∀ᶠ Y in 𝓝 X, ∀ j, pad i Y j = coord (b j) Y := by
    filter_upwards [he] with Y h j
    have e : Y j ∈ Ioc (start i) (stop i) ↔ X j ∈ Ioc (start i) (stop i) :=
      and_congr (h (some j)).1 (not_lt.symm.trans
        ((not_congr (h (some j)).2.2.1).trans not_lt))
    unfold pad b
    by_cases hj : X j ∈ Ioc (start i) (stop i)
    · rw [ite_eq_left (e.mpr hj),ite_eq_left hj]; rfl
    rw [ite_eq_right (mt e.mp hj),ite_eq_right hj]; rfl
  let σ := Tuple.sort (pad i X)
  have hσ : ∀ᶠ Y in 𝓝 X, pad i Y ∘ σ = pad i Y ∘ Tuple.sort (pad i Y) := by
    filter_upwards [hp,hr] with Y hy h
    apply (Tuple.comp_sort_eq_comp_iff_monotone ..).mpr
    intro u v huv
    have hm : pad i X (σ u) ≤ pad i X (σ v) := Tuple.monotone_sort (pad i X) huv
    simp only [Function.comp_apply,hy]
    rw [hp.self_of_nhds,hp.self_of_nhds] at hm
    exact le_of_not_gt fun e => hm.not_gt ((h _ _).mp e)
  have h (k : Fin n) : ∃ r : Option (Fin m), ∀ᶠ Y in 𝓝 X, coord r Y = localSample i Y k := by
    by_cases hk : k.val < m
    · let u : Fin m := ⟨k.val,hk⟩
      refine ⟨b (σ u),?_⟩
      filter_upwards [hp,hσ] with Y hy hsort
      change _ = decode m (record i (draw m Y)) u
      rw [decode_record,← hsort,Function.comp_apply,hy]
    exact ⟨none,Eventually.of_forall fun Y => (Transport.padding i Y k (le_of_not_gt hk)).symm⟩
  choose a ha using h
  refine ⟨a,?_⟩
  filter_upwards [eventually_all.mpr ha] with Y hY
  exact funext fun k => (coord_pick a Y k).symm.trans (hY k)

theorem counts (a : Transport.Selector m n) (L R : ℝ) :
    ∀ᵐ X ∂iid m, ∀ᶠ Y in 𝓝 X, binCount (Transport.pick a Y) L R =
      binCount (Transport.pick a X) L R := by
  filter_upwards [endpoints L R] with X he
  filter_upwards [he] with Y h
  apply Finset.sum_congr rfl
  intro k _
  have e := h (a k)
  simp only [coord_pick] at e
  simp only [mem_Ioc,e.1,← not_lt,e.2.2.1]

theorem cell_code (a : Transport.Selector m n) (g : Rule) (L R : ℝ) :
    ∀ᵐ X ∂iid m, ∀ᶠ Y in 𝓝 X, g.code L R (Transport.pick a Y) =
      g.code L R (Transport.pick a X) := by
  filter_upwards [counts a L R,endpoints L R,ranks,order (1/(n:ℝ))] with X hc he hr ho
  filter_upwards [hc,he,hr,ho] with Y c e r o
  let U := Transport.pick a Y
  let V := Transport.pick a X
  have h (j k) : U j < U k ↔ V j < V k := by
    simpa only [coord_pick] using r (a j) (a k)
  have hw (j k) : U j - U k < 1/(n:ℝ) ↔ V j - V k < 1/(n:ℝ) := by
    simpa only [coord_pick] using o (a j) (a k)
  have p (j) : (L < U j ↔ L < V j) ∧ (U j < L ↔ V j < L) ∧
      (R < U j ↔ R < V j) ∧ (U j < R ↔ V j < R) := by
    simpa only [coord_pick] using e (a j)
  have b (j k) : binCount U (U j) (U k) = binCount V (V j) (V k) := by
    apply Finset.sum_congr rfl
    intro l _
    simp only [mem_Ioc,← not_lt,h]
  change g.code L R U = g.code L R V
  have c' : binCount U L R = binCount V L R := c
  have hg : g.eligible U L R = g.eligible V L R := by
    funext z
    simp only [Rule.eligible,b,← not_lt,h,hw,(p z.1).1,(p z.2).2.2.2]
  simp only [Rule.code,c',b,hg,mem_Icc,mem_Ioo,← not_lt,h,
    fun j => (p j).1,fun j => (p j).2.1,fun j => (p j).2.2.1,fun j => (p j).2.2.2]

variable [NeZero n] (A : Config n) (d : Fin 2) (i : Activation.Block n)

theorem choice (a : Transport.Selector m n) :
    ∀ᵐ X ∂iid m, ∀ᶠ Y in 𝓝 X,
      transport A d i (Transport.pick a Y) = transport A d i (Transport.pick a X) := by
  fin_cases d
  · filter_upwards [counts a (start i) (stop i)] with X h
    filter_upwards [h] with Y e
    change transport A 0 i _ = transport A 0 i _
    unfold transport Broad.choose
    rw [ite_eq_left rfl,ite_eq_left rfl,e]
  have h := fun k => cell_code a (cell A) (lower A.E i k) (upper A.E i k)
  filter_upwards [ae_all_iff.mpr h] with X hx
  filter_upwards [eventually_all.mpr hx] with Y hy
  exact Rule.transport_code (layout i) hy

def fibre (D : Transport n) (a : Transport.Selector m n) : Set (Sample m) :=
  {X | (∀ j, X j ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X ∧
    Transport.pick a X = localSample i X ∧ transport A d i (localSample i X) = D}

def region (D : Transport n) (a : Transport.Selector m n) := _root_.interior (fibre A d i D a)

theorem cover : ∀ᵐ X ∂iid m, ∃ D a, X ∈ region A d i D a := by
  filter_upwards [decoder (m:=m) i,ae_all_iff.mpr (fun a => choice (m:=m) A d i a),
    linearLaw_pi_interior m,pi_ae_injective (μ:=linearLaw) m] with X hx hc hi hj
  obtain ⟨a,ha⟩ := hx
  refine ⟨transport A d i (Transport.pick a X),a,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hu : ∀ᶠ Y : Sample m in 𝓝 X, ∀ j, Y j ∈ Ioo (0:ℝ) 1 :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (hi j))
  have hv : ∀ᶠ Y : Sample m in 𝓝 X, ∀ j k, Y j = Y k → j = k := by
    simp only [eventually_all]
    intro j k
    by_cases e : j = k
    · exact Eventually.of_forall fun _ _ => e
    filter_upwards [((continuous_apply j).continuousAt.sub (continuous_apply k).continuousAt).eventually
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (mt (@hj j k) e)))] with Y hy
    exact fun eq => (hy (sub_eq_zero.mpr eq)).elim
  filter_upwards [ha,hc a,hu,hv] with Y hy h hu' hv'
  exact ⟨hu',fun _ _ => hv' _ _,hy,by rw [← hy,h]⟩

omit [NeZero n] in
theorem pick_unique {X : Sample m} (hx : ∀ j, X j ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    {a b : Transport.Selector m n} (e : Transport.pick a X = Transport.pick b X) : a = b := by
  funext j
  have h := congrFun e j
  unfold Transport.pick at h
  cases ha : a j <;> cases hb : b j <;> simp [ha,hb] at h ⊢
  · rename_i k; linarith [(hx k).2]
  · rename_i k; linarith [(hx k).2]
  exact hi h

theorem unique {D E : Transport n} {a b : Transport.Selector m n} {X : Sample m}
    (h : X ∈ region A d i D a) (k : X ∈ region A d i E b) : D = E ∧ a = b := by
  obtain ⟨hx,hi,ha,hd⟩ := (show X ∈ fibre A d i D a from interior_subset h)
  obtain ⟨_,_,hb,he⟩ := (show X ∈ fibre A d i E b from interior_subset k)
  exact ⟨hd.symm.trans he,pick_unique hx hi (ha.trans hb.symm)⟩

theorem edge (Z : Sample n) (x : ℝ) (hx : x ≤ start i ∨ stop i ≤ x) (t : ℝ) :
    (transport A d i Z).motion Z t x = x := by
  unfold transport
  split
  · exact Broad.fixed _ _ _ _ hx _
  apply Transport.fixed
  intro Y
  apply Rule.stopped
  intro k
  right
  have hl := (layout (E:=A.E) i).inside k
  have hd := (cell A).pos
  have hw : 0 < 1/(n:ℝ)+(cell A).δ := by positivity
  rintro ⟨hu,hv⟩
  rcases hx with hx|hx <;> linarith [hl.1,hl.2]

variable {D : Transport n} {a : Transport.Selector m n} {X : Sample m}

theorem branch_eq (h : X ∈ fibre A d i D a) (t : ℝ) :
    D.branch a t X = evolve A d i t X := by
  rw [Transport.branch,h.2.2.1,← h.2.2.2]
  rfl

theorem keep (h : X ∈ fibre A d i D a) (t : ℝ) :
    D.branch a t X ∈ fibre A d i D a := by
  have he := branch_eq A d i h t
  obtain ⟨hi,hj,ha,hd⟩ := h
  let Z := localSample i X
  let F := (transport A d i Z).motion Z t
  have hm : StrictMono F := Transport.mono _ _ _
  have hl : F 0 = 0 := edge A d i Z 0 (.inl ((equal_blocks _).1.lo i)) t
  have hr : F 1 = 1 := edge A d i Z 1 (.inr ((equal_blocks _).1.hi i)) t
  rw [he]
  refine ⟨fun j => ⟨hl.symm.trans_lt (hm (hi j).1), (hm (hi j).2).trans_eq hr⟩,
    hm.injective.comp hj,?_,?_⟩
  · have hp : ∀ Y, D.velocity (Y,2) = 0 := by
      rw [← hd]
      exact fun Y => (stops A d i _ Y).2.2
    rw [decoded,← he,D.pick_branch a hp,ha,hd]
  rw [decoded,restart,hd]

theorem invariant (h : X ∈ region A d i D a) (t : ℝ) :
    D.branch a t X ∈ region A d i D a := by
  have hx := mem_interior_iff_mem_nhds.mp h
  have hd := (show X ∈ fibre A d i D a from interior_subset h).2.2.2
  have hp : ∀ Y, D.velocity (Y,2) = 0 := by
    rw [← hd]
    exact fun Y => (stops A d i _ Y).2.2
  have hc := (DistanceCutoff.assemble (w:=D.branch a (-t))
    (D.coord_lip a (-t))).continuous.continuousAt (x:=D.branch a t X)
  have eq (Y) (s : ℝ) : D.branch a (-s) (D.branch a s Y) = Y := by
    rw [D.branch_add a hp,add_neg_cancel]
    exact funext fun j => D.zero _ _
  unfold ContinuousAt at hc
  rw [eq] at hc
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc hx] with Y hy
  have e := eq Y (-t)
  rw [neg_neg] at e
  exact e ▸ keep A d i (show D.branch a (-t) Y ∈ fibre A d i D a from hy) t

def Index (m : ℕ) := {p : Transport n × Transport.Selector m n //
  (region A d i p.1 p.2).Nonempty}

def domain (p : Index A d i m) := region A d i p.val.1 p.val.2

theorem disjoint : Pairwise (Function.onFun Disjoint (domain (m:=m) A d i)) := by
  intro p q h
  apply Set.disjoint_left.mpr
  intro X hx hy
  obtain ⟨e,f⟩ := unique A d i hx hy
  exact h (Subtype.ext (Prod.ext e f))

instance : Countable (Index A d i m) :=
  (disjoint A d i).countable_of_isOpen_disjoint (fun _ => isOpen_interior) (fun p => p.property)

theorem union_ae : ∀ᵐ X ∂iid m, X ∈ ⋃ p, domain A d i p := by
  filter_upwards [cover (m:=m) A d i] with X hx
  obtain ⟨D,a,h⟩ := hx
  exact mem_iUnion.mpr ⟨⟨(D,a),X,h⟩,h⟩

theorem norm_le (hx : X ∈ region A d i D a) : ‖X‖ ≤ 1 := by
  have h := (show X ∈ fibre A d i D a from interior_subset hx).1
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rw [Real.norm_eq_abs,abs_of_pos (h j).1]
  exact (h j).2.le

theorem parts [NeZero m] (p : Index A d i m)
    {g : Sample m → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ) :
    let D := p.val.1
    let a := p.val.2
    (∫ x in domain A d i p, jointDensity x * fderiv ℝ (g ∘ D.branch a t) x (D.speed a x)) =
      -(∫ x in domain A d i p, g (D.branch a t x) *
        DistanceCutoff.div (fun y => jointDensity y • D.speed a y) x) := by
  obtain ⟨X,hX⟩ := p.property
  have hd := (show X ∈ fibre A d i p.val.1 p.val.2 from interior_subset hX).2.2.2
  have hp : ∀ Y, p.val.1.velocity (Y,2) = 0 := by
    rw [← hd]
    exact fun Y => (stops A d i _ Y).2.2
  have hn : (domain A d i p)ᶜ.Nonempty := by
    refine ⟨0,fun h => ?_⟩
    have hz := (show (0 : Sample m) ∈ fibre A d i p.val.1 p.val.2 from interior_subset h).1 0
    exact lt_irrefl _ hz.1
  have hc : IsOpen (domain A d i p) := isOpen_interior
  simpa only [compl_compl] using DistanceCutoff.branch_parts p.val.1 p.val.2 hp
    hc.isClosed_compl hn (R:=1) (fun _ h => norm_le A d i (notMem_compl_iff.mp h))
    (fun _ h t => notMem_compl_iff.mpr (invariant A d i (notMem_compl_iff.mp h) t)) hg t

theorem data (p : Index A d i m) (hx : X ∈ domain A d i p) :
    X ∈ fibre A d i p.val.1 p.val.2 := interior_subset hx

theorem density_pos (p : Index A d i m) (hx : X ∈ domain A d i p) :
    0 < jointDensity X :=
  Finset.prod_pos fun j _ => by
    unfold density
    linarith [((data A d i p hx).1 j).1]

theorem integrate (p : Index A d i m) (f : Sample m → ℝ) :
    (∫ x in domain A d i p, f x ∂iid m) =
      ∫ x in domain A d i p, jointDensity x * f x := by
  have hm : MeasurableSet (domain A d i p) := isOpen_interior.measurableSet
  have hs : domain A d i p ⊆ sampleCube m := fun x hx j _ =>
    Ioo_subset_Ioc_self ((data A d i p hx).1 j)
  rw [iid_density,restrict_withDensity hm,Measure.restrict_restrict_of_subset hs,
    integral_withDensity_eq_integral_toReal_smul
      DistanceCutoff.joint_lip.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun hm
  intro x hx
  dsimp only
  rw [ENNReal.toReal_ofReal (density_pos A d i p hx).le,smul_eq_mul]

def divergence (p : Index A d i m) (x : Sample m) :=
  DistanceCutoff.div (fun y => jointDensity y • p.val.1.speed p.val.2 y) x / jointDensity x

theorem generator_integral [NeZero m] (p : Index A d i m)
    {g : Sample m → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ) :
    (∫ x in domain A d i p, generator A d i g t x ∂iid m) =
      -(∫ x in domain A d i p, g (evolve A d i t x) * divergence A d i p x ∂iid m) := by
  let D := p.val.1
  let a := p.val.2
  have hm : MeasurableSet (domain A d i p) := isOpen_interior.measurableSet
  have e : (∫ x in domain A d i p, generator A d i g t x ∂iid m) =
      ∫ x in domain A d i p, fderiv ℝ (g ∘ D.branch a t) x (D.speed a x) ∂iid m := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae
      (spatial A d i (hg.differentiable (by norm_num)) t)] with x hx hs
    obtain ⟨_,_,ha,hd⟩ := data A d i p hx
    have he := hs a ha
    dsimp only at he
    unfold velocity at he
    rw [hd] at he
    unfold Transport.speed
    rw [show Transport.pick a x = _ from ha]
    exact he
  rw [e,integrate,integrate,parts A d i p hg t]
  congr 1
  apply setIntegral_congr_fun hm
  intro x hx
  dsimp only
  rw [branch_eq A d i (data A d i p hx)]
  unfold divergence
  field_simp [(density_pos A d i p hx).ne']

theorem sum_integral {f : Sample m → ℝ} (hf : Integrable f (iid m)) :
    HasSum (fun p => ∫ x in domain A d i p, f x ∂iid m) (∫ x, f x ∂iid m) := by
  have h := hasSum_integral_iUnion (s:=domain (m:=m) A d i) (fun _ => isOpen_interior.measurableSet)
    (disjoint (m:=m) A d i) hf.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (union_ae A d i)] at h
  exact h

def weighted (x : Sample m) :=
  DistanceCutoff.div (fun y => jointDensity y • velocity A d i y) x / jointDensity x

theorem weighted_eq (p : Index A d i m) (hx : X ∈ domain A d i p) :
    weighted A d i X = divergence A d i p X := by
  unfold weighted divergence DistanceCutoff.div
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e : (fun y => (jointDensity y • velocity A d i y) j) =ᶠ[𝓝 X]
      fun y => (jointDensity y • p.val.1.speed p.val.2 y) j := by
    filter_upwards [(show IsOpen (domain A d i p) from isOpen_interior).mem_nhds hx] with y hy
    obtain ⟨_,_,ha,hd⟩ := data A d i p hy
    unfold velocity Transport.speed
    rw [ha,hd]
  rw [e.fderiv_eq]

theorem identity {g : Sample m → ℝ} (hg : ContDiff ℝ 1 g) (hb : ∀ x, |g x| ≤ 2)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1)
    (hi : Integrable (weighted (m:=m) A d i) (iid m)) :
    (∫ x, generator A d i g t x ∂iid m) =
      -(∫ x, g (evolve A d i t x) * weighted A d i x ∂iid m) := by
  by_cases hm : m = 0
  · subst m
    have h (x : Sample 0) : velocity A d i x = 0 := Subsingleton.elim _ _
    simp only [generator,h,map_zero,integral_zero]
    simp [weighted,DistanceCutoff.div]
  have : NeZero m := ⟨hm⟩
  have hu := sum_integral A d i (interchange A d i hg hb ht).1
  have hv : Integrable (fun x => g (evolve A d i t x) * weighted A d i x) (iid m) :=
    hi.bdd_mul (hg.continuous.measurable.comp (measurable A d i t)).aestronglyMeasurable
      (c:=2) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)
  apply hu.unique
  apply (sum_integral A d i hv).neg.congr_fun
  intro p
  rw [generator_integral A d i p hg t]
  congr 1
  apply setIntegral_congr_fun (show MeasurableSet (domain A d i p) from isOpen_interior.measurableSet)
  intro x hx
  exact congrArg (g (evolve A d i t x) * ·) (weighted_eq A d i p hx).symm

theorem flux {τ : ℝ} (hu : τ ≤ 1)
    (hi : Integrable (weighted (m:=m) A d i) (iid m)) :
    Flux A d i m τ (2 * ∫ x, |weighted A d i x| ∂iid m) := by
  intro g hg hb t ht
  rw [identity A d i hg hb (show t ∈ Icc (-1:ℝ) 1 from
    ⟨by linarith [ht.1],by linarith [ht.2]⟩) hi,abs_neg,← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono
  · exact (hi.bdd_mul (hg.continuous.measurable.comp (measurable A d i t)).aestronglyMeasurable
      (c:=2) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)).abs
  · exact hi.abs.const_mul _
  intro x
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices
