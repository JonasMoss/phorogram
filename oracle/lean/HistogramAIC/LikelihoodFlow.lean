module
public import HistogramAIC.LikelihoodCellPersist
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! Signed motion of a sample and a tagged coordinate.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Metric Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation

structure BoundedField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) : Prop where
  lip : LocallyLipschitz V
  bounded : ∃ M : ℝ≥0, ∀ x, ‖V x‖ ≤ M

namespace BoundedField
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {V : E → E} (h : BoundedField V)
include h

omit [FiniteDimensional ℝ E] in
theorem unique {f g : ℝ → E} {T : ℝ} (ht : 0 < T)
    (df : ∀ t ∈ Icc (-T) T, HasDerivAt f (V (f t)) t)
    (dg : ∀ t ∈ Icc (-T) T, HasDerivAt g (V (g t)) t)
    (eq : f 0 = g 0) : EqOn f g (Icc (-T) T) := by
  have cf : ContinuousOn f (Icc (-T) T) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc (-T) T) := fun t ht => (dg t ht).continuousAt.continuousWithinAt
  have hs := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs h.lip.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc (v:=fun _ => V) (s:=fun _ => _)
    (fun _ _ => hK) ⟨neg_lt_zero.mpr ht,ht⟩ cf (fun t u => df t (Ioo_subset_Icc_self u))
    (fun _ u => .inl (mem_image_of_mem _ (Ioo_subset_Icc_self u))) cg
    (fun t u => dg t (Ioo_subset_Icc_self u))
    (fun _ u => .inr (mem_image_of_mem _ (Ioo_subset_Icc_self u))) eq

theorem patch (x : E) (T : ℝ) (ht : 0 < T) :
    ∃ F : E → ℝ → E, (∀ y ∈ closedBall x 1, F y 0 = y ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt (F y) (V (F y t)) t) ∧
      ∃ C, ∀ t ∈ Icc (-T) T, LipschitzOnWith C (fun y => F y t) (closedBall x 1) := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨M,hm⟩ := h.bounded
  let a : ℝ≥0 := ⟨M*(T+1)+1,by positivity⟩
  let t₀ : Icc (-(T+1)) (T+1) := ⟨0,by constructor <;> linarith⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x a) h.lip.locallyLipschitzOn
  have pl : IsPicardLindelof (fun _ => V) t₀ x a 1 M K := by
    refine ⟨fun _ _ => hK, fun _ _ => continuousOn_const, fun _ _ y _ => hm y,?_⟩
    simp [a,t₀]
    change (M:ℝ)*(T+1) ≤ M*(T+1)+1-1
    linarith
  obtain ⟨F,hF,C,hC⟩ := pl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have sub {t : ℝ} (hu : t ∈ Icc (-T) T) : t ∈ Ioo (-(T+1)) (T+1) :=
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  refine ⟨F,?_,?_⟩
  · intro y hy
    obtain ⟨eq,df⟩ := hF y (by simpa using hy)
    exact ⟨eq,fun t hu => (df t (Ioo_subset_Icc_self (sub hu))).hasDerivAt
      (Icc_mem_nhds (sub hu).1 (sub hu).2)⟩
  exact ⟨C,fun t hu => by simpa using hC t (Ioo_subset_Icc_self (sub hu))⟩

def flow (h : BoundedField V) (x : E) (t : ℝ) :=
  (h.patch x (|t|+1) (by positivity)).choose x t

theorem eq_patch {x y : E} {T : ℝ} (ht : 0 < T) (hy : y ∈ closedBall x 1)
    {t : ℝ} (hu : |t|+1 ≤ T) :
    h.flow y t = (h.patch x T ht).choose y t := by
  have a := (h.patch y (|t|+1) (by positivity)).choose_spec.1 y (mem_closedBall_self (by norm_num))
  have b := (h.patch x T ht).choose_spec.1 y hy
  exact h.unique (by positivity) a.2
    (fun u h' => b.2 u (Icc_subset_Icc (neg_le_neg hu) hu h')) (a.1.trans b.1.symm)
    (abs_le.mp (by linarith : |t| ≤ |t|+1))

theorem zero (x : E) : h.flow x 0 = x :=
  ((h.patch x (|0|+1) (by positivity)).choose_spec.1 x (mem_closedBall_self (by norm_num))).1

theorem deriv (x : E) (t : ℝ) : HasDerivAt (h.flow x) (V (h.flow x t)) t := by
  have ht : 0 < |t|+2 := by positivity
  have hx : x ∈ closedBall x 1 := mem_closedBall_self (by norm_num)
  have d := ((h.patch x _ ht).choose_spec.1 x hx).2 t
    (abs_le.mp (by linarith : |t| ≤ |t|+2))
  rw [h.eq_patch ht hx (by linarith : |t|+1 ≤ |t|+2)]
  apply d.congr_of_eventuallyEq
  filter_upwards [(continuous_abs.continuousAt.add_const (1:ℝ)).eventually
    (gt_mem_nhds (by linarith : |t|+1 < |t|+2))] with u hu
  exact h.eq_patch ht hx (le_of_lt hu)

theorem locally (t : ℝ) : LocallyLipschitz (fun x => h.flow x t) := by
  intro x
  have ht : 0 < |t|+1 := by positivity
  obtain ⟨C,hC⟩ := (h.patch x _ ht).choose_spec.2
  refine ⟨C,closedBall x 1,closedBall_mem_nhds x (by norm_num),?_⟩
  intro y hy z hz
  dsimp only
  rw [h.eq_patch ht hy le_rfl,h.eq_patch ht hz le_rfl]
  exact hC t (abs_le.mp (by linarith)) hy hz

theorem continuous (t : ℝ) : Continuous (fun x => h.flow x t) :=
  (h.locally t).continuous

theorem solve {f : ℝ → E} (df : ∀ t, HasDerivAt f (V (f t)) t) (t : ℝ) :
    f t = h.flow (f 0) t :=
  h.unique (T:=|t|+1) (by positivity) (fun u _ => df u)
    (fun u _ => h.deriv _ u) (h.zero _).symm (abs_le.mp (by linarith))

theorem add (x : E) (s t : ℝ) : h.flow (h.flow x s) t = h.flow x (s+t) := by
  have he := h.solve (f:=fun u => h.flow x (s+u))
    (fun u => (h.deriv x (s+u)).comp_const_add s u) t
  simpa using he.symm

end BoundedField

/-- The same scalar velocity acts on all observations and any additional point.
The sample itself does not depend on the additional point. -/
structure Transport (n : ℕ) where
  velocity : Sample n × ℝ → ℝ
  lip : LocallyLipschitz velocity
  bounded : ∃ M : ℝ≥0, ∀ y, ‖velocity y‖ ≤ M

namespace Transport
variable {n : ℕ} (D : Transport n)

def sampleField (X : Sample n) : Sample n := fun i => D.velocity (X,X i)

def jointField (y : Sample n × ℝ) := (D.sampleField y.1,D.velocity y)

theorem sampleBound : BoundedField D.sampleField := by
  constructor
  · intro X
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : Sample n × ℝ) (‖X‖+1)) D.lip.locallyLipschitzOn
    have mem (Y : Sample n) (hy : Y ∈ closedBall X 1) (i : Fin n) :
        (Y,Y i) ∈ closedBall (0 : Sample n × ℝ) (‖X‖+1) := by
      have h : ‖Y‖ ≤ ‖X‖+1 := by
        rw [mem_closedBall,dist_eq_norm] at hy
        linarith [norm_sub_norm_le Y X]
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le h ((norm_le_pi_norm Y i).trans h)
    refine ⟨K,closedBall X 1,closedBall_mem_nhds _ (by norm_num),
      lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
    intro Y hy Z hz
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have hh := hK.dist_le_mul _ (mem Y hy i) _ (mem Z hz i)
    rw [Prod.dist_eq,max_eq_left (dist_le_pi_dist Y Z i)] at hh
    exact hh
  obtain ⟨M,hM⟩ := D.bounded
  exact ⟨M,fun X => (pi_norm_le_iff_of_nonneg M.coe_nonneg).mpr fun i => hM (X,X i)⟩

theorem jointBound : BoundedField D.jointField := by
  have hf : LocallyLipschitz (Prod.fst : Sample n × ℝ → Sample n) :=
    LipschitzWith.locallyLipschitz (K:=1) (lipschitzWith_iff_dist_le_mul.mpr (by
      intro x y
      simp only [NNReal.coe_one,one_mul,Prod.dist_eq]
      exact le_max_left _ _))
  refine ⟨(D.sampleBound.lip.comp hf).prodMk D.lip,?_⟩
  obtain ⟨M,hM⟩ := D.bounded
  refine ⟨M,fun y => ?_⟩
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg M.coe_nonneg).mpr fun i => hM (y.1,y.1 i)) (hM y)

def points (X : Sample n) := D.sampleBound.flow X

def motion (X : Sample n) : Map := fun t x => (D.jointBound.flow (X,x) t).2

theorem first (X : Sample n) (x t : ℝ) : (D.jointBound.flow (X,x) t).1 = D.points X t := by
  have he := D.sampleBound.solve (f:=fun u => (D.jointBound.flow (X,x) u).1)
    (fun u => (ContinuousLinearMap.fst ℝ (Sample n) ℝ).hasFDerivAt.comp_hasDerivAt u
      (D.jointBound.deriv _ u)) t
  rwa [D.jointBound.zero] at he

theorem zero (X : Sample n) (x : ℝ) : D.motion X 0 x = x := by
  rw [motion,D.jointBound.zero]

theorem deriv (X : Sample n) (x t : ℝ) :
    HasDerivAt (fun u => D.motion X u x) (D.velocity (D.points X t,D.motion X t x)) t := by
  rw [← D.first X x t]
  exact (ContinuousLinearMap.snd ℝ (Sample n) ℝ).hasFDerivAt.comp_hasDerivAt t
    (D.jointBound.deriv (X,x) t)

theorem sample_eq (X : Sample n) (t : ℝ) : D.motion X t ∘ X = D.points X t := by
  funext i
  have df (u) : HasDerivAt (D.points X) (D.sampleField (D.points X u)) u :=
    D.sampleBound.deriv X u
  have he := D.jointBound.solve (f:=fun u => (D.points X u,D.points X u i))
    (fun u => (df u).prodMk (Iff.mp hasDerivAt_pi (df u) i)) t
  have h0 : D.points X 0 = X := D.sampleBound.zero X
  rw [h0] at he
  exact congrArg Prod.snd he.symm

theorem add (X : Sample n) (x s t : ℝ) :
    D.motion (D.motion X s ∘ X) t (D.motion X s x) = D.motion X (s+t) x := by
  rw [D.sample_eq,← D.first X x s]
  exact congrArg Prod.snd (D.jointBound.add (X,x) s t)

theorem inverse (X : Sample n) (x t : ℝ) :
    D.motion (D.motion X t ∘ X) (-t) (D.motion X t x) = x := by
  rw [D.add,add_neg_cancel,D.zero]

theorem mono (X : Sample n) (t : ℝ) : StrictMono (D.motion X t) := by
  intro x y hxy
  by_contra! h
  have cont (z : ℝ) : Continuous (fun u => D.motion X u z) :=
    continuous_iff_continuousAt.mpr fun u => (D.deriv X z u).continuousAt
  obtain ⟨u,_,he⟩ := isPreconnected_univ.intermediate_value₂
    (mem_univ (0:ℝ)) (mem_univ t) (cont x).continuousOn (cont y).continuousOn
    (by simpa only [D.zero] using hxy.le) h
  apply hxy.ne
  simpa only [D.inverse] using congrArg (D.motion (D.motion X u ∘ X) (-u)) he

theorem measurable (t : ℝ) : Measurable (fun X => D.motion X t ∘ X) := by
  simp_rw [D.sample_eq]
  exact (D.sampleBound.continuous t).measurable

theorem fixed (X : Sample n) (x t : ℝ) (hx : ∀ Y, D.velocity (Y,x) = 0) :
    D.motion X t x = x := by
  have df (u) : HasDerivAt (D.points X) (D.sampleField (D.points X u)) u :=
    D.sampleBound.deriv X u
  have dz (u) : HasDerivAt (fun _ => x) (D.velocity (D.points X u,x)) u := by
    rw [hx]; exact hasDerivAt_const _ _
  have he := D.jointBound.solve (f:=fun u => (D.points X u,x))
    (fun u => (df u).prodMk (dz u)) t
  have h0 : D.points X 0 = X := D.sampleBound.zero X
  rw [h0] at he
  exact congrArg Prod.snd he.symm

open PoissonGrid
variable {j m : ℕ}

theorem padding (i : Fin (j+1)) (X : Sample m) (k : Fin n) (hk : m ≤ k.val) :
    decode n (record i (draw m X)) k = 2 := by
  let F := probe (record i (draw m X)) k.val
  classical
  have ub (q : ℚ) : F q ≤ 2 := by unfold F probe; split <;> grind
  change iSup F = 2
  refine le_antisymm (ciSup_le ub) (le_of_not_gt fun h => ?_)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  have hcount : record i (draw m X) q ≤ k.val := by
    change (∑ a, if X a ∈ cell i q then (1:ℕ) else 0) ≤ _
    apply le_trans _ hk
    exact (Finset.sum_le_sum (fun a _ => show (if X a ∈ cell i q then 1 else 0) ≤ 1 by
      split <;> decide)).trans (by simp)
  have he : F q = q := ite_eq_left ⟨hq',hcount⟩
  exact hq.not_ge (he ▸ le_ciSup (f:=F) ⟨2,forall_mem_range.mpr ub⟩ q)

/-- Truncation to the first n observations and padding both commute with transport. -/
theorem decode_map (i : Fin (j+1)) (X : Sample m) (f : ℝ → ℝ)
    (hm : StrictMono f) (hl : f (start i) = start i) (hr : f (stop i) = stop i)
    (hp : f 2 = 2) :
    decode n (record i (draw m (f ∘ X))) = f ∘ decode n (record i (draw m X)) := by
  have pad_eq : pad i (f ∘ X) = f ∘ pad i X := by
    funext k
    have he : f (X k) ∈ Ioc (start i) (stop i) ↔ X k ∈ Ioc (start i) (stop i) := by
      simpa only [hl,hr,mem_Ioc] using
        (show f (X k) ∈ Ioc (f (start i)) (f (stop i)) ↔ X k ∈ Ioc (start i) (stop i) by
          exact and_congr hm.lt_iff_lt hm.le_iff_le)
    simp only [pad,Function.comp_apply,he]
    split <;> simp [hp]
  funext k
  by_cases hk : k.val < m
  · let u : Fin m := ⟨k.val,hk⟩
    change decode m (record i (draw m (f ∘ X))) u = f (decode m (record i (draw m X)) u)
    rw [decode_record,decode_record,pad_eq]
    have hsort : (f ∘ pad i X) ∘ Tuple.sort (pad i X) =
        (f ∘ pad i X) ∘ Tuple.sort (f ∘ pad i X) :=
      (Tuple.comp_sort_eq_comp_iff_monotone ..).mpr (hm.monotone.comp (Tuple.monotone_sort (pad i X)))
    rw [← hsort]
    rfl
  rw [padding _ _ _ (le_of_not_gt hk),Function.comp_apply,padding _ _ _ (le_of_not_gt hk),hp]

def shift (i : Fin (j+1)) (t : ℝ) (w : Batch) :=
  draw w.1 (D.motion (decode n (record i w)) t ∘ w.2)

theorem shift_meas (i : Fin (j+1)) (t : ℝ) : Measurable (D.shift i t) := by
  apply measurable_batch
  intro m
  apply (measurable_draw m).comp
  apply Measurable.of_eval
  intro k
  have hs := (decode_meas n).comp ((record_meas i).comp (measurable_draw m))
  exact ((D.jointBound.continuous t).snd.measurable.comp (hs.prodMk (measurable_pi_apply k)))

def Stops (i : Fin (j+1)) : Prop :=
  ∀ X, D.velocity (X,start i) = 0 ∧ D.velocity (X,stop i) = 0 ∧ D.velocity (X,2) = 0

theorem decode_shift {i : Fin (j+1)} (h : D.Stops i) (w : Batch) (t : ℝ) :
    decode n (record i (D.shift i t w)) = D.points (decode n (record i w)) t := by
  rw [← D.sample_eq]
  exact decode_map i w.2 _ (D.mono _ _) (D.fixed _ _ _ (fun X => (h X).1))
    (D.fixed _ _ _ (fun X => (h X).2.1)) (D.fixed _ _ _ (fun X => (h X).2.2))

theorem shift_inverse {i : Fin (j+1)} (h : D.Stops i) (w : Batch) (t : ℝ) :
    D.shift i (-t) (D.shift i t w) = w := by
  have he : D.motion (decode n (record i (D.shift i t w))) (-t) ∘
      (D.motion (decode n (record i w)) t ∘ w.2) = w.2 := by
    rw [D.decode_shift h,← D.sample_eq]
    exact funext fun k => D.inverse _ _ _
  exact congrArg (draw w.1) he

end Transport

open PoissonGrid MeasureTheory

variable {n j : ℕ}

def Transport.family (D : Fin 2 → Fin (j+1) → Transport n)
    (mesh : Finset ℝ) (hm : mesh.Nonempty) (τ B : ℝ) (ht : 0 < τ) (hb : 0 ≤ B) :
    Moves n j where
  mesh := mesh
  nonempty := hm
  step := τ
  pos := ht
  B := B
  nonneg := hb
  φ b i z := (D b i).motion (decode n z)
  meas b i t := ((D b i).measurable t).comp (decode_meas n)

namespace Moves
variable (M : Moves n j) {i : Fin (j+1)} {b : Fin 2} {D : Transport n}

theorem after_shift (stops : D.Stops i)
    (act : ∀ z, M.φ b i z = D.motion (decode n z))
    (K : ℕ) (p t : ℝ) (w : Batch) :
    M.after K p t b i w = M.initial K p i (D.shift i t w) := by
  unfold after moved initial clipped
  rw [act,D.decode_shift stops,D.sample_eq]

theorem comparison_of_flow {K : ℕ} {C N p B A U V q L δ η : ℝ} {bad : Set Batch}
    (stops : D.Stops i) (act : ∀ z, M.φ b i z = D.motion (decode n z))
    (change : ∀ f : Batch → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |(∫ x, f x ∂law n) - ∫ x, f (D.shift i (-M.step) x) ∂law n| ≤ δ)
    (meas : MeasurableSet bad) (prob : (law n).real bad ≤ η)
    (tests : ∀ w ∉ bad, BlockTest (decode n (record i w)) K (start i) (stop i) C N p B A)
    (speed : ∀ w ∉ bad, let X := decode n (record i w)
      ∃ v, Speed X (2*K) (start i) (stop i) M.step U V (D.motion X) v ∧
        ∀ t ∈ Icc (-M.step) M.step, Stable X (start i) (stop i) (D.motion X t))
    (margin : M.step*U ≤ p-A) (hp : p ≤ q) (cost : M.step*(U*max B N + V) ≤ L) :
    M.Comparison (2*K) q L δ η b i := by
  refine ⟨bad,D.shift i (-M.step),meas,prob,⟨D.shift_meas _ _,change⟩,?_,?_⟩
  · intro w _
    rw [M.after_shift stops act,M.after_shift stops act]
    have inv := D.shift_inverse stops w (-M.step)
    rw [neg_neg] at inv
    rw [inv]
    exact ⟨rfl,rfl⟩
  intro w hw
  obtain ⟨v,hv,hs⟩ := speed w hw
  rw [← act (record i w)] at hv hs
  have h (t) (ht : t ∈ Icc (-M.step) M.step) :=
    (M.increment w b (tests w hw) hv ht (hs t ht) margin hp).trans cost
  rw [abs_sub_comm (M.initial _ _ _ w)]
  exact ⟨h _ ⟨by linarith [M.pos],le_rfl⟩,h _ ⟨le_rfl,by linarith [M.pos]⟩⟩

end Moves
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
