module
public import OneCut.Rate
public import OneCut.Optimal
public import Information.Joint
import Information.Expectation
import Patterns.Prune
import Mathlib.Tactic

/-! # No rule for pruning beats the sum over the nodes

A rule sees the Brownian path w and picks a pruned tree T. Its price is its mean cost per unit
length plus exp(-x)/θ times the mutual information of w and T.

* `loss_eq`: the cost of a tree, without the part that all trees share, is `extra`.
* `ref`: a reference function of the path, built down the tree from the best rule at each node.
* `ref_mean`: its mean is the mean cost of the best fixed tree minus the sum of the node gains.
* `ref_test`: no fixed tree has a mean likelihood ratio above one against it.
* `lower`: so no rule has a lower price. -/
open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk Information

variable {Q : Pattern} {θ x : ℝ}

theorem mp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {g : α → β} (hg : MeasurePreserving g μ ν) {F : β → ℝ} (hF : Measurable F) :
    ∫ a, F (g a) ∂μ = ∫ b, F b ∂ν := by
  rw [← hg.map_eq,integral_map hg.measurable.aemeasurable hF.aestronglyMeasurable]

theorem child_int {F : (ℝ → ℝ) → ℝ} (hF : Integrable F pathLaw) (j : Fin Q.k) :
    Integrable (fun w => F (child Q j w)) pathLaw :=
  (child_law Q j).integrable_comp_of_integrable hF

/-- The bias that a cut of a node of length exp x saves. -/
def bias (Q : Pattern) (x : ℝ) : ℝ := beta Q*exp (3*x)

theorem exp_child (Q : Pattern) (j : Fin Q.k) (x : ℝ) :
    exp (x+log (Q.p j)) = exp x*Q.p j := by rw [exp_add,exp_log (Q.pos j)]

theorem exp3_child (Q : Pattern) (j : Fin Q.k) (x : ℝ) :
    exp (3*(x+log (Q.p j))) = exp (3*x)*Q.p j^3 := by
  rw [mul_add,exp_add,show 3*log (Q.p j) = log (Q.p j)+log (Q.p j)+log (Q.p j) by ring,exp_add,
    exp_add,exp_log (Q.pos j)]
  ring

/-- The bias of a node is the bias saved plus the bias of its pieces. -/
theorem bias_split (Q : Pattern) (x : ℝ) :
    exp (3*x)/12 = bias Q x+∑ j, exp (3*(x+log (Q.p j)))/12 := by
  simp only [exp3_child,bias,beta]
  rw [← Finset.sum_div,← Finset.mul_sum]
  ring

/-- Cost of a tree on a node of length exp x, not per unit length, without the shared term. -/
def extra : PTree (one Q) → ℝ → (ℝ → ℝ) → ℝ
  | .leaf, x, _ => exp (3*x)/12
  | .node _ c, x, w => noise Q w+∑ j, extra (c j) (x+log (Q.p j)) (child Q j w)

theorem loss_eq (T : PTree (one Q)) (x : ℝ) {w : ℝ → ℝ} (hw : w 0 = 0) :
    exp x*rel T x w = extra T x w+w 1^2 := by
  induction T generalizing x w with
  | leaf =>
    have e1 : exp x*exp (-x) = 1 := by rw [← exp_add]; simp
    have e2 : exp x*exp (2*x) = exp (3*x) := by rw [← exp_add]; ring_nf
    rw [rel,extra]; linear_combination e2/12+w 1^2*e1
  | node i c ih =>
    have h (j : Fin Q.k) : exp x*(Q.p j*rel (c j) (x+log (Q.p j)) (child Q j w)) =
        extra (c j) (x+log (Q.p j)) (child Q j w)+val Q j w^2 := by
      rw [← mul_assoc,← exp_child,ih j _ (child_zero j w)]; rfl
    rw [rel,extra,Finset.mul_sum]
    refine (Finset.sum_congr rfl fun j _ => h j).trans ?_
    rw [Finset.sum_add_distrib,noise,hw]; ring

theorem extra_inv (T : PTree (one Q)) (x : ℝ) : Inv (extra T x) := by
  induction T generalizing x with
  | leaf => exact fun _ => rfl
  | node i c ih =>
    intro w
    rw [extra,extra,noise_inv]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => (ih j _).child j w)

theorem extra_meas (T : PTree (one Q)) (x : ℝ) : Measurable (extra T x) := by
  induction T generalizing x with
  | leaf => exact measurable_const
  | node i c ih =>
    exact (noise_meas Q).add (Finset.measurable_fun_sum _ fun j _ => (ih j _).comp (child_meas j))

theorem extra_nonneg (T : PTree (one Q)) (x : ℝ) (w : ℝ → ℝ) : 0 ≤ extra T x w := by
  induction T generalizing x w with
  | leaf => rw [extra]; positivity
  | node i c ih =>
    rw [extra,noise_resid]
    exact add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.sum_nonneg fun j _ => ih j _ _)

theorem extra_int (T : PTree (one Q)) (x : ℝ) : Integrable (extra T x) pathLaw := by
  induction T generalizing x with
  | leaf => exact integrable_const _
  | node i c ih =>
    exact (node_noise Q).int.add (integrable_finsetSum _ fun j _ =>
      (child_law Q j).integrable_comp_of_integrable (ih j _))

/-- The prior probability of a cut at a node of length exp x. -/
def prob (Q : Pattern) (θ x : ℝ) : ℝ := best pathLaw (noise Q) (dof Q) θ (bias Q x)

/-- What a node adds to the reference. -/
def node (Q : Pattern) (θ x : ℝ) (w : ℝ → ℝ) : ℝ :=
  bias Q x-(1/θ)*lmix (prob Q θ x) (-θ*(noise Q w-bias Q x))

/-- The reference with N levels of nodes. -/
def ref (Q : Pattern) (θ : ℝ) : ℕ → ℝ → (ℝ → ℝ) → ℝ
  | 0, x, _ => exp (3*x)/12
  | N+1, x, w => node Q θ x w+∑ j, ref Q θ N (x+log (Q.p j)) (child Q j w)

theorem prob_spec (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (x : ℝ) :
    Best pathLaw (noise Q) θ (bias Q x) (prob Q θ x) := best_spec (node_noise Q) hθ hθ' _

theorem node_int (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (x : ℝ) : Integrable (node Q θ x) pathLaw :=
  (integrable_const _).sub ((lmix_int (node_noise Q) (prob_spec hθ hθ' x).mem θ _).const_mul _)

theorem node_mean (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (x : ℝ) :
    ∫ w, node Q θ x w ∂pathLaw = min (dof Q:ℝ) (bias Q x)-nodeGain Q θ (bias Q x) := by
  have hb := prob_spec (Q := Q) hθ hθ' x
  unfold node
  rw [integral_sub (integrable_const _) ((lmix_int (node_noise Q) hb.mem θ _).const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul,
    ← cost_eq (node_noise Q) hb.mem hθ,hb.price,nodeGain,gain]
  ring

theorem node_meas (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (x : ℝ) : Measurable (node Q θ x) :=
  measurable_const.sub (measurable_const.mul
    ((lmix_cont (prob_spec hθ hθ' x).mem).measurable.comp
      (((noise_meas Q).sub_const _).const_mul _)))

theorem ref_meas (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (N : ℕ) (x : ℝ) : Measurable (ref Q θ N x) := by
  induction N generalizing x with
  | zero => exact measurable_const
  | succ N ih =>
    exact (node_meas hθ hθ' x).add
      (Finset.measurable_fun_sum _ fun j _ => (ih _).comp (child_meas j))

theorem ref_int (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (N : ℕ) (x : ℝ) :
    Integrable (ref Q θ N x) pathLaw := by
  induction N generalizing x with
  | zero => exact integrable_const _
  | succ N ih =>
    exact (node_int hθ hθ' x).add (integrable_finsetSum _ fun j _ =>
      (child_law Q j).integrable_comp_of_integrable (ih _))

theorem ref_inv (N : ℕ) (x : ℝ) : Inv (ref Q θ N x) := by
  induction N generalizing x with
  | zero => exact fun _ => rfl
  | succ N ih =>
    intro w
    rw [ref,ref,node,node,noise_inv]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => (ih _).child j w)

/-! ### The best fixed tree -/

/-- Least mean of `extra` over the trees with at most N levels. -/
def fixed (Q : Pattern) : ℕ → ℝ → ℝ
  | 0, x => exp (3*x)/12
  | N+1, x => min (dof Q:ℝ) (bias Q x)+∑ j, fixed Q N (x+log (Q.p j))

theorem ref_mean (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (N : ℕ) (x : ℝ) :
    ∫ w, ref Q θ N x w ∂pathLaw =
      fixed Q N x-exp x*∑ n ∈ Finset.range N, level Q (source Q θ) n x := by
  induction N generalizing x with
  | zero => simp [ref,fixed]
  | succ N ih =>
    have hi (j : Fin Q.k) := child_int (ref_int (Q := Q) hθ hθ' N (x+log (Q.p j))) j
    have e : ∫ w, ref Q θ (N+1) x w ∂pathLaw =
        ∫ w, node Q θ x w ∂pathLaw+∑ j, ∫ w, ref Q θ N (x+log (Q.p j)) w ∂pathLaw := by
      simp only [ref]
      rw [integral_add (node_int hθ hθ' x) (integrable_finsetSum _ fun j _ => hi j),
        integral_finsetSum _ fun j _ => hi j]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => integral_child (ref_meas hθ hθ' _ _) Q j)
    have e1 : exp x*exp (-x) = 1 := by rw [← exp_add]; simp
    have e2 : exp x*∑ n ∈ Finset.range N, level Q (source Q θ) (n+1) x =
        ∑ j, exp (x+log (Q.p j))*
          ∑ n ∈ Finset.range N, level Q (source Q θ) n (x+log (Q.p j)) := by
      simp only [level,exp_child]
      rw [Finset.sum_comm,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; ring
    rw [e,node_mean hθ hθ']
    simp only [ih]
    rw [Finset.sum_sub_distrib,← e2,Finset.sum_range_succ',fixed,level,source,← bias]
    linear_combination nodeGain Q θ (bias Q x)*e1

theorem extra_node_mean (i : Unit) (c : Fin Q.k → PTree (one Q)) (x : ℝ) :
    ∫ w, extra (.node i c) x w ∂pathLaw =
      dof Q+∑ j, ∫ w, extra (c j) (x+log (Q.p j)) w ∂pathLaw := by
  have hi (j : Fin Q.k) := child_int (extra_int (c j) (x+log (Q.p j))) j
  simp only [extra]
  rw [integral_add (node_noise Q).int (integrable_finsetSum _ fun j _ => hi j),
    integral_finsetSum _ fun j _ => hi j,(node_noise Q).mean]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => integral_child (extra_meas _ _) Q j)

theorem bias_mono (Q : Pattern) : Monotone (bias Q) := fun x y h => by
  unfold bias
  have := beta_pos Q
  gcongr

theorem child_lt (Q : Pattern) (j : Fin Q.k) (x : ℝ) : x+log (Q.p j) ≤ x := by
  linarith [log_p_neg Q j]

/-- Where a cut does not pay, a leaf is best. -/
theorem fixed_low (N : ℕ) : ∀ x, bias Q x ≤ dof Q → fixed Q N x = exp (3*x)/12 := by
  induction N with
  | zero => exact fun _ _ => rfl
  | succ N ih =>
    intro x hx
    rw [fixed,min_eq_right hx,bias_split Q x]
    exact congrArg _ (Finset.sum_congr rfl fun j _ =>
      ih _ ((bias_mono Q (child_lt Q j x)).trans hx))

theorem fixed_le_leaf (N : ℕ) (x : ℝ) : fixed Q N x ≤ exp (3*x)/12 := by
  induction N generalizing x with
  | zero => exact le_rfl
  | succ N ih =>
    rw [fixed,bias_split Q x]
    exact add_le_add (min_le_right _ _) (Finset.sum_le_sum fun j _ => ih _)

/-- The least mean over all trees is attained. -/
theorem fixed_attained (N : ℕ) (x : ℝ) :
    ∃ T : PTree (one Q), ∫ w, extra T x w ∂pathLaw = fixed Q N x := by
  induction N generalizing x with
  | zero => exact ⟨.leaf,by simp [extra,fixed]⟩
  | succ N ih =>
    by_cases hx : bias Q x ≤ dof Q
    · exact ⟨.leaf,by rw [fixed_low _ x hx]; simp [extra]⟩
    · choose c hc using fun j => ih (x+log (Q.p j))
      refine ⟨.node () c,?_⟩
      rw [extra_node_mean,fixed,min_eq_left (not_le.mp hx).le]
      simp only [hc]

theorem base_mean (T : PTree (one Q)) : ∀ x, bias Q x ≤ dof Q →
    exp (3*x)/12 ≤ ∫ w, extra T x w ∂pathLaw := by
  induction T with
  | leaf => intro x _; simp [extra]
  | node i c ih =>
    intro x hx
    rw [extra_node_mean,bias_split Q x]
    exact add_le_add hx (Finset.sum_le_sum fun j _ => ih j _ ((bias_mono Q (child_lt Q j x)).trans hx))

theorem fixed_le {u : ℝ} (hu : ∀ j, log (Q.p j) ≤ -u) (N : ℕ) : ∀ x, bias Q (x-N*u) ≤ dof Q →
    ∀ T : PTree (one Q), fixed Q N x ≤ ∫ w, extra T x w ∂pathLaw := by
  induction N with
  | zero => intro x hx T; exact base_mean T x (by simpa using hx)
  | succ N ih =>
    intro x hx T
    cases T with
    | leaf => simpa [extra] using fixed_le_leaf (Q := Q) (N+1) x
    | node i c =>
      rw [extra_node_mean,fixed]
      refine add_le_add (min_le_left _ _) (Finset.sum_le_sum fun j _ => ih _ ?_ _)
      refine (bias_mono Q ?_).trans hx
      push_cast; linarith [hu j]

/-! ### The reference bounds every tree -/

/-- Below this length no rule cuts. -/
def Low (Q : Pattern) (θ x : ℝ) : Prop := bias Q x ≤ dof Q-4*dof Q*θ

theorem Low.mono {y : ℝ} (h : Low Q θ x) (hy : y ≤ x) : Low Q θ y := (bias_mono Q hy).trans h

theorem Low.blind (h : Low Q θ x) (hθ : 0 < θ) : bias Q x ≤ dof Q :=
  h.trans (by have : (0:ℝ) ≤ dof Q := Nat.cast_nonneg _; nlinarith)

theorem Low.prob (h : Low Q θ x) : prob Q θ x = 0 := best_low h

theorem low_of_le (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (hx : x ≤ logTie Q-3*θ) : Low Q θ x := by
  have h1 : exp (3*(x-logTie Q)) ≤ exp (-(9*θ)) := exp_le_exp.mpr (by linarith)
  have h2 : exp (-(9*θ)) ≤ (1+9*θ)⁻¹ := by
    rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (9*θ)])
  have h3 : (1+9*θ)⁻¹ ≤ 1-4*θ := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have : (0:ℝ) ≤ dof Q := Nat.cast_nonneg _
  rw [Low,bias,bias_eq]
  nlinarith

/-- Likelihood of the choice with prior indicator p at one node. -/
theorem node_cut (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (x : ℝ) (w : ℝ → ℝ) :
    exp (-θ*(noise Q w-node Q θ x w)) = ratio (prob Q θ x) 1 (-θ*(noise Q w-bias Q x)) := by
  have hm := mix_pos (prob_spec (Q := Q) hθ hθ' x).mem (-θ*(noise Q w-bias Q x))
  rw [ratio,node,sub_self,zero_add,one_mul,show -θ*(noise Q w-(bias Q x-1/θ*lmix (prob Q θ x)
    (-θ*(noise Q w-bias Q x)))) = -θ*(noise Q w-bias Q x)-lmix (prob Q θ x)
    (-θ*(noise Q w-bias Q x)) by field_simp; ring,exp_sub,lmix,exp_log hm]

theorem node_leaf (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (x : ℝ) (w : ℝ → ℝ) :
    exp (-θ*(bias Q x-node Q θ x w)) = ratio (prob Q θ x) 0 (-θ*(noise Q w-bias Q x)) := by
  have hm := mix_pos (prob_spec (Q := Q) hθ hθ' x).mem (-θ*(noise Q w-bias Q x))
  rw [ratio,node,sub_zero,zero_mul,add_zero,show -θ*(bias Q x-(bias Q x-1/θ*lmix (prob Q θ x)
    (-θ*(noise Q w-bias Q x)))) = 0-lmix (prob Q θ x)
    (-θ*(noise Q w-bias Q x)) by field_simp; ring,exp_sub,lmix,exp_log hm,exp_zero]

theorem ratio_lint (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (x : ℝ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ∫⁻ w, ENNReal.ofReal (ratio (prob Q θ x) p (-θ*(noise Q w-bias Q x))) ∂pathLaw ≤ 1 := by
  have hb := prob_spec (Q := Q) hθ hθ' x
  rw [← ofReal_integral_eq_lintegral_ofReal (hb.int p hp)
    (Eventually.of_forall fun _ => ratio_nonneg hb.mem hp)]
  exact ENNReal.ofReal_le_one.mpr (hb.mean p hp)

/-- One step down the tree. -/
theorem step_test {φ : ℝ → ℝ} (hφ : Measurable φ) (h1 : ∫⁻ w, ENNReal.ofReal (exp (φ (noise Q w)))
      ∂pathLaw ≤ 1) {f : Fin Q.k → (ℝ → ℝ) → ℝ} (hf : ∀ j, Measurable (f j)) (hi : ∀ j, Inv (f j))
    (h2 : ∀ j, ∫⁻ w, ENNReal.ofReal (exp (f j w)) ∂pathLaw ≤ 1) :
    ∫⁻ w, ENNReal.ofReal (exp (φ (noise Q w)+∑ j, f j (child Q j w))) ∂pathLaw ≤ 1 := by
  have e (w : ℝ → ℝ) : ENNReal.ofReal (exp (φ (noise Q w)+∑ j, f j (child Q j w))) =
      ENNReal.ofReal (exp (φ (noise Q w)))*∏ j, ENNReal.ofReal (exp (f j (child Q j w))) := by
    rw [exp_add,ENNReal.ofReal_mul (exp_pos _).le,exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  simp only [e]
  rw [split_lint (φ := fun s => ENNReal.ofReal (exp (φ s)))
    (f := fun j w => ENNReal.ofReal (exp (f j w))) (by fun_prop)
    (fun j => by have := hf j; fun_prop) fun j w => by simp only [hi j w]]
  exact mul_le_one h1 (Finset.prod_le_one fun j _ => h2 j)

/-- Mean likelihood ratio of a tree against the reference. -/
def test (T : PTree (one Q)) (θ : ℝ) (N : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (exp (-θ*(extra T x w-ref Q θ N x w))) ∂pathLaw

theorem base_test (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (T : PTree (one Q)) :
    ∀ x, Low Q θ x → test T θ 0 x ≤ 1 := by
  induction T with
  | leaf => intro x _; simp [test,extra,ref]
  | node i c ih =>
    intro x hx
    have h1 := ratio_lint (Q := Q) hθ hθ' x (p := 1) ⟨zero_le_one,le_rfl⟩
    rw [hx.prob] at h1
    have h := step_test (Q := Q) (φ := fun s => -θ*(s-bias Q x)) (by fun_prop)
      (by simpa [ratio] using h1)
      (f := fun j w => -θ*(extra (c j) (x+log (Q.p j)) w-ref Q θ 0 (x+log (Q.p j)) w))
      (fun j => ((extra_meas _ _).sub (ref_meas hθ hθ' _ _)).const_mul _)
      (fun j w => by simp only [extra_inv _ _ w,ref_inv _ _ w])
      fun j => ih j _ (hx.mono (child_lt Q j x))
    refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) h
    congr 2
    simp only [extra,ref]
    rw [bias_split Q x,← Finset.mul_sum,Finset.sum_sub_distrib]; ring

/-- **No fixed tree beats the reference.** -/
theorem ref_test (hθ : 0 < θ) (hθ' : θ ≤ 1/4) {u : ℝ} (hu : ∀ j, log (Q.p j) ≤ -u) (N : ℕ) :
    ∀ x, Low Q θ (x-N*u) → ∀ T : PTree (one Q), test T θ N x ≤ 1 := by
  induction N with
  | zero => intro x hx T; exact base_test hθ hθ' T x (by simpa using hx)
  | succ N ih =>
    intro x hx T
    have hc (j : Fin Q.k) : Low Q θ (x+log (Q.p j)-N*u) :=
      hx.mono (by push_cast; linarith [hu j])
    have hm := node_meas (Q := Q) hθ hθ' x
    have hl := (lmix_cont (prob_spec (Q := Q) hθ hθ' x).mem).measurable
    cases T with
    | leaf =>
      have h1 := ratio_lint (Q := Q) hθ hθ' x (p := 0) ⟨le_rfl,zero_le_one⟩
      simp only [← node_leaf hθ hθ'] at h1
      have h := step_test (Q := Q)
        (φ := fun s => -θ*(bias Q x-(bias Q x-(1/θ)*lmix (prob Q θ x) (-θ*(s-bias Q x)))))
        (by fun_prop) h1
        (f := fun j w => -θ*(extra .leaf (x+log (Q.p j)) w-ref Q θ N (x+log (Q.p j)) w))
        (fun j => ((extra_meas (Q := Q) _ _).sub (ref_meas hθ hθ' _ _)).const_mul _)
        (fun j w => by simp only [extra_inv (Q := Q) _ _ w,ref_inv _ _ w])
        fun j => ih _ (hc j) .leaf
      refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) h
      congr 2
      simp only [extra,ref,node]
      rw [bias_split Q x,← Finset.mul_sum,Finset.sum_sub_distrib]; ring
    | node i c =>
      have h1 := ratio_lint (Q := Q) hθ hθ' x (p := 1) ⟨zero_le_one,le_rfl⟩
      simp only [← node_cut hθ hθ'] at h1
      have h := step_test (Q := Q)
        (φ := fun s => -θ*(s-(bias Q x-(1/θ)*lmix (prob Q θ x) (-θ*(s-bias Q x)))))
        (by fun_prop) h1
        (f := fun j w => -θ*(extra (c j) (x+log (Q.p j)) w-ref Q θ N (x+log (Q.p j)) w))
        (fun j => ((extra_meas (Q := Q) _ _).sub (ref_meas hθ hθ' _ _)).const_mul _)
        (fun j w => by simp only [extra_inv (Q := Q) _ _ w,ref_inv _ _ w])
        fun j => ih _ (hc j) (c j)
      refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) h
      congr 2
      simp only [extra,ref,node]
      rw [← Finset.mul_sum,Finset.sum_sub_distrib]; ring

/-! ### The bound for rules -/

instance : MeasurableSpace (PTree (one Q)) := ⊤
instance : DiscreteMeasurableSpace (PTree (one Q)) := ⟨fun _ => trivial⟩

/-- Mean cost per unit length of the best fixed tree. -/
def fixedCost (Q : Pattern) (x : ℝ) : ℝ := ⨅ T : PTree (one Q), ∫ w, rel T x w ∂pathLaw

/-- Price of a rule: mean cost per unit length, plus exp(-x)/θ per nat. -/
def price (θ x : ℝ) (ρ : Measure ((ℝ → ℝ) × PTree (one Q))) : ℝ :=
  ∫ z, rel z.2 x z.1 ∂ρ+exp (-x)/θ*(mutualInfo ρ).toReal

theorem path_zero : ∀ᵐ w ∂pathLaw, w 0 = 0 := by
  have m := (path_clock.gaussian.hasGaussianLaw_eval 0).memLp_two
  have h1 : Var[fun w : ℝ → ℝ => w 0; pathLaw] = 0 := by
    rw [← covariance_self (measurable_pi_apply _).aemeasurable]
    exact (path_clock.cov 0 0).trans (by rw [min_self,end_zero])
  filter_upwards [ae_eq_integral_of_variance_eq_zero m h1] with w h
  rw [h]; exact path_clock.centered 0

theorem sq_int : Integrable (fun w : ℝ → ℝ => w 1^2) pathLaw :=
  (path_clock.gaussian.hasGaussianLaw_eval 1).memLp_two.integrable_sq

theorem sq_mean : ∫ w : ℝ → ℝ, w 1^2 ∂pathLaw = 1 := by
  have h := path_clock.second (l := 0) (r := 1) zero_le_one
  rw [end_one,end_zero,sub_zero] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [path_zero] with w hw
  rw [hw,sub_zero]

theorem rel_eq (T : PTree (one Q)) (x : ℝ) {w : ℝ → ℝ} (hw : w 0 = 0) :
    rel T x w = exp (-x)*(extra T x w+w 1^2) := by
  rw [← loss_eq T x hw,← mul_assoc,← exp_add]; simp

theorem rel_mean (T : PTree (one Q)) (x : ℝ) :
    ∫ w, rel T x w ∂pathLaw = exp (-x)*(∫ w, extra T x w ∂pathLaw+1) := by
  rw [← sq_mean,← integral_add (extra_int T x) sq_int,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [path_zero] with w hw
  exact rel_eq T x hw

theorem fixedCost_eq {u : ℝ} (hu : ∀ j, log (Q.p j) ≤ -u) (N : ℕ)
    (hx : bias Q (x-N*u) ≤ dof Q) : fixedCost Q x = exp (-x)*(fixed Q N x+1) := by
  obtain ⟨T,hT⟩ := fixed_attained (Q := Q) N x
  have hb (T : PTree (one Q)) : exp (-x)*(fixed Q N x+1) ≤ ∫ w, rel T x w ∂pathLaw := by
    rw [rel_mean]
    have := fixed_le hu N x hx T
    gcongr
  refine le_antisymm ?_ (le_ciInf hb)
  rw [← hT,← rel_mean]
  exact ciInf_le ⟨_,forall_mem_range.mpr hb⟩ T

/-- The number of levels that matter, and the value of the reference. -/
theorem value_eq (Q : Pattern) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (x : ℝ) : ∃ u > 0,
    (∀ j, log (Q.p j) ≤ -u) ∧ ∃ N : ℕ, Low Q θ (x-N*u) ∧
      fixedCost Q x-nodeSum Q (source Q θ) x =
        exp (-x)*(∫ w, ref Q θ N x w ∂pathLaw+1) := by
  obtain ⟨u,hu,hs⟩ := exists_step Q
  obtain ⟨N,hN⟩ := exists_nat_ge ((x-(logTie Q-3*θ))/u)
  have hN' : x ≤ logTie Q-3*θ+N*u := by have := (div_le_iff₀ hu).mp hN; linarith
  have hl : Low Q θ (x-N*u) := low_of_le hθ hθ' (by linarith)
  refine ⟨u,hu,hs,N,hl,?_⟩
  have hz : ∀ y ≤ logTie Q-3*θ, source Q θ y = 0 := fun y hy => source_window hθ hθ' (by
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
  have e : nodeSum Q (source Q θ) x = ∑ n ∈ Finset.range N, level Q (source Q θ) n x := by
    refine tsum_eq_sum fun n hn => level_zero hz hs n x ?_
    have : (N:ℝ) ≤ n := by exact_mod_cast not_lt.mp (mt Finset.mem_range.mpr hn)
    nlinarith
  have e1 : exp (-x)*exp x = 1 := by rw [← exp_add]; simp
  rw [e,ref_mean hθ (by linarith),fixedCost_eq hs N (hl.blind hθ)]
  linear_combination (∑ n ∈ Finset.range N, level Q (source Q θ) n x)*e1

theorem pair_meas {F : PTree (one Q) → (ℝ → ℝ) → ℝ} (h : ∀ T, Measurable (F T)) :
    Measurable fun z : (ℝ → ℝ) × PTree (one Q) => F z.2 z.1 :=
  measurable_from_prod_countable_left fun T => h T

/-- **No rule beats the sum over the nodes.** -/
theorem lower (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (x : ℝ) {ρ : Measure ((ℝ → ℝ) × PTree (one Q))}
    [IsProbabilityMeasure ρ] (h1 : ρ.fst = pathLaw) (hI : mutualInfo ρ ≠ ⊤)
    (hL : Integrable (fun z => rel z.2 x z.1) ρ) :
    fixedCost Q x-nodeSum Q (source Q θ) x ≤ price θ x ρ := by
  obtain ⟨u,hu,hs,N,hl,hv⟩ := value_eq Q hθ hθ' x
  have h4 : θ ≤ 1/4 := by linarith
  have hp : MeasurePreserving Prod.fst ρ pathLaw := ⟨measurable_fst,h1⟩
  have hR := hp.integrable_comp_of_integrable (ref_int (Q := Q) hθ h4 N x)
  have hS := hp.integrable_comp_of_integrable sq_int
  have h0 : ∀ᵐ z ∂ρ, z.1 0 = 0 := hp.quasiMeasurePreserving.ae path_zero
  let f := fun z : (ℝ → ℝ) × PTree (one Q) => -θ*(extra z.2 x z.1-ref Q θ N x z.1)
  have fe : f =ᵐ[ρ] fun z => -θ*(exp x*rel z.2 x z.1-z.1 1^2-ref Q θ N x z.1) := by
    filter_upwards [h0] with z hz
    simp only [f]; rw [loss_eq z.2 x hz]; ring
  have hi1 := ((hL.const_mul (exp x)).sub hS).sub hR
  have hf : Integrable f ρ := (hi1.const_mul (-θ)).congr fe.symm
  have fm : Measurable f := pair_meas fun T =>
    ((extra_meas T x).sub (ref_meas hθ h4 N x)).const_mul _
  have hq : ∫⁻ z, ENNReal.ofReal (exp (f z)) ∂(ρ.fst.prod ρ.snd) ≤ 1 := by
    rw [h1,lintegral_prod_symm _ (by fun_prop)]
    calc
      _ ≤ ∫⁻ _, 1 ∂ρ.snd := lintegral_mono fun T => ref_test hθ h4 hs N x hl T
      _ = 1 := by simp
  have he0 : 0 ≤ᵐ[ρ.fst.prod ρ.snd] fun z => exp (f z) := Eventually.of_forall fun _ => (exp_pos _).le
  have hi : Integrable (fun z => exp (f z)) (ρ.fst.prod ρ.snd) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) he0).mp
      (hq.trans_lt ENNReal.one_lt_top).ne
  have hb : ∫ z, exp (f z) ∂(ρ.fst.prod ρ.snd) ≤ exp 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae he0 (by fun_prop),exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq)
  have key := entropy_mgf hI hf hi hb
  have ev : ∫ z, f z ∂ρ = -θ*(exp x*∫ z, rel z.2 x z.1 ∂ρ-1-∫ w, ref Q θ N x w ∂pathLaw) := by
    have e1 : ∫ z, (z.1 1)^2 ∂ρ = 1 :=
      (mp_integral hp (F := fun w : ℝ → ℝ => w 1^2) (by fun_prop)).trans sq_mean
    have e2 : ∫ z, ref Q θ N x z.1 ∂ρ = ∫ w, ref Q θ N x w ∂pathLaw :=
      mp_integral hp (ref_meas hθ h4 N x)
    rw [integral_congr_ae fe,integral_const_mul]
    congr 1
    refine (integral_sub ((hL.const_mul (exp x)).sub hS) hR).trans ?_
    refine congrArg₂ _ ((integral_sub (hL.const_mul (exp x)) hS).trans ?_) e2
    exact congrArg₂ _ (integral_const_mul _ _) e1
  rw [ev,add_zero] at key
  change _ ≤ (mutualInfo ρ).toReal at key
  rw [hv,price]
  have e1 : exp (-x)*exp x = 1 := by rw [← exp_add]; simp
  have h5 : ∫ w, ref Q θ N x w ∂pathLaw+1 ≤
      exp x*∫ z, rel z.2 x z.1 ∂ρ+(mutualInfo ρ).toReal/θ := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hθ]; linarith
  refine (mul_le_mul_of_nonneg_left h5 (exp_pos (-x)).le).trans_eq ?_
  linear_combination (∫ z, rel z.2 x z.1 ∂ρ)*e1

end OracleCount.OneCut
