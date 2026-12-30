module
public import Patterns.Renewal
public import Patterns.Finite
public import Patterns.Cells
public import HaarRisk.PathLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # The oracle on one interval with constant slope

The noise is Brownian motion on the unit interval. Each piece of a cut sees a rescaled copy of the
noise, and copies for different pieces are independent. `risk x` is the mean cost per unit length
on an interval of length exp x in natural units. It follows a continuous profile, and the cost
itself is close to its mean. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk

variable {ι : Type*} {S : ι → Pattern} {η : ℝ}

theorem Fine.renewal [Nonempty ι] (h : Fine S η) {g : ℝ → ℝ}
    (hg : ∀ x i, g x ≤ ∑ j, (S i).p j * g (x+log ((S i).p j))) : Renewal (logSteps S) g := by
  have i₀ := Classical.arbitrary ι
  have hη := h.pos
  have h1 (i) (j : Fin (S i).k) : (S i).p j ≤ 1-η := by
    obtain ⟨j',_,hj⟩ := (S i).other j
    linarith [h.le i j']
  have hη' : 0 < 1-η := ((S i₀).pos ⟨0,(S i₀).kpos⟩).trans_le (h1 i₀ _)
  refine ⟨⟨_,i₀,⟨0,(S i₀).kpos⟩,rfl⟩,⟨-log (1-η),neg_pos.mpr (log_neg hη' (by linarith)),?_⟩,
    ⟨-log η,?_⟩,?_⟩
  · rintro a ⟨i,j,rfl⟩
    exact neg_le_neg (log_le_log ((S i).pos j) (h1 i j))
  · rintro a ⟨i,j,rfl⟩
    exact neg_le_neg (log_le_log hη (h.le i j))
  rintro a ⟨i,j,rfl⟩
  refine ⟨(S i).p j,⟨(S i).pos j,(S i).p_lt j⟩,fun x => ?_⟩
  have : Nonempty (Fin (S i).k) := ⟨j⟩
  obtain ⟨b,hb⟩ := Finite.exists_max fun j => g (x+log ((S i).p j))
  refine ⟨-log ((S i).p b),⟨i,b,rfl⟩,(hg x i).trans ?_⟩
  rw [sub_neg_eq_add,sub_neg_eq_add,← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  refine add_le_add le_rfl ?_
  rw [← (S i).sum,← Finset.add_sum_erase _ _ (Finset.mem_univ j),add_sub_cancel_left,Finset.sum_mul]
  exact Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_left (hb j') ((S i).pos j').le

/-- The noise that piece number j sees, rescaled to the unit interval. -/
def child (Q : Pattern) (j : Fin Q.k) (w : ℝ → ℝ) : ℝ → ℝ := zoom 1 (Q.cut j) (Q.cut (j+1)) w

theorem child_law (Q : Pattern) (j : Fin Q.k) : MeasurePreserving (child Q j) pathLaw pathLaw :=
  path_zoom (Q.cut_nonneg j) (Q.cut_lt j) (Q.cut_le j.isLt)

/-- Cost per unit length on an interval of length exp x with noise w. -/
def rel : PTree S → ℝ → (ℝ → ℝ) → ℝ
  | .leaf, x, w => exp (2*x)/12 + exp (-x) * w 1 ^ 2
  | .node i c, x, w => ∑ j, (S i).p j * rel (c j) (x+log ((S i).p j)) (child (S i) j w)

def best (S : ι → Pattern) (x : ℝ) (w : ℝ → ℝ) := ⨅ T : PTree S, rel T x w

def risk (S : ι → Pattern) (x : ℝ) := ∫ w, best S x w ∂pathLaw

theorem rel_nonneg (T : PTree S) (x : ℝ) (w : ℝ → ℝ) : 0 ≤ rel T x w := by
  induction T generalizing x w with
  | leaf => rw [rel]; positivity
  | node i c ih =>
    rw [rel]
    exact Finset.sum_nonneg fun j _ => mul_nonneg ((S i).pos j).le (ih j _ _)

theorem best_le (T : PTree S) (x : ℝ) (w : ℝ → ℝ) : best S x w ≤ rel T x w :=
  ciInf_le ⟨0,forall_mem_range.mpr fun T => rel_nonneg T x w⟩ T

theorem best_nonneg (S : ι → Pattern) (x : ℝ) (w : ℝ → ℝ) : 0 ≤ best S x w :=
  le_ciInf fun T => rel_nonneg T x w

theorem best_cut (i : ι) (x : ℝ) (w : ℝ → ℝ) :
    best S x w ≤ ∑ j, (S i).p j * best S (x+log ((S i).p j)) (child (S i) j w) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  choose c hc using fun j : Fin (S i).k => exists_lt_of_ciInf_lt
    (show best S (x+log ((S i).p j)) (child (S i) j w) < _ from lt_add_of_pos_right _ hε)
  refine (best_le (.node i c) x w).trans ?_
  rw [rel]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j).le ((S i).pos j).le).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,(S i).sum,one_mul,le_refl]

theorem best_scale (S : ι → Pattern) (x y : ℝ) (w : ℝ → ℝ) :
    best S y w ≤ exp (2*|y-x|)*best S x w := by
  have aux (T : PTree S) : rel T y w ≤ exp (2*|y-x|)*rel T x w := by
    induction T generalizing x y w with
    | leaf =>
      rw [rel,rel,mul_add,← mul_div_assoc,← mul_assoc,← exp_add,← exp_add]
      have h := le_abs_self (y-x)
      have h' := neg_le_abs (y-x)
      gcongr <;> linarith
    | node i c ih =>
      rw [rel,rel,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hi := ih j (x+log ((S i).p j)) (y+log ((S i).p j)) (child (S i) j w)
      rw [add_sub_add_right_eq_sub] at hi
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hi ((S i).pos j).le
  rw [mul_comm,← div_le_iff₀ (exp_pos _)]
  refine le_ciInf fun T => (div_le_iff₀ (exp_pos _)).mpr ?_
  rw [mul_comm]
  exact (best_le T y w).trans (aux T)

theorem rel_measurable (T : PTree S) (x : ℝ) : Measurable (rel T x) := by
  induction T generalizing x with
  | leaf =>
    exact measurable_const.add (measurable_const.mul ((measurable_pi_apply 1).pow_const 2))
  | node i c ih =>
    exact Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.mul ((ih j _).comp (child_law (S i) j).measurable)

variable [Finite ι]

theorem best_measurable (S : ι → Pattern) (x : ℝ) : Measurable (best S x) :=
  Measurable.iInf fun T => rel_measurable T x

/-- The cost has two moments. -/
theorem best_memLp (S : ι → Pattern) (x : ℝ) : MemLp (best S x) 2 pathLaw := by
  have h4 : MemLp (fun w : ℝ → ℝ => w 1) 4 pathLaw := by
    simpa using (path_clock.gaussian.hasGaussianLaw_eval 1).memLp (ENNReal.natCast_ne_top 4)
  have hs : MemLp (fun w : ℝ → ℝ => w 1 ^ 2) 2 pathLaw := by
    refine (memLp_two_iff_integrable_sq
      ((measurable_pi_apply 1).pow_const 2).aestronglyMeasurable).mpr ?_
    have := h4.integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun w => ?_)
    norm_num [← pow_mul]
    exact Even.pow_abs (by decide) _
  refine ((memLp_const (exp (2*x)/12)).add (hs.const_mul (exp (-x)))).mono'
    (best_measurable S x).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (best_nonneg S x w)]
  exact best_le .leaf x w

theorem best_int (S : ι → Pattern) (x : ℝ) : Integrable (best S x) pathLaw :=
  (best_memLp S x).integrable one_le_two

theorem integral_child {F : (ℝ → ℝ) → ℝ} (hF : Measurable F) (Q : Pattern) (j : Fin Q.k) :
    (∫ w, F (child Q j w) ∂pathLaw) = ∫ w, F w ∂pathLaw := by
  have hp := child_law Q j
  have h := integral_map (μ := pathLaw) hp.measurable.aemeasurable (f := F)
    hF.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

theorem child_memLp (S : ι → Pattern) (Q : Pattern) (j : Fin Q.k) (x : ℝ) :
    MemLp (fun w => best S x (child Q j w)) 2 pathLaw :=
  (best_memLp S x).comp_measurePreserving (child_law Q j)

omit [Finite ι] in
theorem risk_nonneg (S : ι → Pattern) (x : ℝ) : 0 ≤ risk S x := integral_nonneg (best_nonneg S x)

theorem risk_cut (i : ι) (x : ℝ) :
    risk S x ≤ ∑ j, (S i).p j * risk S (x+log ((S i).p j)) := by
  have hi (j : Fin (S i).k) :=
    ((child_memLp S (S i) j (x+log ((S i).p j))).integrable one_le_two).const_mul ((S i).p j)
  refine (integral_mono (best_int S x) (integrable_finsetSum _ fun j _ => hi j)
    fun w => best_cut i x w).trans_eq ?_
  rw [integral_finsetSum _ fun j _ => hi j]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_const_mul,integral_child (best_measurable S _)]; rfl

theorem risk_scale (S : ι → Pattern) (x y : ℝ) : risk S y ≤ exp (2*|y-x|)*risk S x := by
  unfold risk
  rw [← integral_const_mul]
  exact integral_mono (best_int S y) ((best_int S x).const_mul _) fun w => best_scale S x y w

/-- The mean cost follows a continuous profile. -/
theorem risk_profile [Nonempty ι] (S : ι → Pattern) : ∃ P : ℝ → ℝ, Continuous P ∧
    (∀ a ∈ AddSubgroup.closure (logSteps S), Function.Periodic P a) ∧
    Tendsto (fun x => risk S x-P x) atTop (𝓝 0) ∧
    (Dense (AddSubgroup.closure (logSteps S) : Set ℝ) → ∃ L, 0 ≤ L ∧ P = fun _ => L) := by
  obtain ⟨η,_,h⟩ := exists_fine S
  exact (h.renewal fun x i => risk_cut i x).profile (risk_nonneg S) (risk_scale S)

/-! ### The cost is close to its mean -/

theorem second_bounded [Nonempty ι] (S : ι → Pattern) :
    ∃ M : ℝ, ∀ x ≥ 0, (∫ w, best S x w ^ 2 ∂pathLaw) ≤ M := by
  obtain ⟨η,_,h⟩ := exists_fine S
  let g := fun x => ∫ w, best S x w ^ 2 ∂pathLaw
  have hm (y) : Measurable fun w => best S y w ^ 2 := (best_measurable S y).pow_const 2
  have law : Renewal (logSteps S) g := h.renewal fun x i => by
    have hi (j : Fin (S i).k) :=
      ((child_memLp S (S i) j (x+log ((S i).p j))).integrable_sq).const_mul ((S i).p j)
    refine (integral_mono (g := fun w => ∑ j, (S i).p j * best S (x+log ((S i).p j))
      (child (S i) j w)^2) (best_memLp S x).integrable_sq
      (integrable_finsetSum _ fun j _ => hi j) fun w => ?_).trans_eq ?_
    · refine (pow_le_pow_left₀ (best_nonneg S x w) (best_cut i x w) 2).trans ?_
      have hp (j) := ((S i).pos j).le
      refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun j _ => hp j)
        (fun j _ => mul_nonneg (hp j) (sq_nonneg _)) fun j _ => le_of_eq ?_).trans_eq
          (by rw [(S i).sum,one_mul])
      ring
    · rw [integral_finsetSum _ fun j _ => hi j]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,integral_child (hm _)]
  obtain ⟨W,hW,hp⟩ := law.persist
  refine ⟨exp (2*W)^2*g 0,hp 0 _ fun y hy => ?_⟩
  unfold g
  rw [← integral_const_mul]
  refine integral_mono (best_memLp S y).integrable_sq ((best_memLp S 0).integrable_sq.const_mul _)
    fun w => ?_
  dsimp only
  rw [← mul_pow]
  refine pow_le_pow_left₀ (best_nonneg S y w) ((best_scale S 0 y w).trans ?_) 2
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (best_nonneg S 0 w)
  rw [sub_zero,abs_of_nonneg hy.1]
  linarith [hy.2]

private theorem contraction {n : ℕ} {V e : ℝ → ℝ} {a u : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hc : ∑ j, a j < 1) (hn : ∀ x, 0 ≤ V x) (hM : ∃ M : ℝ, ∀ᶠ x in atTop, V x ≤ M)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ x, V x ≤ (∑ j, a j*V (x+u j)) + e x) :
    Tendsto V atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hM
  have hu := isBoundedUnder_of_eventually_le hM
  have hl := (isBoundedUnder_of_eventually_ge (f:=atTop)
    (Eventually.of_forall hn)).isCoboundedUnder_le
  let L := limsup V atTop
  let s := ∑ j, a j
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => ha j
  have hL : L ≤ 0 := by
    by_contra! hL
    let δ := (1-s)*L/4
    have hd : 0 < δ := div_pos (mul_pos (sub_pos.mpr hc) hL) (by norm_num)
    have hhi := eventually_lt_of_limsup_lt (show L < L+δ by linarith) hu
    have hlo := frequently_lt_of_lt_limsup hl (show L-δ < L by linarith)
    apply hlo
    have hall : ∀ᶠ x in atTop, ∀ j, V (x+u j) < L+δ := eventually_all.mpr fun j =>
      (tendsto_atTop_add_const_right atTop (u j) tendsto_id).eventually hhi
    filter_upwards [he.eventually_lt_const hd,hall] with x hx h₁
    have hδ : 4*δ = (1-s)*L := by unfold δ;ring
    have h₃ : ∑ j, a j*V (x+u j) ≤ s*(L+δ) := by
      unfold s
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h₁ j).le (ha j)
    exact not_lt.mpr (by linarith only [h x,hδ,hx,h₃,mul_lt_mul_of_pos_right hc hd,hd])
  exact tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun x => h.trans_le (hn x),
    fun _ h => eventually_lt_of_limsup_lt (hL.trans_lt h) hu⟩

/-- Rescaled copies of the noise on separate intervals are independent. -/
theorem zoom_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ}
    (hx : GaussianClock μ X A) {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IndepFun (fun ω => zoom 1 a b (fun t => X t ω)) (fun ω => zoom 1 c d (fun t => X t ω)) μ := by
  let U := fun s => X (atTime a b s) - X a
  let V := fun s => X (atTime c d s) - X c
  have hg : IsGaussianProcess (Sum.elim U V) μ := by
    apply hx.gaussian.of_isGaussianProcess
    intro i
    obtain ⟨u,v,h⟩ : ∃ u v, Sum.elim U V i = X v - X u := by
      cases i with
      | inl s => exact ⟨a,atTime a b s,rfl⟩
      | inr t => exact ⟨c,atTime c d t,rfl⟩
    rw [h]
    exact ⟨{u,v},
      { toFun x := x ⟨v,by simp⟩ - x ⟨u,by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp⟩
  have hi := hg.indepFun_of_covariance_eq_zero
    (fun s => ((hx.measurable _).sub (hx.measurable _)).aemeasurable)
    (fun t => ((hx.measurable _).sub (hx.measurable _)).aemeasurable) (fun s t => by
      have h₁ := ((atTime_mem hab s).2).trans hbc
      have h₂ := (atTime_mem hcd t).1
      unfold U V
      rw [hx.increment_cov,min_eq_left (h₁.trans h₂),min_eq_left h₁,
        min_eq_left ((hab.trans hbc).trans h₂),min_eq_left (hab.trans hbc)]
      ring)
  have hm (z : ℝ) : Measurable (fun w : ℝ → ℝ => fun t => z * w t) :=
    Measurable.of_eval fun t => measurable_const.mul (measurable_pi_apply t)
  exact hi.comp (hm (√(1*(b-a)))⁻¹) (hm (√(1*(d-c)))⁻¹)

theorem child_indep (Q : Pattern) {j j' : Fin Q.k} (h : j ≠ j') :
    IndepFun (child Q j) (child Q j') pathLaw := by
  have aux {j j' : Fin Q.k} (h : j < j') : IndepFun (child Q j) (child Q j') pathLaw :=
    zoom_indep path_clock (Q.cut_lt j).le (Q.cut_mono (by exact h)) (Q.cut_lt j').le
  rcases lt_or_gt_of_ne h with h | h
  · exact aux h
  · exact (aux h).symm

theorem self_average [Nonempty ι] (S : ι → Pattern) {P : ℝ → ℝ}
    (hP : ∀ a ∈ AddSubgroup.closure (logSteps S), Function.Periodic P a)
    (hr : Tendsto (fun x => risk S x-P x) atTop (𝓝 0)) :
    Tendsto (fun x => ∫ w, |best S x w-P x| ∂pathLaw) atTop (𝓝 0) := by
  have i := Classical.arbitrary ι
  let Q := S i
  let q := fun x => ∑ j, Q.p j * risk S (x+log (Q.p j))
  have hm (y) := best_memLp S y
  have hV (x) : variance (best S x) pathLaw = (∫ w, best S x w^2 ∂pathLaw) - risk S x^2 :=
    variance_eq_sub (hm x)
  have forced (x : ℝ) : variance (best S x) pathLaw ≤
      (∑ j, Q.p j^2 * variance (best S (x+log (Q.p j))) pathLaw) + (q x^2 - risk S x^2) := by
    let Y := fun (j : Fin Q.k) w => Q.p j * best S (x+log (Q.p j)) (child Q j w)
    have hY (j) : MemLp (Y j) 2 pathLaw := (child_memLp S Q j _).const_mul _
    have hsum : MemLp (∑ j, Y j) 2 pathLaw := memLp_finsetSum' _ fun j _ => hY j
    have h1 : variance (∑ j, Y j) pathLaw =
        ∑ j, Q.p j^2 * variance (best S (x+log (Q.p j))) pathLaw := by
      rw [IndepFun.variance_sum (fun j _ => hY j) fun j _ j' _ h => ?_]
      · refine Finset.sum_congr rfl fun j _ => ?_
        unfold Y
        rw [variance_const_mul]
        congr 1
        rw [variance_eq_sub (child_memLp S Q j _),variance_eq_sub (hm _)]
        simp only [Pi.pow_apply]
        rw [integral_child ((best_measurable S _).pow_const 2),integral_child (best_measurable S _)]
      · exact (child_indep Q h).comp ((best_measurable S _).const_mul _)
          ((best_measurable S _).const_mul _)
    have h2 : (∫ w, (∑ j, Y j) w ∂pathLaw) = q x := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun j _ => (hY j).integrable one_le_two]
      exact Finset.sum_congr rfl fun j _ => by
        unfold Y
        rw [integral_const_mul,integral_child (best_measurable S _)]; rfl
    have h3 : (∫ w, best S x w^2 ∂pathLaw) ≤ ∫ w, (∑ j, Y j) w^2 ∂pathLaw :=
      integral_mono (hm x).integrable_sq hsum.integrable_sq fun w =>
        pow_le_pow_left₀ (best_nonneg S x w)
          ((best_cut i x w).trans_eq (Finset.sum_apply w Finset.univ Y).symm) 2
    have h4 := variance_eq_sub hsum
    simp only [Pi.pow_apply] at h4
    rw [hV,← h1,h4,h2]
    linarith
  obtain ⟨M,hM⟩ := second_bounded S
  have hshift (j : Fin Q.k) : Tendsto (fun x => risk S (x+log (Q.p j))-risk S x) atTop (𝓝 0) := by
    have hmem : log (Q.p j) ∈ AddSubgroup.closure (logSteps S) := by
      simpa using (AddSubgroup.closure (logSteps S)).neg_mem
        (AddSubgroup.subset_closure ⟨i,j,rfl⟩)
    have h := (hr.comp (tendsto_atTop_add_const_right atTop (log (Q.p j)) tendsto_id)).sub hr
    simpa only [Function.comp_apply,id_eq,(hP _ hmem) _,sub_sub_sub_cancel_right,sub_zero] using h
  have hq : Tendsto (fun x => q x-risk S x) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun j _ => (hshift j).const_mul (Q.p j)
    simp only [mul_zero,Finset.sum_const_zero] at h
    refine h.congr fun x => ?_
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Q.sum,one_mul,q]
  have hb : IsBoundedUnder (· ≤ ·) atTop ((fun y => ‖y‖) ∘ risk S) := by
    apply isBoundedUnder_of_eventually_le (a:=√M)
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Function.comp_apply,Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (sub_nonneg.mp ((variance_nonneg _ pathLaw).trans_eq (hV x))).trans (hM x hx)
  have he : Tendsto (fun x => q x^2-risk S x^2) atTop (𝓝 0) := by
    have h := (hq.pow 2).add ((hq.zero_mul_isBoundedUnder_le hb).const_mul 2)
    norm_num at h
    exact h.congr fun x => by ring
  have hcon : ∑ j, Q.p j^2 < 1 := by
    rw [← Q.sum]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0,Q.kpos⟩,Finset.mem_univ _⟩ fun j _ => ?_
    rw [sq]
    exact mul_lt_of_lt_one_left (Q.pos j) (Q.p_lt j)
  have hv : Tendsto (fun x => variance (best S x) pathLaw) atTop (𝓝 0) := by
    refine contraction (fun j => sq_nonneg (Q.p j)) hcon (fun _ => variance_nonneg _ _) ⟨M,?_⟩ he forced
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [hV]
    exact (sub_le_self _ (sq_nonneg _)).trans (hM x hx)
  have hv' := hv.sqrt.add hr.abs
  rw [Real.sqrt_zero,abs_zero,add_zero] at hv'
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun x => ?_) hv'
  have hi (c : ℝ) : Integrable (fun w => |best S x w-c|) pathLaw :=
    ((best_int S x).sub (integrable_const c)).abs
  have h1 := integral_mono (hi (P x)) ((hi (risk S x)).add (integrable_const |risk S x-P x|))
    fun w => abs_sub_le (best S x w) (risk S x) (P x)
  rw [integral_add' (hi _) (integrable_const _),integral_const,probReal_univ,one_smul] at h1
  refine h1.trans (add_le_add (Real.le_sqrt_of_sq_le ?_) le_rfl)
  let Z := fun w => |best S x w-risk S x|
  have hz : MemLp Z 2 pathLaw := ((hm x).sub (memLp_const _)).abs
  have h := variance_nonneg Z pathLaw
  rw [variance_eq_sub hz] at h
  rw [variance_eq_integral (hm x).aemeasurable]
  simpa only [Pi.pow_apply,Z,sq_abs,risk] using sub_nonneg.mp h

variable {P : ℝ → ℝ}

/-- What the limit needs to know about the profile. -/
structure Profile (S : ι → Pattern) (P : ℝ → ℝ) : Prop where
  cont : Continuous P
  periods : ∀ a ∈ AddSubgroup.closure (logSteps S), Function.Periodic P a
  limit : Tendsto (fun x => ∫ w, |best S x w-P x| ∂pathLaw) atTop (𝓝 0)

variable [Nonempty ι]

theorem exists_profile (S : ι → Pattern) : ∃ P, Profile S P ∧
    (Dense (AddSubgroup.closure (logSteps S) : Set ℝ) → ∃ L, 0 ≤ L ∧ P = fun _ => L) := by
  obtain ⟨P,hc,hp,ht,hd⟩ := risk_profile S
  exact ⟨P,⟨hc,hp,self_average S hp ht⟩,hd⟩

omit [Finite ι] in
theorem Profile.period (h : Profile S P) : ∃ s, 0 < s ∧ Function.Periodic P s := by
  have i := Classical.arbitrary ι
  exact ⟨_,neg_pos.mpr (log_neg ((S i).pos ⟨0,(S i).kpos⟩) ((S i).p_lt _)),
    h.periods _ (AddSubgroup.subset_closure ⟨i,⟨0,(S i).kpos⟩,rfl⟩)⟩

omit [Finite ι] in
theorem Profile.bound (h : Profile S P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |P x| ≤ C := by
  obtain ⟨s,hs,hp⟩ := h.period
  obtain ⟨C,hC⟩ := (hp.isBounded_of_continuous hs.ne' h.cont).exists_norm_le
  exact ⟨C,(norm_nonneg _).trans (hC _ (mem_range_self 0)),fun x => hC _ (mem_range_self x)⟩

end OracleCount.Patterns
