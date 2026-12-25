module
public import OneCut.Chi
public import Patterns.Field
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # The noise of a cut along a Brownian path

`noise Q w` is what a cut of the unit interval by the pattern Q adds to the noise: the sum of the
squared normalized increments over the pieces minus the squared increment over the interval.

* `path_split`: it is independent of the shapes of the path inside the pieces, and these are
  independent of each other.
* `path_noise`: it has the law that `Noise` describes, with k - 1 degrees of freedom. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk

variable {Q : Pattern}

/-- The path without its linear part. -/
def shape0 (w : ℝ → ℝ) (t : ℝ) : ℝ := w t-w 0-whiteEnd t*(w 1-w 0)

/-- The normalized increment over piece j. -/
def val (Q : Pattern) (j : Fin Q.k) (w : ℝ → ℝ) : ℝ := child Q j w 1

/-- The noise that the cut adds. -/
def noise (Q : Pattern) (w : ℝ → ℝ) : ℝ := (∑ j, val Q j w^2)-(w 1-w 0)^2

theorem end_one : whiteEnd 1 = 1 := whiteEnd_eq ⟨zero_le_one,le_rfl⟩
theorem end_zero : whiteEnd 0 = 0 := whiteEnd_eq ⟨le_rfl,zero_le_one⟩

theorem cut_diff (Q : Pattern) (j : Fin Q.k) : Q.cut (j+1)-Q.cut j = Q.p j := by
  rw [Q.cut_succ]; ring

theorem child_eq (j : Fin Q.k) (w : ℝ → ℝ) (t : ℝ) :
    child Q j w t = (√(Q.p j))⁻¹*(w (Q.cut j+Q.p j*whiteEnd t)-w (Q.cut j)) := by
  rw [child,zoom,atTime,cut_diff,one_mul]

theorem child_zero (j : Fin Q.k) (w : ℝ → ℝ) : child Q j w 0 = 0 := by
  rw [child_eq,end_zero,mul_zero,add_zero,sub_self,mul_zero]

theorem val_eq (j : Fin Q.k) (w : ℝ → ℝ) :
    val Q j w = (√(Q.p j))⁻¹*(w (Q.cut (j+1))-w (Q.cut j)) := by
  rw [val,child_eq,end_one,mul_one,← Q.cut_succ]

theorem cut_sum (Q : Pattern) (F : ℕ → ℝ) : ∑ j : Fin Q.k, (F (j+1)-F j) = F Q.k-F 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1)-F i),Finset.sum_range_sub]

theorem sum_val (Q : Pattern) (w : ℝ → ℝ) : ∑ j, √(Q.p j)*val Q j w = w 1-w 0 := by
  have e (j : Fin Q.k) : √(Q.p j)*val Q j w = w (Q.cut (j+1))-w (Q.cut j) := by
    rw [val_eq,← mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr (Q.pos j)).ne',one_mul]
  simp only [e]
  rw [cut_sum Q fun i => w (Q.cut i),Q.cut_top,Q.cut_zero]

/-- The increment over piece j without the linear part. -/
def resid (Q : Pattern) (j : Fin Q.k) (w : ℝ → ℝ) : ℝ := val Q j w-√(Q.p j)*(w 1-w 0)

theorem noise_resid (Q : Pattern) (w : ℝ → ℝ) : noise Q w = ∑ j, resid Q j w^2 := by
  have e (j : Fin Q.k) : resid Q j w^2 =
      val Q j w^2-2*(w 1-w 0)*(√(Q.p j)*val Q j w)+(w 1-w 0)^2*Q.p j := by
    rw [resid]; linear_combination (w 1-w 0)^2*sq_sqrt (Q.pos j).le
  simp only [e]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_val,
    Q.sum,noise]
  ring

/-- A function of the path that does not see the linear part. -/
def Inv {α : Type*} (F : (ℝ → ℝ) → α) : Prop := ∀ w, F (shape0 w) = F w

theorem shape0_one (w : ℝ → ℝ) : shape0 w 1 = 0 := by rw [shape0,end_one]; ring
theorem shape0_zero (w : ℝ → ℝ) : shape0 w 0 = 0 := by rw [shape0,end_zero]; ring

theorem cut_mem (Q : Pattern) (j : Fin Q.k) (t : ℝ) : Q.cut j+Q.p j*whiteEnd t ∈ Icc (0:ℝ) 1 := by
  have h := whiteEnd_mem t
  have h1 := Q.cut_nonneg j
  have h2 := Q.cut_le j.isLt
  rw [Nat.succ_eq_add_one,Q.cut_succ] at h2
  have h3 := Q.pos j
  constructor <;> nlinarith [h.1,h.2]

theorem child_shape (j : Fin Q.k) (w : ℝ → ℝ) (t : ℝ) :
    child Q j (shape0 w) t = child Q j w t-√(Q.p j)*whiteEnd t*(w 1-w 0) := by
  have hj : Q.cut j ∈ Icc (0:ℝ) 1 := ⟨Q.cut_nonneg j,Q.cut_le j.isLt.le⟩
  have hs := (sqrt_pos.mpr (Q.pos j)).ne'
  rw [child_eq,child_eq,shape0,shape0,whiteEnd_eq (cut_mem Q j t),whiteEnd_eq hj]
  field_simp
  linear_combination (whiteEnd t*(w 1-w 0))*sq_sqrt (Q.pos j).le

theorem shape_child (j : Fin Q.k) (w : ℝ → ℝ) :
    shape0 (child Q j (shape0 w)) = shape0 (child Q j w) := by
  funext t
  rw [shape0,shape0,child_shape,child_shape,child_shape,end_one,end_zero]
  ring

theorem Inv.child {α : Type*} {F : (ℝ → ℝ) → α} (h : Inv F) (j : Fin Q.k) :
    Inv fun w => F (child Q j w) := fun w => by
  change F (Patterns.child Q j (shape0 w)) = F (Patterns.child Q j w)
  rw [← h (Patterns.child Q j (shape0 w)),shape_child,h]

theorem noise_inv (Q : Pattern) : Inv (noise Q) := fun w => by
  rw [noise_resid,noise_resid]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [resid,resid,val,child_shape,shape0_one,shape0_zero,end_one,val]
  ring

theorem child_meas (j : Fin Q.k) : Measurable (child Q j) := (child_law Q j).measurable
theorem val_meas (j : Fin Q.k) : Measurable (val Q j) :=
  (measurable_pi_apply 1).comp (child_meas j)
theorem noise_meas (Q : Pattern) : Measurable (noise Q) := by
  have := fun j => val_meas (Q := Q) j
  unfold noise; fun_prop
theorem shape0_meas : Measurable shape0 := by
  refine Measurable.of_eval fun t => ?_
  unfold shape0; fun_prop

/-- Every quantity here is a combination of increments of the path. -/
structure Lin (F : (ℝ → ℝ) → ℝ) : Prop where
  form : ∃ (I : Finset ℝ) (L : (I → ℝ) →ₗ[ℝ] ℝ), ∀ w, F w = L fun i => w i

theorem lin_diff (a b : ℝ) : Lin fun w => w b-w a :=
  ⟨{a,b},{ toFun u := u ⟨b,by simp⟩-u ⟨a,by simp⟩
           map_add' u v := by simp only [Pi.add_apply]; ring
           map_smul' c u := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
    fun _ => rfl⟩

theorem lin_two (a b c d r s : ℝ) : Lin fun w => r*(w b-w a)-s*(w d-w c) :=
  ⟨{a,b,c,d},{ toFun u := r*(u ⟨b,by simp⟩-u ⟨a,by simp⟩)-s*(u ⟨d,by simp⟩-u ⟨c,by simp⟩)
               map_add' u v := by simp only [Pi.add_apply]; ring
               map_smul' c u := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
    fun _ => rfl⟩

theorem gauss_of_lin {T : Type*} {F : T → (ℝ → ℝ) → ℝ} (h : ∀ t, Lin (F t)) :
    IsGaussianProcess F pathLaw := by
  refine path_clock.gaussian.of_isGaussianProcess fun t => ?_
  obtain ⟨I,L,hL⟩ := (h t).form
  exact ⟨I,L.toContinuousLinearMap,fun w => hL w⟩

theorem inc_mem (a b : ℝ) : MemLp (fun w : ℝ → ℝ => w b-w a) 2 pathLaw :=
  (path_clock.gaussian.hasGaussianLaw_eval b).memLp_two.sub
    (path_clock.gaussian.hasGaussianLaw_eval a).memLp_two

theorem inc_cov (a b c d : ℝ) : cov[fun w : ℝ → ℝ => w b-w a,fun w => w d-w c; pathLaw] =
    whiteEnd (min b d)-whiteEnd (min b c)-whiteEnd (min a d)+whiteEnd (min a c) :=
  path_clock.increment_cov a b c d

theorem shape_form (j : Fin Q.k) (t : ℝ) (w : ℝ → ℝ) : shape0 (child Q j w) t =
    (√(Q.p j))⁻¹*(w (Q.cut j+Q.p j*whiteEnd t)-w (Q.cut j))-
      whiteEnd t*(√(Q.p j))⁻¹*(w (Q.cut (j+1))-w (Q.cut j)) := by
  rw [shape0,child_zero,child_eq,show child Q j w 1 = val Q j w from rfl,val_eq]; ring

theorem inc_disj {a b c d : ℝ} (_ : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    cov[fun w : ℝ → ℝ => w b-w a,fun w => w d-w c; pathLaw] = 0 := by
  rw [inc_cov,min_eq_left (hbc.trans hcd),min_eq_left hbc,min_eq_left (hab.trans (hbc.trans hcd)),
    min_eq_left (hab.trans hbc)]
  ring

theorem inc_disj' {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    cov[fun w : ℝ → ℝ => w d-w c,fun w => w b-w a; pathLaw] = 0 := by
  rw [covariance_comm]; exact inc_disj ha hab hbc hcd

theorem inc_sub {a m b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (ham : a ≤ m) (hmb : m ≤ b) (hb : b ≤ 1) :
    cov[fun w : ℝ → ℝ => w b-w c,fun w => w m-w a; pathLaw] = m-a := by
  rw [inc_cov,min_eq_right hmb,min_eq_right (ham.trans hmb),min_eq_left (hca.trans ham),
    min_eq_left hca,whiteEnd_eq ⟨by linarith,by linarith⟩,whiteEnd_eq ⟨by linarith,by linarith⟩]
  ring

theorem cut_order {i j : Fin Q.k} (h : i ≠ j) :
    Q.cut (i+1) ≤ Q.cut j ∨ Q.cut (j+1) ≤ Q.cut i := by
  rcases lt_or_gt_of_ne h with h|h
  · exact .inl (Q.cut_mono h)
  · exact .inr (Q.cut_mono h)

/-- Covariance of increments inside two different pieces. -/
theorem piece_disj {i j : Fin Q.k} (h : i ≠ j) {b d : ℝ} (hb : b ∈ Icc (Q.cut i) (Q.cut (i+1)))
    (hd : d ∈ Icc (Q.cut j) (Q.cut (j+1))) :
    cov[fun w : ℝ → ℝ => w b-w (Q.cut i),fun w => w d-w (Q.cut j); pathLaw] = 0 := by
  rcases cut_order h with h|h
  · exact inc_disj (Q.cut_nonneg i) hb.1 (hb.2.trans h) hd.1
  · exact inc_disj' (Q.cut_nonneg j) hd.1 (hd.2.trans h) hb.1

theorem inner_mem (j : Fin Q.k) (t : ℝ) :
    Q.cut j+Q.p j*whiteEnd t ∈ Icc (Q.cut j) (Q.cut (j+1)) := by
  have h := whiteEnd_mem t
  have h3 := Q.pos j
  rw [Q.cut_succ]
  constructor <;> nlinarith [h.1,h.2]

theorem top_mem (j : Fin Q.k) : Q.cut (j+1) ∈ Icc (Q.cut j) (Q.cut (j+1)) :=
  ⟨(Q.cut_lt j).le,le_rfl⟩

/-- Covariance with a combination of two increments. -/
theorem cov_two {F : (ℝ → ℝ) → ℝ} (hF : MemLp F 2 pathLaw) (a b c d r s : ℝ) :
    cov[F,fun w : ℝ → ℝ => r*(w b-w a)-s*(w d-w c); pathLaw] =
      r*cov[F,fun w => w b-w a; pathLaw]-s*cov[F,fun w => w d-w c; pathLaw] := by
  rw [covariance_fun_sub_right hF ((inc_mem a b).const_mul r) ((inc_mem c d).const_mul s),
    covariance_const_mul_right,covariance_const_mul_right]

/-- The end values of the pieces, and the shape inside each piece. -/
def parts (Q : Pattern) : (o : Option (Fin Q.k)) → (o.elim (Fin Q.k) fun _ => ℝ) → (ℝ → ℝ) → ℝ
  | none => fun i w => val Q i w
  | some j => fun t w => shape0 (child Q j w) t

theorem val_shape (i j : Fin Q.k) (t : ℝ) :
    cov[val Q i,fun w => shape0 (child Q j w) t; pathLaw] = 0 := by
  have e : val Q i = fun w => (√(Q.p i))⁻¹*(w (Q.cut (i+1))-w (Q.cut i)) := funext (val_eq i)
  simp only [shape_form]
  rw [e,covariance_const_mul_left,cov_two (inc_mem _ _)]
  by_cases h : i = j
  · subst h
    have hm := inner_mem i t
    have h1 : Q.cut (i+1) ≤ 1 := Q.cut_le i.isLt
    rw [inc_sub (Q.cut_nonneg i) le_rfl hm.1 hm.2 h1,
      inc_sub (Q.cut_nonneg i) le_rfl (Q.cut_lt i).le le_rfl h1,cut_diff]
    ring
  · rw [piece_disj h (top_mem i) (inner_mem j t),piece_disj h (top_mem i) (top_mem j)]; ring

theorem shape_shape {i j : Fin Q.k} (h : i ≠ j) (s t : ℝ) :
    cov[fun w => shape0 (child Q i w) s,fun w => shape0 (child Q j w) t; pathLaw] = 0 := by
  simp only [shape_form]
  have m : MemLp (fun w : ℝ → ℝ => (√(Q.p i))⁻¹*(w (Q.cut i+Q.p i*whiteEnd s)-w (Q.cut i))-
      whiteEnd s*(√(Q.p i))⁻¹*(w (Q.cut (i+1))-w (Q.cut i))) 2 pathLaw :=
    ((inc_mem _ _).const_mul _).sub ((inc_mem _ _).const_mul _)
  have z {d : ℝ} (hd : d ∈ Icc (Q.cut j) (Q.cut (j+1))) :
      cov[fun w : ℝ → ℝ => (√(Q.p i))⁻¹*(w (Q.cut i+Q.p i*whiteEnd s)-w (Q.cut i))-
        whiteEnd s*(√(Q.p i))⁻¹*(w (Q.cut (i+1))-w (Q.cut i)),
        fun w => w d-w (Q.cut j); pathLaw] = 0 := by
    rw [covariance_comm,cov_two (inc_mem _ _),piece_disj h.symm hd (inner_mem i s),
      piece_disj h.symm hd (top_mem i)]
    ring
  rw [cov_two m,z (inner_mem j t),z (top_mem j)]; ring

theorem val_lin (j : Fin Q.k) : Lin (val Q j) := by
  have := lin_two (Q.cut j) (Q.cut (j+1)) 0 0 (√(Q.p j))⁻¹ 0
  simpa only [zero_mul,sub_zero,← val_eq] using this

theorem shape_lin (j : Fin Q.k) (t : ℝ) : Lin fun w => shape0 (child Q j w) t := by
  simp only [shape_form]
  exact lin_two _ _ _ _ _ _

/-- **A cut separates the path.** -/
theorem path_split (Q : Pattern) : iIndepFun (fun o w s => parts Q o s w) pathLaw := by
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := parts Q)
    (gauss_of_lin ?_) ?_ ?_
  · rintro ⟨o,s⟩
    cases o with
    | none => exact val_lin s
    | some j => exact shape_lin j s
  · intro o s
    cases o with
    | none => exact (val_meas s).aemeasurable
    | some j => exact ((measurable_pi_apply s).comp (shape0_meas.comp (child_meas j))).aemeasurable
  · intro o o' h s t
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl h
      | some j => exact val_shape s j t
    | some i =>
      cases o' with
      | none => rw [covariance_comm]; exact val_shape t i s
      | some j => exact shape_shape (fun e => h (congrArg some e)) s t

theorem inc_law {a b : ℝ} : pathLaw.map (fun w : ℝ → ℝ => w b-w a) =
    gaussianReal 0 (cov[fun w : ℝ → ℝ => w b-w a,fun w => w b-w a; pathLaw]).toNNReal := by
  have h := (gauss_of_lin fun _ : Unit => lin_diff a b).hasGaussianLaw_eval ()
  rw [h.map_eq_gaussianReal,covariance_self (by fun_prop)]
  congr 1
  exact path_clock.increment_mean a b

theorem end_law : pathLaw.map (fun w : ℝ → ℝ => w 1-w 0) = gaussianReal 0 1 := by
  rw [inc_law,inc_sub le_rfl le_rfl zero_le_one le_rfl le_rfl]; norm_num

theorem val_law (j : Fin Q.k) : pathLaw.map (val Q j) = gaussianReal 0 1 := by
  have e : val Q j = (fun w : ℝ → ℝ => w 1-w 0) ∘ child Q j := by
    funext w; simp [val,child_zero]
  rw [e,← Measure.map_map (by fun_prop) (child_meas j),(child_law Q j).map_eq,end_law]

theorem val_indep (Q : Pattern) : iIndepFun (val Q) pathLaw := by
  have h : iIndepFun (fun (j : Fin Q.k) w (_ : Unit) => val Q j w) pathLaw := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := fun j (_ : Unit) => val Q j)
      (gauss_of_lin fun p => val_lin p.1) (fun j _ => (val_meas j).aemeasurable) fun i j h _ _ => ?_
    rw [show val Q i = fun w => (√(Q.p i))⁻¹*(w (Q.cut (i+1))-w (Q.cut i)) from funext (val_eq i),
      show val Q j = fun w => (√(Q.p j))⁻¹*(w (Q.cut (j+1))-w (Q.cut j)) from funext (val_eq j),
      covariance_const_mul_left,covariance_const_mul_right,piece_disj h (top_mem i) (top_mem j)]
    ring
  exact h.comp (fun _ u => u ()) fun _ => measurable_pi_apply ()

theorem resid_indep (Q : Pattern) :
    IndepFun (fun w j => resid Q j w) (fun w : ℝ → ℝ => w 1-w 0) pathLaw := by
  have e (j : Fin Q.k) : resid Q j = fun w =>
      (√(Q.p j))⁻¹*(w (Q.cut (j+1))-w (Q.cut j))-√(Q.p j)*(w 1-w 0) := by
    funext w; rw [resid,val_eq]
  have hm (j : Fin Q.k) : Measurable (resid Q j) := by rw [e]; fun_prop
  have h := IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun j : Fin Q.k => resid Q j)
    (Y := fun (_ : Unit) (w : ℝ → ℝ) => w 1-w 0) (P := pathLaw) (gauss_of_lin ?_)
    (fun j => (hm j).aemeasurable) (fun _ => by fun_prop) fun j _ => ?_
  · exact h.comp measurable_id (measurable_pi_apply ())
  · rintro (j|_)
    · change Lin (resid Q j); rw [e]; exact lin_two _ _ _ _ _ _
    · exact lin_diff 0 1
  · rw [covariance_comm,e,cov_two (inc_mem _ _),
      inc_sub le_rfl (Q.cut_nonneg j) (Q.cut_lt j).le (Q.cut_le j.isLt) le_rfl,
      inc_sub le_rfl le_rfl zero_le_one le_rfl le_rfl,cut_diff,sub_zero,mul_one]
    have hs := (sqrt_pos.mpr (Q.pos j)).ne'
    field_simp
    rw [sq_sqrt (Q.pos j).le]; ring

theorem noise_indep (Q : Pattern) : IndepFun (noise Q) (fun w : ℝ → ℝ => w 1-w 0) pathLaw := by
  have h := (resid_indep Q).comp (φ := fun u : Fin Q.k → ℝ => ∑ j, u j^2) (ψ := id)
    (by fun_prop) measurable_id
  have e : noise Q = (fun u : Fin Q.k → ℝ => ∑ j, u j^2) ∘ fun w j => resid Q j w :=
    funext (noise_resid Q)
  rw [e]; exact h

theorem sq_lmgf {F : (ℝ → ℝ) → ℝ} (hF : Measurable F) (hl : pathLaw.map F = gaussianReal 0 1)
    {t : ℝ} (ht : t < 1/2) : ∫⁻ w, ENNReal.ofReal (exp (t*F w^2)) ∂pathLaw =
      ENNReal.ofReal (exp (-(1/2)*log (1-2*t))) := by
  rw [← lintegral_map (f := fun x => ENNReal.ofReal (exp (t*x^2))) (by fun_prop) hF,hl,
    ← ofReal_integral_eq_lintegral_ofReal (sq_mgf ht).1
      (Eventually.of_forall fun _ => (exp_pos _).le),(sq_mgf ht).2]

/-- **The law of the noise of a cut.** -/
theorem path_noise (Q : Pattern) : Noise pathLaw (noise Q) ((Q.k-1 : ℕ):ℝ) := by
  have hk := Q.two
  refine Noise.of_mgf (Nat.cast_pos.mpr (by omega)) (noise_meas Q) fun t ht => ?_
  set A := exp (-(1/2)*log (1-2*t)) with hA
  have l1 : ∫⁻ w, ENNReal.ofReal (exp (t*∑ j, val Q j w^2)) ∂pathLaw = ENNReal.ofReal A^Q.k := by
    have e (w : ℝ → ℝ) : ENNReal.ofReal (exp (t*∑ j, val Q j w^2)) =
        ∏ j, ENNReal.ofReal (exp (t*val Q j w^2)) := by
      rw [Finset.mul_sum,exp_sum,ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    simp only [e]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun j w => ENNReal.ofReal (exp (t*val Q j w^2)))
      ((val_indep Q).comp (fun _ x => ENNReal.ofReal (exp (t*x^2))) fun _ => by fun_prop)
      fun j => by have := val_meas (Q := Q) j; fun_prop]
    simp only [sq_lmgf (val_meas _) (val_law _) ht,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,hA]
  have l2 : ∫⁻ w, ENNReal.ofReal (exp (t*∑ j, val Q j w^2)) ∂pathLaw =
      (∫⁻ w, ENNReal.ofReal (exp (t*noise Q w)) ∂pathLaw)*ENNReal.ofReal A := by
    have e (w : ℝ → ℝ) : ENNReal.ofReal (exp (t*∑ j, val Q j w^2)) =
        ENNReal.ofReal (exp (t*noise Q w))*ENNReal.ofReal (exp (t*(w 1-w 0)^2)) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,noise]; ring_nf
    simp only [e]
    have hi : IndepFun (fun w => ENNReal.ofReal (exp (t*noise Q w)))
        (fun w : ℝ → ℝ => ENNReal.ofReal (exp (t*(w 1-w 0)^2))) pathLaw :=
      (noise_indep Q).comp (φ := fun x => ENNReal.ofReal (exp (t*x)))
        (ψ := fun x => ENNReal.ofReal (exp (t*x^2))) (by fun_prop) (by fun_prop)
    have hm := noise_meas Q
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (by fun_prop) (by fun_prop) hi,
      sq_lmgf (F := fun w => w 1-w 0) (by fun_prop) end_law ht]
  have hA0 : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have l3 : ∫⁻ w, ENNReal.ofReal (exp (t*noise Q w)) ∂pathLaw = ENNReal.ofReal (A^(Q.k-1)) := by
    rw [ENNReal.ofReal_pow (exp_pos _).le]
    refine (ENNReal.mul_left_inj hA0 ENNReal.ofReal_ne_top).mp ?_
    rw [← l2,l1,← pow_succ,Nat.sub_add_cancel (by omega)]
  have hm := noise_meas Q
  have hi : Integrable (fun w => exp (t*noise Q w)) pathLaw :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (Eventually.of_forall fun _ => (exp_pos _).le)).mp (by rw [l3]; exact ENNReal.ofReal_ne_top)
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le)
    hi.aestronglyMeasurable,l3,ENNReal.toReal_ofReal (by positivity),hA,← exp_natCast_mul]
  congr 1; ring

theorem noise_vals (Q : Pattern) (w : ℝ → ℝ) :
    noise Q w = (∑ j, val Q j w^2)-(∑ j, √(Q.p j)*val Q j w)^2 := by rw [sum_val,noise]

/-- Means of products over a cut factor. -/
theorem split_lint {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {f : Fin Q.k → (ℝ → ℝ) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hi : ∀ j, Inv (f j)) :
    ∫⁻ w, φ (noise Q w)*∏ j, f j (child Q j w) ∂pathLaw =
      (∫⁻ w, φ (noise Q w) ∂pathLaw)*∏ j, ∫⁻ w, f j w ∂pathLaw := by
  let F : (o : Option (Fin Q.k)) → ((o.elim (Fin Q.k) fun _ => ℝ) → ℝ) → ℝ≥0∞ := fun o =>
    match o with
    | none => fun u : Fin Q.k → ℝ => φ ((∑ j, u j^2)-(∑ j, √(Q.p j)*u j)^2)
    | some j => fun u : ℝ → ℝ => f j u
  have hF (o) : Measurable (F o) := by
    cases o with
    | none => exact hφ.comp (by fun_prop)
    | some j => exact hf j
  let Y := fun o w => F o fun s => parts Q o s w
  have hY : iIndepFun Y pathLaw := (path_split Q).comp F hF
  have y0 : Y none = fun w => φ (noise Q w) := by
    funext w; rw [noise_vals]; rfl
  have y1 (j : Fin Q.k) : Y (some j) = fun w => f j (child Q j w) := funext fun w => hi j _
  have hm (o) : Measurable (Y o) := by
    cases o with
    | none => rw [y0]; exact hφ.comp (noise_meas Q)
    | some j => rw [y1]; exact (hf j).comp (child_meas j)
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Y hY hm
  simp only [Fintype.prod_option,y0,y1] at h
  rw [h]
  congr 1
  exact Finset.prod_congr rfl fun j _ => (child_law Q j).lintegral_comp (hf j)

end OracleCount.OneCut
