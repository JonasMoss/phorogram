module
public import OneCut.Fit
public import OneCut.Lower
public import Patterns.Empirical
import Mathlib.Tactic

/-! # From samples to white noise and back

`Moves P a P' a' e`: every rule for the model (P,a), whose options are trees, gives a rule for the
model (P',a') with the same information, and the root of its mean cost grows by at most √e.

* `sample_white`, `white_sample`: between n samples from f and white noise with the clock of f, by
  the coupling of the empirical process with a Brownian bridge.
* `noise_move`: between two signals with two noises on one space. The new trees have narrow bins. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk SharpRisk GeneralPilot Information AlmostSure

variable {Q : Pattern} {f g F v : ℝ → ℝ} {m e e' : ℝ} {Ω A B C : Type*} [MeasurableSpace Ω]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- Every rule for the first model becomes a rule for the second. -/
def Moves (P : Measure A) (a : PTree (one Q) → A → ℝ) (P' : Measure B) (b : PTree (one Q) → B → ℝ)
    (N : PTree (one Q) → Prop) (e : ℝ) : Prop :=
  ∃ Φ : PTree (one Q) → PTree (one Q), (∀ T, N (Φ T)) ∧
    ∀ (U : Type) [MeasurableSpace U] [Countable U] [DiscreteMeasurableSpace U]
      (ψ : U → PTree (one Q)) (I L : ℝ), Fit P (fun t => a (ψ t)) I L →
        Fit P' (fun t => b (Φ (ψ t))) I ((√L+√e)^2)

/-- A coupling with a small error moves rules. -/
theorem moves_of {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure A} {P' : Measure B}
    {X : Ω → A} {W : Ω → B} (hX : MeasurePreserving X μ P) (hW : MeasurePreserving W μ P')
    {a : PTree (one Q) → A → ℝ} {b : PTree (one Q) → B → ℝ} {N : PTree (one Q) → Prop}
    (hb : ∀ T, Measurable (b T)) (ha0 : ∀ T x, 0 ≤ a T x) (hb0 : ∀ T w, 0 ≤ b T w)
    (Φ : PTree (one Q) → PTree (one Q)) (hN : ∀ T, N (Φ T)) {E : Ω → ℝ} (hE : Integrable E μ)
    (hE0 : ∀ ω, 0 ≤ E ω) (he : ∫ ω, E ω ∂μ ≤ e)
    (h : ∀ T, ∀ᵐ ω ∂μ, √(b (Φ T) (W ω)) ≤ √(a T (X ω))+√(E ω)) : Moves P a P' b N e := by
  refine ⟨Φ,hN,fun U _ _ _ ψ I L hf => ?_⟩
  have := Fit.carry hX hW (a := fun t => a (ψ t)) (b := fun t => b (Φ (ψ t))) id
    (fun t => hb _) (fun t => ha0 _) (fun t => hb0 _) hE hE0 (fun t => h (ψ t)) hf
  refine this.mono le_rfl (pow_le_pow_left₀ (by positivity) ?_ 2)
  exact add_le_add le_rfl (sqrt_le_sqrt he)

theorem Moves.trans {P : Measure A} {P' : Measure B} {P'' : Measure C}
    {a : PTree (one Q) → A → ℝ} {b : PTree (one Q) → B → ℝ} {c : PTree (one Q) → C → ℝ}
    {N N' : PTree (one Q) → Prop} (h : Moves P a P' b N e) (h' : Moves P' b P'' c N' e') :
    Moves P a P'' c N' ((√e+√e')^2) := by
  obtain ⟨Φ,_,h1⟩ := h
  obtain ⟨Ψ,h2,h3⟩ := h'
  refine ⟨Ψ ∘ Φ,fun T => h2 _,fun U _ _ _ ψ I L hf => ?_⟩
  refine (h3 U (Φ ∘ ψ) _ _ (h1 U ψ _ _ hf)).mono le_rfl (le_of_eq ?_)
  rw [sqrt_sq (by positivity),sqrt_sq (by positivity),add_assoc]

/-! ### Changing the signal and the noise on one space -/

theorem root_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    √x+√y+√z ≤ √(3*(x+y+z)) := by
  refine le_sqrt_of_sq_le ?_
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt hz,
    sq_nonneg (√x-√y),sq_nonneg (√x-√z),sq_nonneg (√y-√z)]

/-- Cost of the trees in the noise X. -/
def treeLoss (F : ℝ → ℝ) (X : ℝ → Ω → ℝ) (m : ℝ) (T : PTree (one Q)) (ω : Ω) : ℝ :=
  Patterns.cost F (fun x => X x ω) m T 0 1

theorem noise_move {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℝ → Ω → ℝ} {A' C' H : ℝ → ℝ}
    {η b d : ℝ} (h : Fine (one Q) η) (hd : 0 < d) (hw : η*d ≤ 1) (hdb : d ≤ b)
    (hf : SobolevSignal f g) (hu : SobolevSignal F v) (m : ℝ)
    (hx : GaussianClock μ X A') (hy : GaussianClock μ Y C')
    (hxy : GaussianClock μ (fun t ω => X t ω-Y t ω) H) :
    Moves μ (treeLoss (Q := Q) f X m) μ (treeLoss F Y m) (fun T => T.Narrow b 0 1)
      (3*(treeEnergy g m d 0 1+96/(η*b)*(A' 1-A' 0)+treeEnergy (fun x => g x-v x) m b 0 1+
        96/(η*d)*(H 1-H 0))) := by
  classical
  have hη := h.pos
  have hb := hd.trans_le hdb
  obtain ⟨P,hP⟩ := exists_pool (one Q) (mul_pos hη hd)
  obtain ⟨Z,iz,pz,ez,rz⟩ := hx.control.above P (mul_pos hη hb)
  obtain ⟨W,iw,pw,ew,rw'⟩ := gaussian_maximal_above hxy P (mul_pos hη hd)
  have hV (T : PTree (one Q)) := h.cutoff_wide hd.le T (l := 0) (r := 1) (by simpa using hw)
  choose Φ _ h1 h2 hU using fun T : PTree (one Q) => h.refine () hb
    (mul_le_mul_of_nonneg_left hdb hη.le) le_rfl le_rfl (T.cutoff d 0 1) zero_lt_one (hV T)
  have p1 : 0 ≤ treeEnergy g m d 0 1 := treeEnergy_nonneg zero_le_one
  have p2 : 0 ≤ treeEnergy (fun x => g x-v x) m b 0 1 := treeEnergy_nonneg zero_le_one
  let E := fun ω => 3*(treeEnergy g m d 0 1+Z ω+treeEnergy (fun x => g x-v x) m b 0 1+W ω)
  have i1 : Integrable (fun ω => treeEnergy g m d 0 1+Z ω) μ := (integrable_const _).add iz
  have i2 := i1.add (integrable_const (treeEnergy (fun x => g x-v x) m b 0 1))
  refine moves_of (MeasurePreserving.id μ) (MeasurePreserving.id μ)
    (fun T => cost_measurable F m 0 1 hy.measurable T)
    (fun T ω => cost_nonneg _ _ _ T zero_lt_one) (fun T ω => cost_nonneg _ _ _ T zero_lt_one)
    Φ h2 (E := E) ((i2.add iw).const_mul 3)
    (fun ω => by have := pz ω; have := pw ω; simp only [E]; positivity) ?_
    fun T => Eventually.of_forall fun ω => ?_
  · simp only [E]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (integral_add i2 iw).trans_le (add_le_add ?_ ew)
    refine (integral_add i1 (integrable_const _)).trans_le (add_le_add ?_ (by simp))
    refine (integral_add (integrable_const _) iz).trans_le (add_le_add (by simp) ?_)
    exact ez
  -- pathwise
  have c1 : Patterns.cost f (fun x => X x ω) m (Φ T) 0 1 ≤
      treeLoss f X m T ω+(treeEnergy g m d 0 1+Z ω) := by
    refine (hU T (fun x y => m^2*SharpRisk.bias f x y) (fun x y => (X y ω-X x ω)^2/(y-x))
      (fun x t y _ h1 h2 _ => ?_)
      fun x y _ h _ => div_nonneg (sq_nonneg _) (sub_pos.mpr h).le).trans ?_
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (bias_split_le hf.cont h1 h2) (sq_nonneg m)
    refine (add_le_add (cutoff_cost hf (fun x => X x ω) m d T zero_lt_one) ?_).trans_eq
      (add_assoc _ _ _)
    rw [(Φ T).fold_bins zero_lt_one,← Finset.sum_filter]
    refine rz ω _ ((Finset.filter_subset _ _).trans (hP _ (h1 T))) (fun e he i hi =>
      (Φ T).free.sep e (Finset.mem_filter.mp he).1 i (Finset.mem_filter.mp hi).1) fun e he => ?_
    obtain ⟨he,hw⟩ := Finset.mem_filter.mp he
    obtain ⟨hl,_,hr⟩ := (Φ T).proper he
    exact ⟨hl,hr,hw,by linarith⟩
  have c2 : noiseSum (fun x => Y x ω-X x ω) ((Φ T).bins 0 1) ≤ W ω := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
      (rw' ω _ (hP _ (h1 T)) (Φ T).free.sep fun e he => ?_)
    · ring
    · obtain ⟨hl,_,hr⟩ := (Φ T).proper he
      exact ⟨hl,hr,h1 T e he,by linarith⟩
  obtain ⟨V,hV',hb',hF⟩ := (Φ T).embed zero_lt_one
  have k1 := (abs_le.mp (signal_change hf hu (fun x => X x ω) m hV' (b := b)
    (by rw [hb']; exact h2 T))).1
  have k2 := (noise_change F (fun x => Y x ω) (fun x => X x ω) m hV').trans
    (sqrt_le_sqrt (hb' ▸ c2))
  unfold objective at k1 k2
  simp only [hF] at k1 k2
  have k3 := (sqrt_le_sqrt c1).trans (root_add_le _ _)
  have k4 := root_three (add_nonneg p1 (pz ω)) p2 (pw ω)
  unfold Patterns.cost at k3
  change √(PTree.fold _ (Φ T) 0 1) ≤ _
  simp only [E,id_eq]
  linarith only [k1,k2,k3,k4]

/-- The error of `noise_move` when bins have widths between ηt/m and 1/(m t²). -/
theorem noise_rate {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℝ → Ω → ℝ} {A' C' H : ℝ → ℝ}
    {η t M : ℝ} (h : Fine (one Q) η) (h1 : η ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) (hm : 1 ≤ m)
    (hf : SobolevSignal f g) (hu : SobolevSignal F v)
    (hx : GaussianClock μ X A') (hy : GaussianClock μ Y C')
    (hxy : GaussianClock μ (fun t ω => X t ω-Y t ω) H) (ha : A' 1-A' 0 ≤ 4/m)
    (hM : slopeEnergy g ≤ M) (hh : H 1-H 0 ≤ t^3/m)
    (he : slopeEnergy (fun x => g x-v x) ≤ t^6) :
    Moves μ (treeLoss (Q := Q) f X m) μ (treeLoss F Y m) (fun T => T.Narrow (1/(m*t^2)) 0 1)
      (3*(M+480/η+1)*t^2) := by
  have hη := h.pos
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hroot : η*(t/m) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hm',one_mul]
    exact (mul_le_of_le_one_right hη.le ht').trans (h1.trans hm)
  have ho : t/m ≤ 1/(m*t^2) := by
    rw [div_le_div_iff₀ hm' (by positivity)]
    have h3 := pow_le_one₀ ht.le ht' (n := 3)
    nlinarith only [mul_le_mul_of_nonneg_left h3 hm'.le]
  obtain ⟨Φ,p1,p2⟩ := noise_move h (div_pos ht hm') hroot ho hf hu m hx hy hxy
  refine ⟨Φ,p1,fun U _ _ _ ψ I L hf => (p2 U ψ I L hf).mono le_rfl
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (sqrt_le_sqrt ?_)) 2)⟩
  unfold treeEnergy
  have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ m^2*(1/(m*t^2))^2)
  have h2 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 96/(η*(t/m)))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ m^2*(t/m)^2)
  have h4 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 96/(η*(1/(m*t^2))))
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h3 h4) h1) h2)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  field_simp
  ring

/-! ### Samples and white noise -/

/-- Scaled integrated squared error of the histogram on the bins of the tree. -/
def sampleLoss (f : ℝ → ℝ) (n : ℕ) (T : PTree (one Q)) (X : Fin n → ℝ) : ℝ :=
  widthScale n^2*OracleCount.lossOf f X (T.bins 0 1)

theorem sampleLoss_eq {n : ℕ} (hf : H1Density f) (T : PTree (one Q)) (X : Fin n → ℝ) :
    sampleLoss f n T X = Patterns.cost (ext f)
      (fun x => widthScale n*(leftCDF X x-prim (ext f) x)) (widthScale n) T 0 1 := by
  obtain ⟨V,hv,hb,hF⟩ := T.embed zero_lt_one
  rw [Patterns.cost,← hF,empirical_fold X _ hf hv,hb]; rfl

theorem sampleLoss_nonneg {n : ℕ} (hf : H1Density f) (T : PTree (one Q)) (X : Fin n → ℝ) :
    0 ≤ sampleLoss f n T X := by
  rw [sampleLoss_eq hf]; exact cost_nonneg _ _ _ T zero_lt_one

theorem sampleLoss_meas (hf : H1Density f) (n : ℕ) (T : PTree (one Q)) :
    Measurable (sampleLoss f n T) := by
  have : sampleLoss f n T = fun X => Patterns.cost (ext f)
      (fun x => widthScale n*(leftCDF X x-prim (ext f) x)) (widthScale n) T 0 1 :=
    funext (sampleLoss_eq hf T)
  rw [this]
  refine cost_measurable (ext f) _ 0 1 (X := fun x (X : Fin n → ℝ) =>
    widthScale n*(leftCDF X x-prim (ext f) x)) (fun t => ?_) T
  refine Measurable.const_mul (Measurable.sub_const ?_ _) _
  unfold leftCDF
  exact (Finset.measurable_fun_sum _ fun i _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const
      measurable_const).div_const _

/-- A drift with square-integrable derivative moves the root of the cost by at most its norm. -/
theorem cost_shift (F B : ℝ → ℝ) (m z : ℝ) {v : ℝ → ℝ} (hv : Continuous v) (T : PTree (one Q)) :
    |√(Patterns.cost F (fun x => B x+z*prim v x) m T 0 1)-√(Patterns.cost F B m T 0 1)| ≤
      |z| * √(∫ x in (0:ℝ)..1, v x^2) := by
  let E := fun l r : ℝ => z^2*∫ x in l..r, v x^2
  have hsq : Continuous (fun x => v x^2) := hv.pow 2
  have hadd (l t r : ℝ) : E l t+E t r = E l r := by
    unfold E
    rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals
      (hsq.intervalIntegrable l t) (hsq.intervalIntegrable t r)]
  obtain ⟨V,hV,hb,hf⟩ := T.embed zero_lt_one
  unfold Patterns.cost
  rw [← hf,← hf]
  refine (tree_energy_perturb (B := fun x => B x+z*prim v x) (C := B) F m hV E hadd ?_).trans ?_
  · rintro ⟨l,r⟩ he
    have hw : l < r := (hV.bins_free.proper _ he).2.1
    have h := int_sq_split hw (hv.intervalIntegrable l r) (hsq.intervalIntegrable l r)
    have ha : (∫ x in l..r, v x)^2/(r-l) ≤ ∫ x in l..r, v x^2 :=
      h.symm ▸ le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg_of_forall hw.le fun _ => sq_nonneg _)
    dsimp only [E]
    rw [show B r+z*prim v r-(B l+z*prim v l)-(B r-B l) = z*(prim v r-prim v l) by ring,
      prim_sub hv,mul_pow,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  · unfold E
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- White noise with the clock of f. -/
def whiteLoss (f : ℝ → ℝ) (m : ℝ) : PTree (one Q) → (WhiteVec → ℝ) → ℝ :=
  treeLoss (ext f) (whiteProcess (densityAmp f) m) m

/-- The error of the coupling. -/
def coupleError (f : ℝ → ℝ) (η ρ r m : ℝ) : ℝ :=
  3*((ρ*slopeNorm f)^2+(2/(η*ρ))^2*r+levelNorm f^2/m)

/-- One tree at both ends of the coupling, after cutting off its narrow nodes. -/
theorem couple_tree {η ρ : ℝ} {n : ℕ} (h : Fine (one Q) η) (hm : 1 ≤ widthScale n) (hρ : 0 < ρ)
    (hw : η*ρ ≤ widthScale n) {X : Fin n → ℝ} {y : ℝ → ℝ} {D z : ℝ}
    (hd : ∀ x ∈ Icc (0:ℝ) 1, |widthScale n*(leftCDF X x-prim (ext f) x)-
      (y x-z/√(widthScale n)*prim (ext f) x)| ≤ widthScale n/n*D)
    (hf : H1Density f) (T : PTree (one Q)) :
    |√(sampleLoss f n (T.cutoff (ρ/widthScale n) 0 1) X)-
      √(Patterns.cost (ext f) y (widthScale n) (T.cutoff (ρ/widthScale n) 0 1) 0 1)| ≤
      √((2/(η*ρ)*(widthScale n*widthScale n/n*D))^2)+√(levelNorm f^2/widthScale n*z^2) := by
  set m := widthScale n
  have hm' : 0 < m := by linarith
  have hη := h.pos
  have hw' : η*(ρ/m) ≤ 1 := by rwa [← mul_div_assoc,div_le_iff₀ hm',one_mul]
  have hV := h.cutoff_wide (div_pos hρ hm').le T (l := 0) (r := 1) (by simpa using hw')
  set U := T.cutoff (ρ/m) 0 1
  let G := fun x => y x-z/√m*prim (ext f) x
  obtain ⟨V,hv,hb,hF⟩ := U.embed zero_lt_one
  have h1 := tree_perturb (ext f) m hv (mul_pos hη (div_pos hρ hm')) (hb ▸ hV) hd
  rw [hF,hF] at h1
  have h2 := cost_shift (ext f) G m (z/√m) hf.dens.cont U
  simp only [G,sub_add_cancel] at h2
  rw [sampleLoss_eq hf]
  have e1 : √((2/(η*ρ)*(m*m/n*D))^2) = |2*(m/n*D)/(η*(ρ/m))| := by
    rw [sqrt_sq_eq_abs]; congr 1; field_simp
  have e2 : √(levelNorm f^2/m*z^2) = |z/√m| * √(∫ x in (0:ℝ)..1, ext f x^2) := by
    have h0 : 0 ≤ levelNorm f := sqrt_nonneg _
    have h1 : levelNorm f^2/m*z^2 = (|z/√m| * levelNorm f)^2 := by
      rw [mul_pow,sq_abs,div_pow,sq_sqrt hm'.le]; ring
    rw [h1,sqrt_sq (by positivity)]; rfl
  rw [e1,e2]
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  have h5 := le_abs_self (2*(m/n*D)/(η*(ρ/m)))
  unfold Patterns.cost at h4 ⊢
  rw [abs_le]
  constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2,h5]

section
variable {n : ℕ} {η ρ r : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Fin n → ℝ} {Y : Ω → ℝ → ℝ} {D Z : Ω → ℝ}

theorem couple_error (hc : CountComparison μ f n r X Y D Z) :
    let E := fun ω => 3*((ρ*slopeNorm f)^2+(2/(η*ρ)*(widthScale n*widthScale n/n*D ω))^2+
      levelNorm f^2/widthScale n*Z ω^2)
    Integrable E μ ∧ ∫ ω, E ω ∂μ ≤ coupleError f η ρ r (widthScale n) := by
  intro E
  simp only [E,mul_pow (2/(η*ρ))]
  have i1 := hc.error.const_mul ((2/(η*ρ))^2)
  have i2 := (integrable_const ((ρ*slopeNorm f)^2)).add i1
  have i3 := hc.normal.const_mul (levelNorm f^2/widthScale n)
  refine ⟨(i2.add i3).const_mul 3,?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (integral_add i2 i3).trans_le (add_le_add ?_ ?_)
  · refine (integral_add (integrable_const _) i1).trans_le (add_le_add (by simp) ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hc.bound (sq_nonneg _)
  · rw [integral_const_mul,hc.second,mul_one]

theorem cut_root {B : ℝ → ℝ} {m : ℝ} (hf : H1Density f) (hm : 0 < m) (hρ : 0 < ρ)
    (T : PTree (one Q)) :
    √(Patterns.cost (ext f) B m (T.cutoff (ρ/m) 0 1) 0 1) ≤
      √(Patterns.cost (ext f) B m T 0 1)+√((ρ*slopeNorm f)^2) := by
  have h := cutoff_cost hf.dens.toSignal B m (ρ/m) T zero_lt_one
  have e : treeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) m (ρ/m) 0 1 = (ρ*slopeNorm f)^2 := by
    unfold treeEnergy
    have h0 : 0 ≤ slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    rw [mul_pow,slopeNorm,sq_sqrt h0,slopeEnergy]
    field_simp
  rw [e] at h
  exact (sqrt_le_sqrt h).trans (root_add_le _ _)

theorem path_maps (hf : H1Density f) (hm : 1 ≤ m) :
    MeasurePreserving (fun ω t => whiteProcess (densityAmp f) m t ω) whiteLaw
      (whiteLaw.map fun ω t => whiteProcess (densityAmp f) m t ω) :=
  ⟨Measurable.of_eval (fun i => (density_clock hf m hm).measurable i),rfl⟩

/-- White noise as a law on paths. -/
def pathLoss (f : ℝ → ℝ) (m : ℝ) (T : PTree (one Q)) (y : ℝ → ℝ) : ℝ :=
  Patterns.cost (ext f) y m T 0 1

theorem pathLoss_meas (T : PTree (one Q)) : Measurable (pathLoss f m T) :=
  cost_measurable (ext f) m 0 1 (X := fun t (y : ℝ → ℝ) => y t) (fun t => measurable_pi_apply t) T

theorem coupled (h : Fine (one Q) η) (hf : H1Density f) (hm : 1 ≤ widthScale n) (hρ : 0 < ρ)
    (hw : η*ρ ≤ widthScale n) (hc : CountComparison μ f n r X Y D Z) :
    Moves (sampleLaw f n) (sampleLoss (Q := Q) f n)
      (whiteLaw.map fun ω t => whiteProcess (densityAmp f) (widthScale n) t ω)
      (pathLoss f (widthScale n)) (fun _ => True) (coupleError f η ρ r (widthScale n)) ∧
    Moves (whiteLaw.map fun ω t => whiteProcess (densityAmp f) (widthScale n) t ω)
      (pathLoss (Q := Q) f (widthScale n)) (sampleLaw f n) (sampleLoss f n)
      (fun _ => True) (coupleError f η ρ r (widthScale n)) := by
  obtain ⟨i,b⟩ := couple_error (η := η) (ρ := ρ) hc
  have hm' : 0 < widthScale n := by linarith
  have p0 : 0 ≤ levelNorm f^2/widthScale n := by positivity
  have pos (ω : Ω) : 0 ≤ 3*((ρ*slopeNorm f)^2+(2/(η*ρ)*(widthScale n*widthScale n/n*D ω))^2+
      levelNorm f^2/widthScale n*Z ω^2) := by positivity
  have three (ω : Ω) := root_three (sq_nonneg (ρ*slopeNorm f))
    (sq_nonneg (2/(η*ρ)*(widthScale n*widthScale n/n*D ω)))
    (mul_nonneg p0 (sq_nonneg (Z ω)))
  constructor
  · refine moves_of hc.sample hc.noise pathLoss_meas (sampleLoss_nonneg hf)
      (fun T y => cost_nonneg _ _ _ T zero_lt_one)
      (fun T => T.cutoff (ρ/widthScale n) 0 1) (fun _ => trivial) i pos b fun T => ?_
    filter_upwards [hc.diff] with ω hω
    have h1 := (abs_le.mp (couple_tree h hm hρ hw hω hf T)).1
    have h2 := cut_root (B := fun x => widthScale n*(leftCDF (X ω) x-prim (ext f) x)) hf hm' hρ T
    rw [← sampleLoss_eq hf,← sampleLoss_eq hf] at h2
    have h3 := three ω
    simp only [pathLoss]
    linarith only [h1,h2,h3]
  · refine moves_of hc.noise hc.sample (sampleLoss_meas hf n)
      (fun T y => cost_nonneg _ _ _ T zero_lt_one) (sampleLoss_nonneg hf)
      (fun T => T.cutoff (ρ/widthScale n) 0 1) (fun _ => trivial) i pos b fun T => ?_
    filter_upwards [hc.diff] with ω hω
    have h1 := (abs_le.mp (couple_tree h hm hρ hw hω hf T)).2
    have h2 := cut_root (B := Y ω) hf hm' hρ T
    have h3 := three ω
    simp only [pathLoss]
    linarith only [h1,h2,h3]

end

/-- Paths and their law carry the same rules. -/
theorem path_moves (hf : H1Density f) (hm : 1 ≤ m) :
    Moves (whiteLaw.map fun ω t => whiteProcess (densityAmp f) m t ω) (pathLoss (Q := Q) f m)
      whiteLaw (whiteLoss f m) (fun _ => True) 0 ∧
    Moves whiteLaw (whiteLoss (Q := Q) f m)
      (whiteLaw.map fun ω t => whiteProcess (densityAmp f) m t ω) (pathLoss f m)
      (fun _ => True) 0 := by
  have hp := path_maps hf hm
  constructor
  · exact moves_of hp (MeasurePreserving.id _)
      (fun T => cost_measurable _ m 0 1 (density_clock hf m hm).measurable T)
      (fun T y => cost_nonneg _ _ _ T zero_lt_one) (fun T y => cost_nonneg _ _ _ T zero_lt_one)
      id (fun _ => trivial) (E := fun _ => 0) (integrable_const _) (fun _ => le_rfl) (by simp)
      fun T => Eventually.of_forall fun ω => by rw [sqrt_zero,add_zero]; exact le_rfl
  · exact moves_of (MeasurePreserving.id _) hp pathLoss_meas
      (fun T y => cost_nonneg _ _ _ T zero_lt_one) (fun T y => cost_nonneg _ _ _ T zero_lt_one)
      id (fun _ => trivial) (E := fun _ => 0) (integrable_const _) (fun _ => le_rfl) (by simp)
      fun T => Eventually.of_forall fun ω => by rw [sqrt_zero,add_zero]; exact le_rfl

/-- White noise with the clock of the piecewise linear approximation of f. -/
def nodalLoss (J : ℕ) (f : ℝ → ℝ) (m : ℝ) : PTree (one Q) → (WhiteVec → ℝ) → ℝ :=
  treeLoss (nodal J f) (whiteProcess (nodalNoise J f) m) m

/-- **A density and its piecewise linear approximations have the same rules in the limit.** -/
theorem nodal_moves (Q : Pattern) (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ K > 0,
    ∀ᶠ J : ℕ in atTop, ∀ m, 1 ≤ m →
      Moves whiteLaw (whiteLoss (Q := Q) f m) whiteLaw (nodalLoss J f m)
        (fun T => T.Narrow (K/m) 0 1) ε ∧
      Moves whiteLaw (nodalLoss (Q := Q) J f m) whiteLaw (whiteLoss f m) (fun _ => True) ε := by
  obtain ⟨η,h1,h⟩ := exists_fine (one Q)
  have hη := h.pos
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let M := 2*(slopeEnergy g+1)
  have hg : 0 ≤ slopeEnergy g :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let K := 3*(M+480/η+1)
  have hK : 0 < K := by positivity
  let t := min 1 (ε/K)
  have ht : 0 < t := by positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have hk : K*t^2 ≤ ε := by
    have h2 : t*K ≤ ε := (le_div_iff₀ hK).mp (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left ht' (mul_pos ht hK).le]
  refine ⟨1/t^2,by positivity,?_⟩
  filter_upwards [(nodal_signal_tendsto hf).eventually (gt_mem_nhds
    (show 0 < t^6 by positivity)), (nodal_noise_tendsto hf).eventually
      (gt_mem_nhds (show 0 < t^3 by positivity))] with J hj hn
  intro m hm
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have cx := density_clock hf m hm
  have cy := nodal_clock J f m hm
  have cd := diff_clock hf J m hm
  have ha := (white_mass hf m).le
  have hh : whiteClock (fun x => densityAmp f x-nodalNoise J f x) m 1-
      whiteClock (fun x => densityAmp f x-nodalNoise J f x) m 0 ≤ t^3/m := by
    rw [whiteClock_increment]
    exact div_le_div_of_nonneg_right hn.le hm'.le
  have hv := Patterns.slope_bound hf.dens.toSignal (nodal_signal f J) (hj.le.trans (pow_le_one₀ ht.le ht'))
  have hc := Patterns.clock_bound cx cy cd ha
    (hh.trans (div_le_div_of_nonneg_right (pow_le_one₀ ht.le ht') hm'.le))
  have up {a b : PTree (one Q) → (WhiteVec → ℝ) → ℝ} {N N' : PTree (one Q) → Prop}
      (hN : ∀ T, N T → N' T) (h : Moves whiteLaw a whiteLaw b N (K*t^2)) :
      Moves whiteLaw a whiteLaw b N' ε := by
    obtain ⟨Φ,p1,p2⟩ := h
    exact ⟨Φ,fun T => hN _ (p1 T),fun U _ _ _ ψ I L hf => (p2 U ψ I L hf).mono le_rfl
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (sqrt_le_sqrt hk)) 2)⟩
  constructor
  · refine up (fun T hT => ?_) (noise_rate h h1 ht ht' hm hf.dens.toSignal (nodal_signal f J) cx cy
      cd (ha.trans (div_le_div_of_nonneg_right (by norm_num) hm'.le))
      (show slopeEnergy g ≤ M by simp only [M]; linarith) hh hj.le)
    rwa [show 1/t^2/m = 1/(m*t^2) by field_simp]
  · have e : slopeEnergy (fun x => deriv (nodal J f) x-g x) ≤ t^6 := by
      refine le_trans (le_of_eq ?_) hj.le
      exact intervalIntegral.integral_congr fun x _ => sub_sq_comm _ _
    have cd' : GaussianClock whiteLaw (fun t ω => whiteProcess (nodalNoise J f) m t ω-
        whiteProcess (densityAmp f) m t ω)
        (whiteClock (fun x => nodalNoise J f x-densityAmp f x) m) :=
      whiteProcess_diff (u := densityAmp f) (nodal_signal (NodalGrid.amp f) J |>.int 0 1)
        ((nodal_signal (NodalGrid.amp f) J).sq 0 1) ((densityAmp_cont hf).intervalIntegrable 0 1)
        (((densityAmp_cont hf).pow 2).intervalIntegrable 0 1) (by linarith)
    refine up (fun _ _ => trivial) (noise_rate h h1 ht ht' hm (nodal_signal f J) hf.dens.toSignal
      cy cx cd' hc hv ?_ e)
    rw [whiteClock_increment]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) hn.le) hm'.le
    exact intervalIntegral.integral_congr fun x _ => sub_sq_comm _ _

/-- **Samples and white noise have the same rules in the limit.** -/
theorem sample_moves (Q : Pattern) (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    Moves (sampleLaw f n) (sampleLoss (Q := Q) f n) whiteLaw (whiteLoss f (widthScale n))
      (fun _ => True) ε ∧
    Moves whiteLaw (whiteLoss (Q := Q) f (widthScale n)) (sampleLaw f n) (sampleLoss f n)
      (fun _ => True) ε := by
  obtain ⟨η,-,hS⟩ := exists_fine (one Q)
  have hη := hS.pos
  obtain ⟨r,hr,h⟩ := count_approximation hf
  have hl : Tendsto (fun ρ : ℝ => 3*(ρ*slopeNorm f)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).mul_const (slopeNorm f)).pow 2).const_mul 3
  obtain ⟨ρ,hρ,hd⟩ := ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and
    (hl.eventually (gt_mem_nhds hε))).exists
  have H := (((hr.const_mul ((2/(η*ρ))^2)).const_add ((ρ*slopeNorm f)^2)).add
    (tendsto_const_nhds.div_atTop scale_top :
      Tendsto (fun n => levelNorm f^2/widthScale n) atTop (𝓝 0))).const_mul 3
  simp only [mul_zero,add_zero] at H
  filter_upwards [h,scale_top.eventually (eventually_ge_atTop 1),
    scale_top.eventually (eventually_ge_atTop (η*ρ)),H.eventually (gt_mem_nhds hd)]
    with n hn hm hw ht
  obtain ⟨Ω,_,μ,_,X,Y,D,Z,hc⟩ := hn
  obtain ⟨a,b⟩ := coupled (Q := Q) hS hf hm hρ hw hc
  obtain ⟨a',b'⟩ := path_moves (Q := Q) hf hm
  have key {e : ℝ} (he : e = coupleError f η ρ (r n) (widthScale n)) : (√e+√0)^2 ≤ ε ∧
      (√0+√e)^2 ≤ ε := by
    have h0 : 0 ≤ e := by
      have := hc.bound
      have h1 : 0 ≤ r n := (integral_nonneg fun _ => sq_nonneg _).trans this
      have h2 : 0 < widthScale n := by linarith
      rw [he]; unfold coupleError; positivity
    rw [sqrt_zero,add_zero,zero_add,sq_sqrt h0,he]
    exact ⟨ht.le,ht.le⟩
  have up {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} {P' : Measure B}
      {a : PTree (one Q) → A → ℝ} {b : PTree (one Q) → B → ℝ} {e : ℝ}
      (h : Moves P a P' b (fun _ => True) e) (he : e ≤ ε) : Moves P a P' b (fun _ => True) ε := by
    obtain ⟨Φ,h1,h2⟩ := h
    refine ⟨Φ,h1,fun U _ _ _ ψ I L hf => (h2 U ψ I L hf).mono le_rfl ?_⟩
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (sqrt_le_sqrt he)) 2
  exact ⟨up (a.trans a') (key rfl).1,up (b'.trans b) (key rfl).2⟩

end OracleCount.OneCut
