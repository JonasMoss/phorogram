module
public import OneCut.Node
import Mathlib.Tactic

/-! # The best rule at one node

`ratio q p s` compares prior probability p with q at the exponent s. If q minimizes the price of a
node, then the mean of the ratio is at most one for both pure choices (`Best`). `best` is one such
q. It is 0 or 1 away from a tie. -/
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {κ θ a q p s : ℝ}

/-- The ratio of two mixtures of 1 and exp s. -/
def ratio (q p s : ℝ) : ℝ := (1-p+p*exp s)/(1-q+q*exp s)

theorem ratio_nonneg (hq : q ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ ratio q p s :=
  (div_pos (mix_pos hp s) (mix_pos hq s)).le

theorem ratio_le (hq : q ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    ratio q p s ≤ exp s+exp (-s) := by
  have hs := exp_pos s
  have hn := exp_pos (-s)
  have e : exp s*exp (-s) = 1 := by rw [← exp_add]; simp
  rw [ratio,div_le_iff₀ (mix_pos hq s)]
  have h1 : 1 ≤ exp s ∨ 1 ≤ exp (-s) := by
    rcases le_total 0 s with h|h
    · exact .inl (one_le_exp h)
    · exact .inr (one_le_exp (by linarith))
  have b : (1-p+p*exp s) ≤ max 1 (exp s) := by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left 1 (exp s)) (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left (le_max_right 1 (exp s)) hp.1]
  refine b.trans (max_le ?_ ?_)
  · nlinarith [mul_nonneg hq.1 hs.le,mul_nonneg hq.1 (mul_pos hs hs).le,
      mul_nonneg (sub_nonneg.mpr hq.2) (add_pos hs hn).le,sq_nonneg (exp s-1),sq_nonneg (exp (-s)-1)]
  · nlinarith [mul_nonneg hq.1 hs.le,mul_nonneg hq.1 (mul_pos hs hs).le,
      mul_nonneg (sub_nonneg.mpr hq.2) hn.le,sq_nonneg (exp s-1)]

theorem lmix_cont (hq : q ∈ Icc (0:ℝ) 1) : Continuous (lmix q) :=
  continuous_iff_continuousAt.mpr fun s => (lmix_deriv hq s).continuousAt

theorem ratio_cont (hq : q ∈ Icc (0:ℝ) 1) (p : ℝ) : Continuous (ratio q p) := by
  unfold ratio
  exact (by fun_prop : Continuous fun s : ℝ => 1-p+p*exp s).div (by fun_prop)
    fun s => (mix_pos hq s).ne'

omit [IsProbabilityMeasure P] in
theorem ratio_int (h : Noise P X κ) (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (hq : q ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) : Integrable (fun ω => ratio q p (-θ*(X ω-a))) P := by
  have h1 := (shift_mgf h (show -θ < 1/2 by linarith) a).1
  have h2 := (shift_mgf h (show θ < 1/2 by linarith) a).1
  refine (h1.add h2).mono' (((ratio_cont hq p).measurable.comp
    ((h.meas.sub_const a).const_mul _)).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (ratio_nonneg hq hp)]
  have := ratio_le (s := -θ*(X ω-a)) hq hp
  simpa using this

/-- If no mixture does better than q, then neither pure choice has mean ratio above one. -/
theorem ratio_mean (h : Noise P X κ) (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (hq : q ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hm : ∀ r ∈ Icc (0:ℝ) 1, cost P X θ a q ≤ cost P X θ a r) :
    ∫ ω, ratio q p (-θ*(X ω-a)) ∂P ≤ 1 := by
  let R := fun ω => ratio q p (-θ*(X ω-a))
  have hR : Integrable R P := ratio_int h hθ hθ' hq hp
  have R0 (ω) : 0 ≤ R ω := ratio_nonneg hq hp
  let ε := fun n : ℕ => 1/((n:ℝ)+2)
  have e0 (n) : 0 < ε n := by positivity
  have e1 (n) : ε n ≤ 1/2 := one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have den (n) (ω) : 1/2 ≤ 1+ε n*(R ω-1) := by nlinarith [mul_nonneg (e0 n).le (R0 ω),e1 n]
  let f := fun (n : ℕ) ω => (R ω-1)/(1+ε n*(R ω-1))
  have fb (n) (ω) : ‖f n ω‖ ≤ 2*(R ω+1) := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+ε n*(R ω-1) by linarith [den n ω]),
      div_le_iff₀ (by linarith [den n ω])]
    have : |R ω-1| ≤ R ω+1 := abs_le.mpr ⟨by linarith [R0 ω],by linarith⟩
    nlinarith [den n ω,R0 ω]
  have fm (n) : AEStronglyMeasurable (f n) P :=
    ((hR.aemeasurable.sub_const 1).div (((hR.aemeasurable.sub_const 1).const_mul _).const_add 1)
      ).aestronglyMeasurable
  have bi : Integrable (fun ω => 2*(R ω+1)) P := (hR.add (integrable_const 1)).const_mul 2
  have fi (n) : Integrable (f n) P := bi.mono' (fm n) (Eventually.of_forall (fb n))
  have neg (n) : ∫ ω, f n ω ∂P ≤ 0 := by
    let r := (1-ε n)*q+ε n*p
    have hr : r ∈ Icc (0:ℝ) 1 := by
      have := e0 n; have := e1 n
      constructor
      · have := mul_nonneg (show 0 ≤ 1-ε n by linarith) hq.1
        have := mul_nonneg (e0 n).le hp.1
        simp only [r]; linarith
      · have := mul_le_mul_of_nonneg_left hq.2 (show 0 ≤ 1-ε n by linarith)
        have := mul_le_mul_of_nonneg_left hp.2 (e0 n).le
        simp only [r]; linarith
    have hc := hm r hr
    rw [cost_eq h hq hθ,cost_eq h hr hθ] at hc
    have hc' : ∫ ω, lmix r (-θ*(X ω-a)) ∂P ≤ ∫ ω, lmix q (-θ*(X ω-a)) ∂P :=
      le_of_mul_le_mul_left (by linarith) (one_div_pos.mpr hθ)
    have pt (ω) : ε n*f n ω ≤ lmix r (-θ*(X ω-a))-lmix q (-θ*(X ω-a)) := by
      have hD := mix_pos hq (-θ*(X ω-a))
      have e : 1-r+r*exp (-θ*(X ω-a)) =
          (1-q+q*exp (-θ*(X ω-a)))*(1+ε n*(R ω-1)) := by
        have h1 : R ω*(1-q+q*exp (-θ*(X ω-a))) = 1-p+p*exp (-θ*(X ω-a)) :=
          div_mul_cancel₀ _ hD.ne'
        simp only [r]; linear_combination (-ε n)*h1
      rw [lmix,lmix,e,log_mul hD.ne' (by linarith [den n ω]),add_sub_cancel_left]
      have hd : 0 < 1+ε n*(R ω-1) := by linarith [den n ω]
      have := one_sub_inv_le_log_of_pos hd
      refine le_trans (le_of_eq ?_) this
      simp only [f]; field_simp; ring
    have := integral_mono ((fi n).const_mul (ε n)) ((lmix_int h hr θ a).sub (lmix_int h hq θ a)) pt
    simp only [Pi.sub_apply] at this
    rw [integral_const_mul,integral_sub (lmix_int h hr θ a) (lmix_int h hq θ a)] at this
    by_contra hh
    linarith [mul_pos (e0 n) (not_le.mp hh)]
  have lim : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, (R ω-1) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ fm bi (fun n => Eventually.of_forall (fb n))
      (Eventually.of_forall fun ω => ?_)
    have hε : Tendsto ε atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply,ε]; push_cast; congr 1; ring
    have h1 : Tendsto (fun n => 1+ε n*(R ω-1)) atTop (𝓝 1) := by
      simpa using (hε.mul_const (R ω-1)).const_add 1
    have h2 := (tendsto_const_nhds (x := R ω-1)).div h1 one_ne_zero
    rw [div_one] at h2
    exact h2
  have := le_of_tendsto' lim neg
  rw [integral_sub hR (integrable_const 1)] at this
  simp at this
  linarith

/-- What is used about an optimal prior probability q of a cut. -/
structure Best (P : Measure Ω) (X : Ω → ℝ) (θ a q : ℝ) : Prop where
  mem : q ∈ Icc (0:ℝ) 1
  price : cost P X θ a q = psi P X θ a
  int : ∀ p ∈ Icc (0:ℝ) 1, Integrable (fun ω => ratio q p (-θ*(X ω-a))) P
  mean : ∀ p ∈ Icc (0:ℝ) 1, ∫ ω, ratio q p (-θ*(X ω-a)) ∂P ≤ 1

theorem Best.of_price (h : Noise P X κ) (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (hq : q ∈ Icc (0:ℝ) 1)
    (hp : cost P X θ a q = psi P X θ a) : Best P X θ a q :=
  ⟨hq,hp,fun _ hp => ratio_int h hθ hθ' hq hp,fun _ hp' => ratio_mean h hθ hθ' hq hp' fun _ hr =>
    hp.trans_le (psi_le h hθ hr)⟩

theorem exists_best (h : Noise P X κ) (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (a : ℝ) :
    ∃ q, Best P X θ a q := by
  have hc : Continuous fun q : Icc (0:ℝ) 1 => cost P X θ a q := by
    have e : (fun q : Icc (0:ℝ) 1 => cost P X θ a q) =
        fun q : Icc (0:ℝ) 1 => a-(1/θ)*∫ ω, lmix q (-θ*(X ω-a)) ∂P :=
      funext fun q => cost_eq h q.2 hθ
    rw [e]
    refine continuous_const.sub (continuous_const.mul ?_)
    refine continuous_of_dominated (bound := fun ω => |-θ*(X ω-a)|)
      (fun q => (lmix_int h q.2 θ a).aestronglyMeasurable)
      (fun q => Eventually.of_forall fun ω => lmix_abs q.2 _)
      ((h.int.sub (integrable_const a)).const_mul (-θ)).abs (Eventually.of_forall fun ω => ?_)
    unfold lmix
    exact Continuous.log (by fun_prop) fun q => (mix_pos q.2 _).ne'
  have hne : Nonempty (Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  obtain ⟨q,-,hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨q,Best.of_price h hθ hθ' q.2 (le_antisymm (le_ciInf fun r => hq (mem_univ r))
    (psi_le h hθ q.2))⟩

open Classical in
/-- An optimal prior probability of a cut, which is 0 or 1 away from a tie. -/
def best (P : Measure Ω) (X : Ω → ℝ) (κ θ a : ℝ) : ℝ :=
  if a ≤ κ-4*κ*θ then 0 else if κ+4*κ*θ ≤ a then 1 else
    if h : ∃ q, Best P X θ a q then h.choose else 0

omit [IsProbabilityMeasure P] in
theorem best_low (ha : a ≤ κ-4*κ*θ) : best P X κ θ a = 0 := ite_eq_left ha

omit [IsProbabilityMeasure P] in
theorem best_high (hκ : 0 < κ) (hθ : 0 < θ) (ha : κ+4*κ*θ ≤ a) : best P X κ θ a = 1 := by
  have : 0 < κ*θ := mul_pos hκ hθ
  rw [best,ite_eq_right (by nlinarith),ite_eq_left ha]

theorem best_spec (h : Noise P X κ) (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (a : ℝ) :
    Best P X θ a (best P X κ θ a) := by
  have hw : 0 < κ*θ := mul_pos h.pos hθ
  by_cases h1 : a ≤ κ-4*κ*θ
  · rw [best_low h1]
    refine Best.of_price h hθ hθ' ⟨le_rfl,zero_le_one⟩ ?_
    have := gain_zero (a := a) h hθ hθ' (le_trans (by linarith) (le_abs_self _))
    rw [gain,min_eq_right (by nlinarith)] at this
    rw [cost_zero h hθ]; linarith
  by_cases h2 : κ+4*κ*θ ≤ a
  · rw [best_high h.pos hθ h2]
    refine Best.of_price h hθ hθ' ⟨zero_le_one,le_rfl⟩ ?_
    have := gain_zero (a := a) h hθ hθ' (le_trans (by linarith) (neg_le_abs _))
    rw [gain,min_eq_left (by nlinarith)] at this
    rw [cost_one h hθ]; linarith
  · have h3 := exists_best h hθ hθ' a
    rw [best,ite_eq_right h1,ite_eq_right h2,dite_eq_left h3]
    exact h3.choose_spec

end OracleCount.OneCut
