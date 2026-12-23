module

public import PriceLimit.Walk
import Mathlib.Tactic

/-! # The mean number of visited blocks

The walk starts at height z. `visit_block` bounds the probability of a near cell in the i-th block
of n cells: the path has to move in this block by its height at the start, and this height is
Gaussian. The sum over the blocks is `lemV` (4.1), with a constant that does not depend on the
number of blocks. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {d r : ℝ} {n : ℕ}

/-! ### A Gaussian integral -/

theorem exp_sq_integrable {a : ℝ} (ha : 0 ≤ a) (y s : ℝ) :
    Integrable (fun z => Real.exp (-(a*(y+s*z)^2))) (gaussianReal 0 1) := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  have : 0 ≤ a*(y+s*z)^2 := by positivity
  linarith

theorem exp_sq_integral {a : ℝ} (ha : 0 ≤ a) (y s : ℝ) :
    ∫ z, Real.exp (-(a*(y+s*z)^2)) ∂gaussianReal 0 1 =
      (√(1+2*a*s^2))⁻¹ * Real.exp (-(a*y^2/(1+2*a*s^2))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1+2*a*s^2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have h1 (z : ℝ) : gaussianPDFReal 0 1 z * Real.exp (-(a*(y+s*z)^2)) =
      (√(2*Real.pi))⁻¹ * Real.exp (-(a*y^2/c)) * Real.exp (-(c/2)*(z+2*a*s*y/c)^2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp
    rw [hc]; ring
  rw [gauss_dens]
  simp only [h1]
  rw [integral_const_mul, integral_add_right_eq_self (fun z => Real.exp (-(c/2)*z^2)),
    integral_gaussian, ← hc, show Real.pi/(c/2) = 2*Real.pi/c by field_simp,
    Real.sqrt_div (by positivity)]
  have h2 : 0 < √(2*Real.pi) := by positivity
  field_simp

/-! ### One block -/

theorem visit_measurable (d r z : ℝ) (S : Finset ℕ) :
    MeasurableSet {g | ∃ x ∈ S, Near r (fun x => z + path d g x) x} := by
  have h1 : {g | ∃ x ∈ S, Near r (fun x => z + path d g x) x} =
      ⋃ x ∈ S, {g | Near r (fun x => z + path d g x) x} := by ext g; simp
  rw [h1]
  refine Finset.measurableSet_biUnion _ fun x _ => ?_
  have m1 := (path_measurable d x).const_add z
  have m2 := (path_measurable d (x+1)).const_add z
  exact ((measurableSet_lt measurable_const m1).inter (measurableSet_lt measurable_const m2)).compl
    |>.inter ((measurableSet_lt m1 measurable_const).inter
      (measurableSet_lt m2 measurable_const)).compl

/-- A near cell in the first block: the path moves at least by y - r. -/
theorem visit_start (hd : 0 < d) (hn : 0 < n) (r y : ℝ) :
    gaussLaw.real {g | ∃ x ∈ Finset.range n, Near r (fun x => y + path d g x) x} ≤
      2*Real.exp (-(max (|y|-r) 0)^2/(2*(n*d))) := by
  rcases le_or_gt (|y|-r) 0 with h | h
  · rw [max_eq_right h]
    simpa using (measureReal_le_one (μ := gaussLaw)).trans one_le_two
  rw [max_eq_left h.le]
  have hF : Continuous fun t : ℝ => 2*Real.exp (-t^2/(2*(n*d))) := by fun_prop
  refine ge_of_tendsto (hF.continuousWithinAt (s := Iio (|y|-r)) (x := |y|-r)) ?_
  filter_upwards [Ioo_mem_nhdsLT h] with t ht
  refine (measureReal_mono fun g hg => ?_).trans (path_max hd hn ht.1.le)
  obtain ⟨x, hx, h1, h2⟩ := hg
  rw [Finset.mem_range] at hx
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at ht h
    rcases not_and_or.1 h1 with h3 | h3
    · exact ⟨x, hx.le, lt_abs.2 (.inr (by linarith [ht.2, not_lt.1 h3]))⟩
    · exact ⟨x+1, hx, lt_abs.2 (.inr (by linarith [ht.2, not_lt.1 h3]))⟩
  · rw [abs_of_nonpos hy] at ht h
    rcases not_and_or.1 h2 with h3 | h3
    · exact ⟨x, hx.le, lt_abs.2 (.inl (by linarith [ht.2, not_lt.1 h3]))⟩
    · exact ⟨x+1, hx, lt_abs.2 (.inl (by linarith [ht.2, not_lt.1 h3]))⟩

/-- Lemma D(a), with any Gaussian bound for the first block. -/
theorem visit_block (hd : 0 < d) (hn : 0 < n) {a c : ℝ} (ha : 0 ≤ a)
    (h : ∀ y : ℝ, 2*Real.exp (-(max (|y|-r) 0)^2/(2*(n*d))) ≤ c*Real.exp (-(a*y^2)))
    (i : ℕ) (z : ℝ) :
    gaussLaw.real {g | ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near r (fun x => z + path d g x) x} ≤
      c*((√(1+2*a*(i*n*d)))⁻¹ * Real.exp (-(a*z^2/(1+2*a*(i*n*d))))) := by
  set S := {g | ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near r (fun x => z + path d g x) x} with hS
  have hSm : MeasurableSet S := visit_measurable d r z _
  have h1 : Integrable (S.indicator fun _ => (1:ℝ)) gaussLaw :=
    (integrable_const _).indicator hSm
  have h2 (g : ℕ → ℝ) : ∫ g', S.indicator (fun _ => (1:ℝ)) (glue (i*n) (g, g')) ∂gaussLaw ≤
      c*Real.exp (-(a*(z + path d g (i*n))^2)) := by
    refine le_trans (le_of_eq ?_) ((visit_start hd hn r (z + path d g (i*n))).trans (h _))
    rw [← integral_indicator_one (visit_measurable d r (z + path d g (i*n)) _)]
    refine integral_congr_ae (ae_of_all _ fun g' => ?_)
    have h3 : glue (i*n) (g, g') ∈ S ↔ g' ∈ {g' | ∃ x ∈ Finset.range n,
        Near r (fun x => z + path d g (i*n) + path d g' x) x} := by
      have h4 (k : ℕ) : z + path d (glue (i*n) (g, g')) (i*n+k) =
          z + path d g (i*n) + path d g' k := by rw [path_glue, add_assoc]
      simp only [hS, mem_ofPred_eq, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨x, ⟨h5, h6⟩, h7⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h5
        refine ⟨k, by rw [add_mul, one_mul] at h6; omega, ?_⟩
        simpa only [Near, add_assoc (i*n) k 1, h4] using h7
      · rintro ⟨k, h5, h6⟩
        refine ⟨i*n+k, ⟨by omega, by rw [add_mul, one_mul]; omega⟩, ?_⟩
        simpa only [Near, add_assoc (i*n) k 1, h4] using h6
    beta_reduce
    by_cases h5 : glue (i*n) (g, g') ∈ S
    · rw [indicator_of_mem h5, indicator_of_mem (h3.1 h5)]; rfl
    · rw [indicator_of_notMem h5, indicator_of_notMem (fun h6 => h5 (h3.2 h6))]
  rw [← integral_indicator_one hSm]
  change ∫ g, S.indicator (fun _ => (1:ℝ)) g ∂gaussLaw ≤ _
  rw [glue_integral (i*n) h1]
  have hi : Integrable (fun g => Real.exp (-(a*(z + path d g (i*n))^2))) gaussLaw := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun g => ?_)
    · exact (((((path_measurable d (i*n)).const_add z).pow_const 2).const_mul a).neg.exp
        ).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      have : 0 ≤ a*(z + path d g (i*n))^2 := by positivity
      linarith
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => integral_nonneg fun g' =>
    indicator_nonneg (fun _ _ => zero_le_one) _) (hi.const_mul c) (ae_of_all _ h2)).trans ?_
  rw [integral_const_mul, path_integral hd.le (i*n)
    (F := fun x => Real.exp (-(a*(z+x)^2))) (by fun_prop), exp_sq_integral ha,
    Real.sq_sqrt (by positivity)]
  push_cast
  rfl

/-! ### The sum over the blocks -/

theorem inv_sqrt_sum (R : ℕ) : ∑ i ∈ Finset.range R, (√((i:ℝ)+1))⁻¹ ≤ 2*√R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    push_cast
    have h1 : 0 < √((R:ℝ)+1) := by positivity
    have h2 : √(R:ℝ) ≤ √((R:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have h3 : √((R:ℝ)+1)*√((R:ℝ)+1) = R+1 := Real.mul_self_sqrt (by positivity)
    have h4 : √(R:ℝ)*√(R:ℝ) = R := Real.mul_self_sqrt (by positivity)
    have h5 : (√((R:ℝ)+1))⁻¹ * √((R:ℝ)+1) = 1 := inv_mul_cancel₀ h1.ne'
    refine le_of_mul_le_mul_right ?_ h1
    nlinarith [sq_nonneg (√((R:ℝ)+1) - √(R:ℝ))]

/-- The sum of the bounds of `visit_block` with a = 1/2v. -/
theorem visit_sum {R : ℕ} (y : ℝ) :
    ∑ i ∈ Finset.range R, (√((i:ℝ)+1))⁻¹ * Real.exp (-(y^2/(2*((i:ℝ)+1)))) ≤
      2*√R*Real.exp (-(y^2/(2*R))) := by
  refine (Finset.sum_le_sum (g := fun i : ℕ => (√((i:ℝ)+1))⁻¹ * Real.exp (-(y^2/(2*R))))
    fun i hi => ?_).trans ?_
  · have h1 : (i:ℝ)+1 ≤ R := by exact_mod_cast Finset.mem_range.1 hi
    gcongr
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (inv_sqrt_sum R) (Real.exp_nonneg _)

/-- Lemma D(a) for contacts. -/
theorem visit_zero (hd : 0 < d) (hn : 0 < n) (i : ℕ) (z : ℝ) :
    gaussLaw.real {g | ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near 0 (fun x => z + path d g x) x} ≤
      2*((√((i:ℝ)+1))⁻¹ * Real.exp (-((z/√(n*d))^2/(2*((i:ℝ)+1))))) := by
  have hv : 0 < n*d := by positivity
  refine (visit_block hd hn (r := 0) (a := 1/(2*(n*d))) (c := 2) (by positivity)
    (fun y => le_of_eq ?_) i z).trans (le_of_eq ?_)
  · rw [sub_zero, max_eq_left (abs_nonneg y), sq_abs]; congr 2; ring
  · have h1 : 1+2*(1/(2*(n*d)))*(i*n*d) = (i:ℝ)+1 := by field_simp; ring
    rw [h1, div_pow, Real.sq_sqrt hv.le]
    congr 4; field_simp

/-- Lemma D(a) for near cells. -/
theorem visit_near (hd : 0 < d) (hn : 0 < n) (hr1 : r ≤ √(n*d)) (i : ℕ) (z : ℝ) :
    gaussLaw.real {g | ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near r (fun x => z + path d g x) x} ≤
      5*((√((i:ℝ)+1))⁻¹ * Real.exp (-((z/√(n*d))^2/(4*((i:ℝ)+1))))) := by
  have hv : 0 < n*d := by positivity
  have hw : 0 < √(n*d) := by positivity
  have hw2 : √(n*d)^2 = n*d := Real.sq_sqrt hv.le
  refine (visit_block hd hn (a := 1/(4*(n*d))) (c := 2*Real.exp (1/2)) (by positivity)
    (fun y => ?_) i z).trans ?_
  · rw [mul_assoc, ← Real.exp_add]
    gcongr
    have h1 : y^2/2 - n*d ≤ (max (|y|-r) 0)^2 := by
      have h2 : |y| - √(n*d) ≤ max (|y|-r) 0 := (by linarith : _ ≤ |y|-r).trans (le_max_left _ _)
      rcases le_total (|y|) (√(n*d)) with h3 | h3
      · have := pow_le_pow_left₀ (abs_nonneg y) h3 2
        rw [sq_abs, hw2] at this
        nlinarith [sq_nonneg (max (|y|-r) 0), sq_nonneg y]
      · have := pow_le_pow_left₀ (sub_nonneg.2 h3) h2 2
        nlinarith [sq_nonneg (|y| - 2*√(n*d)), sq_abs y]
    calc -(max (|y|-r) 0)^2/(2*(n*d)) ≤ -(y^2/2 - n*d)/(2*(n*d)) := by gcongr
      _ = _ := by field_simp; ring
  · have h1 : 1+2*(1/(4*(n*d)))*(i*n*d) = 1+(i:ℝ)/2 := by field_simp; ring
    rw [h1]
    have h2 : ((i:ℝ)+1)/2 ≤ 1+(i:ℝ)/2 := by linarith
    have h3 : 1+(i:ℝ)/2 ≤ (i:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have h4 : (√(1+(i:ℝ)/2))⁻¹ ≤ √2*(√((i:ℝ)+1))⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul zero_le_two]
      refine Real.sqrt_le_sqrt ?_
      rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact h2
    have h5 : Real.exp (-(1/(4*(n*d))*z^2/(1+(i:ℝ)/2))) ≤
        Real.exp (-((z/√(n*d))^2/(4*((i:ℝ)+1)))) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, div_pow, hw2]
      calc z^2/(n*d)/(4*((i:ℝ)+1)) ≤ z^2/(n*d)/(4*(1+(i:ℝ)/2)) := by gcongr
        _ = _ := by field_simp
    have h6 : 2*Real.exp (1/2)*√2 ≤ 5 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.exp_natCast_mul]
      have := Real.exp_one_lt_d9
      norm_num
      linarith
    calc _ ≤ 2*Real.exp (1/2)*(√2*(√((i:ℝ)+1))⁻¹ *
          Real.exp (-((z/√(n*d))^2/(4*((i:ℝ)+1))))) := by gcongr
      _ = 2*Real.exp (1/2)*√2*((√((i:ℝ)+1))⁻¹ *
          Real.exp (-((z/√(n*d))^2/(4*((i:ℝ)+1))))) := by ring
      _ ≤ _ := by gcongr

theorem card_filter_mean {ι : Type*} (S : Finset ι) (E : ι → Set (ℕ → ℝ))
    (hE : ∀ i ∈ S, MeasurableSet (E i)) [∀ g, DecidablePred fun i => g ∈ E i] :
    Integrable (fun g => ((S.filter fun i => g ∈ E i).card : ℝ)) gaussLaw ∧
      ∫ g, ((S.filter fun i => g ∈ E i).card : ℝ) ∂gaussLaw = ∑ i ∈ S, gaussLaw.real (E i) := by
  have h1 (g : ℕ → ℝ) : ((S.filter fun i => g ∈ E i).card : ℝ) =
      ∑ i ∈ S, (E i).indicator (fun _ => (1:ℝ)) g := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g ∈ E i <;> simp [h]
  have h2 (i) (hi : i ∈ S) : Integrable ((E i).indicator fun _ => (1:ℝ)) gaussLaw :=
    (integrable_const _).indicator (hE i hi)
  simp only [h1]
  refine ⟨integrable_finsetSum _ h2, ?_⟩
  rw [integral_finsetSum _ h2]
  exact Finset.sum_congr rfl fun i hi => integral_indicator_one (hE i hi)

/-- x²/4 is above |x| - 1. -/
theorem exp_quarter (x : ℝ) : Real.exp (-(x^2/4)) ≤ Real.exp 1 * Real.exp (-|x|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (|x| - 2), sq_abs x]

/-- **(4.1)**: the mean number of blocks J' with a near cell. -/
theorem lemV : LemV := by
  classical
  intro N R p j σ d δ z hN hR hp hj hσ hd hδ hδ1
  have hpj : (0:ℝ) < p*j := by positivity
  have hd0 : 0 < d := pos_of_mul_pos_right (hd ▸ hσ) hpj.le
  obtain ⟨n, hn⟩ : ∃ n, n = N*p*j := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  have hnd : (n:ℝ)*d = N*σ := by rw [hn, ← hd]; push_cast; ring
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hv : 0 < (n:ℝ)*d := by positivity
  have hτ : √(R*N*σ) = √R*√(n*d) := by rw [hnd, ← Real.sqrt_mul hR0.le]; congr 1; ring
  have hr : 2*δ*√(R*N*σ) ≤ √(n*d) := by
    rw [hτ]
    have h1 : 2*δ*√R ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hδ1; linarith
    calc 2*δ*(√R*√(n*d)) = 2*δ*√R*√(n*d) := by ring
      _ ≤ 1*√(n*d) := by gcongr
      _ = _ := one_mul _
  rw [← hn]
  set r := 2*δ*√(R*N*σ) with hr'
  have h1 := (card_filter_mean (Finset.range R) (fun i => {g | ∃ x ∈ Finset.Ico (i*n) ((i+1)*n),
    Near r (fun x => z + path d g x) x}) fun i _ => visit_measurable d r z _).2
  have h2 : ∫ g, XV d r R n g z ∂gaussLaw = √(n*d) * ∑ i ∈ Finset.range R, gaussLaw.real
      {g | ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near r (fun x => z + path d g x) x} := by
    rw [← h1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [XV, mem_ofPred_eq]
  rw [h2, hτ]
  set w := √(n*d) with hw
  have hw0 : 0 < w := by positivity
  have h3 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.range R) =>
    visit_near hd0 hn0 hr i z)
  rw [← Finset.mul_sum] at h3
  have h4 := visit_sum (R := R) (z/w/√2)
  have h5 (t : ℝ) : (z/w/√2)^2/(2*t) = (z/w)^2/(4*t) := by
    rw [div_pow (z/w), Real.sq_sqrt zero_le_two, div_div]; congr 1; ring
  simp only [h5] at h4
  have h6 : (z/w)^2/(4*R) = (z/(√R*w))^2/4 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hR0.le]; field_simp
  rw [h6] at h4
  have h7 : |z/(√R*w)| = |z|/(√R*w) := by rw [abs_div, abs_of_pos (by positivity : 0 < √R*w)]
  have h8 := exp_quarter (z/(√R*w))
  rw [h7] at h8
  have h9 := Real.exp_one_lt_d9
  calc _ ≤ w*(5*(2*√R*(Real.exp 1*Real.exp (-(|z|/(√R*w)))))) := by
        gcongr
        exact h3.trans (by gcongr; exact h4.trans (by gcongr))
    _ = 10*Real.exp 1*(√R*w*Real.exp (-(|z|/(√R*w)))) := by ring
    _ ≤ 28*(√R*w*Real.exp (-(|z|/(√R*w)))) := by gcongr; linarith
    _ = _ := by ring

end OracleCount.PriceLimit
