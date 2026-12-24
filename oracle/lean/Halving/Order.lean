module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # Two-sided bounds for a law on a grid

A law ν on [0,∞) is compared with weights on the grid dℕ, through the means of all monotone
functions (`Lo`, `Up`). One step ν ↦ law of (a - Y² + G' + G'')⁺ is done on lists of natural
numbers (`stepLo`, `stepUp`), and so is the mean after a last step (`fin_lo`, `fin_up`). -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Halving

/-! ### Lists -/

/-- The unit of all masses. -/
def M : ℕ := 1099511627776

def dot : List ℕ → List ℕ → ℕ
  | a::c, x::f => a*x + dot c f
  | _, _ => 0

def corr (c : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x::f => dot c (x::f) :: corr c f

def total : List ℕ → ℕ
  | [] => 0
  | a::c => a + total c

def steps : ℕ → List ℕ → List ℕ
  | a, [] => [a]
  | a, b::l => (a-b) :: steps b l

def sums : ℕ → List ℕ → List ℕ
  | a, [] => [a]
  | a, x::l => a :: sums (a+x) l

/-- The noise table with zeros in front. -/
def pad (c F : List ℕ) (s : ℕ) : List ℕ :=
  (List.replicate (2*(c.length-1)) 0 ++ F).take (s + 4*(c.length-1))

def tails (s : ℕ) (F c : List ℕ) : List ℕ :=
  ((corr c (corr c (pad c F s))).take (s + 2*(c.length-1))).reverse

/-- The next weights. -/
def next (s : ℕ) (F c : List ℕ) : List ℕ := steps (total c*total c*M) (tails s F c)

/-- The mean after the last step. -/
def fin (s : ℕ) (F c : List ℕ) : ℕ :=
  dot c (corr c (((sums 0 F).drop s).take (2*c.length)))

/-- The mean of φ under the weights c. -/
def wsum (c : List ℕ) (φ : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range c.length, (c.getD i 0 : ℝ) * φ i

theorem wsum_cons (a : ℕ) (c : List ℕ) (φ : ℕ → ℝ) :
    wsum (a::c) φ = a*φ 0 + wsum c fun i => φ (i+1) := by
  rw [wsum, List.length_cons, Finset.sum_range_succ', add_comm]; rfl

theorem wsum_nil (φ : ℕ → ℝ) : wsum [] φ = 0 := by simp [wsum]

theorem wsum_mono {c : List ℕ} {φ ψ : ℕ → ℝ} (h : ∀ i < c.length, φ i ≤ ψ i) :
    wsum c φ ≤ wsum c ψ :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (Finset.mem_range.1 hi)) (by positivity)

theorem wsum_mul (c : List ℕ) (φ : ℕ → ℝ) (r : ℝ) : wsum c (fun i => r*φ i) = r*wsum c φ := by
  rw [wsum, wsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

theorem wsum_const (c : List ℕ) (r : ℝ) : wsum c (fun _ => r) = total c*r := by
  induction c with
  | nil => simp [wsum_nil, total]
  | cons a c ih => rw [wsum_cons, ih, total]; push_cast; ring

theorem dot_eq (c F : List ℕ) : (dot c F : ℝ) = wsum c fun i => (F.getD i 0 : ℝ) := by
  induction c generalizing F with
  | nil => simp [dot, wsum_nil]
  | cons a c ih =>
    cases F with
    | nil => simp [dot, wsum]
    | cons x F => rw [dot, wsum_cons]; push_cast; rw [ih]; simp

theorem corr_length (c F : List ℕ) : (corr c F).length = F.length := by
  induction F with
  | nil => rfl
  | cons x F ih => rw [corr, List.length_cons, ih, List.length_cons]

theorem corr_get (c F : List ℕ) (z : ℕ) :
    ((corr c F).getD z 0 : ℝ) = wsum c fun i => (F.getD (z+i) 0 : ℝ) := by
  induction F generalizing z with
  | nil => simp [corr, wsum]
  | cons x F ih =>
    cases z with
    | zero => rw [corr, List.getD_cons_zero, dot_eq]; simp
    | succ z =>
      rw [corr, List.getD_cons_succ, ih]
      congr 1; funext i
      rw [show z+1+i = (z+i)+1 by ring, List.getD_cons_succ]

theorem steps_length (a : ℕ) (l : List ℕ) : (steps a l).length = l.length+1 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [steps, List.length_cons, ih, List.length_cons]

theorem steps_total (a : ℕ) (l : List ℕ) (h0 : ∀ i < l.length, l.getD i 0 ≤ (a::l).getD i 0) :
    total (steps a l) = a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have h1 : b ≤ a := h0 0 (by simp)
    rw [steps, total, ih b fun i hi => h0 (i+1) (by simpa using hi)]
    omega

/-- Summation by parts. -/
theorem steps_sum (a : ℕ) (l : List ℕ) (h0 : ∀ i < l.length, l.getD i 0 ≤ (a::l).getD i 0)
    (φ : ℕ → ℝ) : wsum (steps a l) φ = a*φ 0 +
      ∑ v ∈ Finset.range l.length, (l.getD v 0 : ℝ)*(φ (v+1) - φ v) := by
  induction l generalizing a φ with
  | nil => simp [steps, wsum]
  | cons b l ih =>
    have h1 : b ≤ a := h0 0 (by simp)
    rw [steps, wsum_cons, ih b fun i hi => h0 (i+1) (by simpa using hi),
      List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    push_cast [Nat.cast_sub h1]
    ring

theorem sums_get (a : ℕ) (l : List ℕ) (x : ℕ) (hx : x ≤ l.length) :
    (sums a l).getD x 0 = a + ∑ k ∈ Finset.range x, l.getD k 0 := by
  induction l generalizing a x with
  | nil => rw [Nat.le_zero.1 hx]; simp [sums]
  | cons b l ih =>
    cases x with
    | zero => simp [sums]
    | succ x =>
      rw [sums, List.getD_cons_succ, ih _ _ (by simpa using hx), Finset.sum_range_succ']
      simp; ring

/-! ### Layers -/

variable {φ : ℝ → ℝ} {d g : ℝ}

theorem layer_lo (hφ : Monotone φ) (hd : 0 ≤ d) (hg : 0 ≤ g) (V : ℕ) :
    φ 0 + ∑ v ∈ Finset.range V, (if ((v+1:ℕ):ℝ)*d ≤ g then φ ((v+1:ℕ)*d) - φ (v*d) else 0) ≤
      φ (min g (V*d)) := by
  induction V with
  | zero => simp [min_eq_right hg]
  | succ V ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    split_ifs with h
    · have h1 : (V:ℝ)*d ≤ g := le_trans (by push_cast; nlinarith) h
      rw [min_eq_right h1] at ih
      rw [min_eq_right h]; linarith
    · rw [add_zero]
      refine ih.trans (hφ (min_le_min_left _ ?_)); push_cast; nlinarith

theorem layer_up (hφ : Monotone φ) (hg : 0 ≤ g) (V : ℕ) :
    φ (min g (V*d)) ≤ φ 0 +
      ∑ v ∈ Finset.range V, (if (v:ℝ)*d < g then φ ((v+1:ℕ)*d) - φ (v*d) else 0) := by
  induction V with
  | zero => simp [min_eq_right hg]
  | succ V ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    split_ifs with h
    · rw [min_eq_right h.le] at ih
      have := hφ (min_le_right g (((V+1:ℕ):ℝ)*d))
      linarith
    · rw [add_zero]
      push Not at h
      rw [min_eq_left h] at ih
      exact (hφ (min_le_left _ _)).trans ih

/-! ### Laws -/

def Supp (ν : Measure ℝ) (K : ℝ) : Prop := ∀ᵐ g ∂ν, 0 ≤ g ∧ g ≤ K

/-- The weights are below the law. -/
def Lo (d : ℝ) (ν : Measure ℝ) (c : List ℕ) : Prop := ∀ φ : ℝ → ℝ, Monotone φ →
  wsum c (fun i => φ (i*d)) ≤ total c * ∫ g, φ g ∂ν

/-- The weights are above the law. -/
def Up (d : ℝ) (ν : Measure ℝ) (c : List ℕ) : Prop := ∀ φ : ℝ → ℝ, Monotone φ →
  total c * ∫ g, φ g ∂ν ≤ wsum c (fun i => φ (i*d))

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ} {c F : List ℕ}

theorem Supp.int (h : Supp ν K) (hφ : Monotone φ) : Integrable φ ν := by
  refine (integrable_const (max |φ 0| |φ K|)).mono' hφ.measurable.aestronglyMeasurable ?_
  filter_upwards [h] with g hg
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (hφ hg.1) (hφ hg.2)

omit [IsProbabilityMeasure ν] in
theorem Supp.prod (h : Supp ν K) : ∀ᵐ q ∂ν.prod ν, 0 ≤ q.1+q.2 ∧ q.1+q.2 ≤ K+K := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
    with q h1 h2
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem Supp.int2 (h : Supp ν K) (hφ : Monotone φ) :
    Integrable (fun q : ℝ × ℝ => φ (q.1+q.2)) (ν.prod ν) := by
  refine (integrable_const (max |φ 0| |φ (K+K)|)).mono'
    (hφ.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable ?_
  filter_upwards [h.prod] with q hq
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (hφ hq.1) (hφ hq.2)

theorem shift_mono (hφ : Monotone φ) (g : ℝ) : Monotone fun u => φ (g+u) :=
  fun _ _ h => hφ (by linarith)

theorem mean_mono (h : Supp ν K) (hφ : Monotone φ) : Monotone fun g => ∫ u, φ (g+u) ∂ν :=
  fun g g' hg => integral_mono (h.int (shift_mono hφ g)) (h.int (shift_mono hφ g'))
    fun u => hφ (by linarith)

theorem Lo.two (hc : Lo d ν c) (h : Supp ν K) (hφ : Monotone φ) :
    wsum c (fun i => wsum c fun j => φ (i*d + j*d)) ≤
      (total c*total c : ℝ) * ∫ q : ℝ × ℝ, φ (q.1+q.2) ∂ν.prod ν := by
  rw [integral_prod _ (h.int2 hφ), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc _ (mean_mono h hφ)) (by positivity))
  rw [← wsum_mul]
  exact wsum_mono fun i _ => hc _ (shift_mono hφ _)

theorem Up.two (hc : Up d ν c) (h : Supp ν K) (hφ : Monotone φ) :
    (total c*total c : ℝ) * ∫ q : ℝ × ℝ, φ (q.1+q.2) ∂ν.prod ν ≤
      wsum c (fun i => wsum c fun j => φ (i*d + j*d)) := by
  rw [integral_prod _ (h.int2 hφ), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hc _ (mean_mono h hφ)) (by positivity)).trans ?_
  rw [← wsum_mul]
  exact wsum_mono fun i _ => hc _ (shift_mono hφ _)

/-! ### One step -/

/-- The distribution function of Y². -/
def chi (t : ℝ) : ℝ := (gaussianReal 0 1).real {y | y^2 ≤ t}

theorem chi_mono : Monotone chi := fun _ _ h =>
  measureReal_mono (fun _ hy => le_trans hy h) (measure_ne_top _ _)

theorem chi_nonneg (t : ℝ) : 0 ≤ chi t := measureReal_nonneg

theorem chi_zero {t : ℝ} (ht : t ≤ 0) : chi t = 0 := by
  refine le_antisymm ((chi_mono ht).trans ?_) (chi_nonneg t)
  have e : {y : ℝ | y^2 ≤ 0} = {0} := by
    ext y; exact ⟨fun h => (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h (sq_nonneg y)),
      fun h => by rw [mem_singleton_iff.1 h]; simp⟩
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [chi, e, measureReal_def, measure_singleton]; rfl

/-- The law of (a - Y² + G' + G'')⁺. -/
def stepLaw (a : ℝ) (ν : Measure ℝ) : Measure ℝ := ((ν.prod ν).prod (gaussianReal 0 1)).map
  fun q => max 0 (a - q.2^2 + q.1.1 + q.1.2)

variable {a t : ℝ}

theorem step_meas (a : ℝ) :
    Measurable fun q : (ℝ × ℝ) × ℝ => max 0 (a - q.2^2 + q.1.1 + q.1.2) := by fun_prop

instance : IsProbabilityMeasure (stepLaw a ν) :=
  (Measure.isProbabilityMeasure_map_iff (step_meas a).aemeasurable).2 inferInstance

omit [IsProbabilityMeasure ν] in
theorem step_real {E : Set ℝ} (hE : MeasurableSet E) : (stepLaw a ν).real E =
    ∫ q : ℝ × ℝ, (gaussianReal 0 1).real {y | max 0 (a - y^2 + q.1 + q.2) ∈ E} ∂ν.prod ν := by
  have h1 := step_meas a hE
  rw [measureReal_def, stepLaw, Measure.map_apply (step_meas a) hE, Measure.prod_apply h1,
    ← integral_toReal (measurable_measure_prodMk_left h1).aemeasurable
      (ae_of_all _ fun q => measure_lt_top _ _)]
  rfl

omit [IsProbabilityMeasure ν] in
theorem tail_lo (h : 0 < t) : (stepLaw a ν).real {g | t ≤ g} =
    ∫ q : ℝ × ℝ, chi (a-t+(q.1+q.2)) ∂ν.prod ν := by
  rw [step_real (E := {g | t ≤ g}) measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change (gaussianReal 0 1).real _ = (gaussianReal 0 1).real _
  congr 1; ext y
  change t ≤ max 0 _ ↔ y^2 ≤ _
  rw [le_max_iff]
  exact ⟨fun h' => h'.elim (fun h' => absurd h (not_lt.2 h')) fun h' => by linarith,
    fun h' => .inr (by linarith)⟩

theorem tail_up (hν : Supp ν K) (h : 0 ≤ t) : (stepLaw a ν).real {g | t < g} ≤
    ∫ q : ℝ × ℝ, chi (a-t+(q.1+q.2)) ∂ν.prod ν := by
  rw [step_real (E := {g | t < g}) measurableSet_Ioi]
  refine integral_mono_of_nonneg (ae_of_all _ fun q => measureReal_nonneg)
    (hν.int2 (shift_mono chi_mono _)) (ae_of_all _ fun q => ?_)
  refine measureReal_mono (fun y hy => ?_) (measure_ne_top _ _)
  change t < max 0 _ at hy
  change y^2 ≤ _
  rcases lt_max_iff.1 hy with h' | h'
  · exact absurd h' (not_lt.2 h)
  · linarith

/-- A table of the noise: monotone and at most one. -/
structure Tab (F : List ℕ) : Prop where
  mono : ∀ k, k+1 < F.length → F.getD k 0 ≤ F.getD (k+1) 0
  le : ∀ k, F.getD k 0 ≤ M

theorem pad_get (c F : List ℕ) (s k : ℕ) (hk : k < s + 4*(c.length-1)) : (pad c F s).getD k 0 =
    if k < 2*(c.length-1) then 0 else F.getD (k-2*(c.length-1)) 0 := by
  rw [pad, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_append]
  split_ifs with h1 h2 h2
  · rw [List.getElem?_replicate]; split_ifs; rfl
  · simp at h1; omega
  · simp at h1; omega
  · rw [List.getD_eq_getElem?_getD]; simp

theorem tails_length (s : ℕ) (F c : List ℕ) (hF : s + 2*(c.length-1) ≤ F.length) :
    (tails s F c).length = s + 2*(c.length-1) := by
  rw [tails, List.length_reverse, List.length_take, corr_length, corr_length, pad,
    List.length_take, List.length_append, List.length_replicate]
  omega

/-- The entries of the tail list. -/
theorem tails_get (s : ℕ) (F c : List ℕ) (hF : s + 2*(c.length-1) ≤ F.length) (v : ℕ)
    (hv : v < s + 2*(c.length-1)) : ((tails s F c).getD v 0 : ℝ) =
      wsum c fun i => wsum c fun j =>
        ((pad c F s).getD (s + 2*(c.length-1) - 1 - v + i + j) 0 : ℝ) := by
  have hl := tails_length s F c hF
  have hl' : ((corr c (corr c (pad c F s))).take (s + 2*(c.length-1))).length =
      s + 2*(c.length-1) := by rw [tails, List.length_reverse] at hl; exact hl
  rw [tails, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hl']; exact hv), hl',
    List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, corr_get]
  simp only [corr_get]

theorem tails_anti {s : ℕ} (hT : Tab F) (hF : s + 2*(c.length-1) ≤ F.length) :
    ∀ i < (tails s F c).length,
      (tails s F c).getD i 0 ≤ (total c*total c*M :: tails s F c).getD i 0 := by
  intro i hi
  rw [tails_length s F c hF] at hi
  have hp (k : ℕ) : (pad c F s).getD k 0 ≤ M := by
    rcases lt_or_ge k (s + 4*(c.length-1)) with h | h
    · rw [pad_get c F s k h]; split_ifs
      · exact Nat.zero_le _
      · exact hT.le _
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [pad, List.length_take]; omega)]
      exact Nat.zero_le _
  have : ((tails s F c).getD i 0 : ℝ) ≤ ((total c*total c*M :: tails s F c).getD i 0 : ℕ) := by
    cases i with
    | zero =>
      rw [tails_get s F c hF 0 hi, List.getD_cons_zero]
      calc _ ≤ wsum c fun _ => wsum c fun _ => (M:ℝ) :=
            wsum_mono fun i _ => wsum_mono fun j _ => by exact_mod_cast hp _
        _ = _ := by rw [wsum_const, wsum_const]; push_cast; ring
    | succ i =>
      rw [tails_get s F c hF _ hi, List.getD_cons_succ, tails_get s F c hF i (by omega)]
      refine wsum_mono fun k hk => wsum_mono fun j hj => ?_
      rw [show s + 2*(c.length-1) - 1 - i + k + j = s + 2*(c.length-1) - 1 - (i+1) + k + j + 1 by omega]
      set z := s + 2*(c.length-1) - 1 - (i+1) + k + j with hz
      have hz' : z+1 < s + 4*(c.length-1) := by omega
      rw [pad_get c F s z (by omega), pad_get c F s (z+1) hz']
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact_mod_cast Nat.zero_le _
      · omega
      · rw [show z+1-2*(c.length-1) = z-2*(c.length-1)+1 by omega]
        exact_mod_cast hT.mono _ (by omega)
  exact_mod_cast this

theorem next_total {s : ℕ} (hT : Tab F) (hF : s + 2*(c.length-1) ≤ F.length) :
    total (next s F c) = total c*total c*M := steps_total _ _ (tails_anti hT hF)

theorem next_length {s : ℕ} (hF : s + 2*(c.length-1) ≤ F.length) :
    (next s F c).length = s + 2*(c.length-1) + 1 := by rw [next, steps_length, tails_length _ _ _ hF]

private theorem ite_int (V : ℕ) (p : ℕ → ℝ → Prop) [∀ v g, Decidable (p v g)] (r : ℕ → ℝ)
    (hp : ∀ v, MeasurableSet {g | p v g}) (z : ℝ) :
    Integrable (fun g => z + ∑ v ∈ Finset.range V, (if p v g then r v else 0)) ν ∧
    ∫ g, z + ∑ v ∈ Finset.range V, (if p v g then r v else 0) ∂ν =
      z + ∑ v ∈ Finset.range V, ν.real {g | p v g} * r v := by
  have e (v : ℕ) : (fun g => if p v g then r v else 0) = {g | p v g}.indicator fun _ => r v := by
    funext g; rw [indicator_apply]; rfl
  have h1 (v : ℕ) : Integrable (fun g => if p v g then r v else 0) ν := by
    rw [e]; exact (integrable_const _).indicator (hp v)
  refine ⟨(integrable_const _).add (integrable_finsetSum _ fun v _ => h1 v), ?_⟩
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun v _ => h1 v),
    integral_finsetSum _ fun v _ => h1 v]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [e, integral_indicator_const _ (hp v), smul_eq_mul]

theorem Lo.step {s : ℕ} (hc : Lo d ν c) (h : Supp ν K) (hd : 0 < d) (hT : Tab F)
    (hF : s + 2*(c.length-1) ≤ F.length) (hl : ∀ k < F.length, (F.getD k 0 : ℝ) ≤ M*chi (k*d))
    {K' : ℝ} (h' : Supp (stepLaw (s*d) ν) K') : Lo d (stepLaw (s*d) ν) (next s F c) := by
  intro φ hφ
  set V := s + 2*(c.length-1) with hV
  rw [next_total hT hF, next, steps_sum _ _ (tails_anti hT hF), tails_length _ _ _ hF, ← hV]
  obtain ⟨i1, i2⟩ := ite_int (ν := stepLaw (s*d) ν) V (fun v g => ((v+1:ℕ):ℝ)*d ≤ g)
    (fun v => φ ((v+1:ℕ)*d) - φ (v*d)) (fun v => measurableSet_Ici) (φ 0)
  have h1 := integral_mono_ae i1 (h'.int hφ) (by
    filter_upwards [h'] with g hg
    exact (layer_lo hφ hd.le hg.1 V).trans (hφ (min_le_left _ _)))
  rw [i2] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [mul_add, Finset.mul_sum, Nat.cast_zero, zero_mul]
  refine add_le_add (by push_cast; exact le_rfl) (Finset.sum_le_sum fun v hv => ?_)
  have hv := Finset.mem_range.1 hv
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hφ (by push_cast; nlinarith)))
  rw [tails_get s F c hF v hv, tail_lo (by positivity)]
  have h2 := hc.two h (shift_mono (chi_mono) (s*d - (v+1:ℕ)*d))
  push_cast at h2 ⊢
  refine le_trans ?_ (le_of_le_of_eq (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)) (by ring))
  rw [← wsum_mul]
  refine wsum_mono fun i hi => ?_
  rw [← wsum_mul]
  refine wsum_mono fun j hj => ?_
  rw [pad_get c F s _ (by omega)]
  split_ifs with h3
  · simpa using mul_nonneg (Nat.cast_nonneg M) (chi_nonneg _)
  · refine (hl _ (by omega)).trans (mul_le_mul_of_nonneg_left (chi_mono (le_of_eq ?_)) (by positivity))
    have : ((V - 1 - v + i + j - 2*(c.length-1) : ℕ) : ℝ) = s - (v+1) + i + j := by
      have h4 : (V - 1 - v + i + j - 2*(c.length-1)) + (v+1) = s + i + j := by omega
      have h5 : (((V - 1 - v + i + j - 2*(c.length-1)) + (v+1) : ℕ):ℝ) = (s+i+j:ℕ) := by rw [h4]
      push_cast at h5; linarith
    rw [this]; ring

theorem Up.step {s : ℕ} (hc : Up d ν c) (h : Supp ν K) (hK : K ≤ (c.length-1:ℕ)*d) (hd : 0 < d)
    (hT : Tab F) (hF : s + 2*(c.length-1) ≤ F.length)
    (hl : ∀ k < F.length, M*chi ((k+1:ℕ)*d) ≤ (F.getD k 0 : ℝ)) :
    Supp (stepLaw (s*d) ν) (((next s F c).length-1:ℕ)*d) ∧ Up d (stepLaw (s*d) ν) (next s F c) := by
  set V := s + 2*(c.length-1) with hV
  have h' : Supp (stepLaw (s*d) ν) (V*d) := by
    rw [Supp, stepLaw, ae_map_iff (step_meas _).aemeasurable measurableSet_Icc]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.prod] with q hq
    refine ⟨le_max_left _ _, max_le (by positivity) ?_⟩
    have : (V:ℝ)*d = s*d + ((c.length-1:ℕ)*d + (c.length-1:ℕ)*d) := by rw [hV]; push_cast; ring
    linarith [sq_nonneg q.2, hq.2]
  rw [next_length hF, Nat.add_sub_cancel]
  refine ⟨h', fun φ hφ => ?_⟩
  rw [next_total hT hF, next, steps_sum _ _ (tails_anti hT hF), tails_length _ _ _ hF, ← hV]
  obtain ⟨i1, i2⟩ := ite_int (ν := stepLaw (s*d) ν) V (fun v g => (v:ℝ)*d < g)
    (fun v => φ ((v+1:ℕ)*d) - φ (v*d)) (fun v => measurableSet_Ioi) (φ 0)
  have h1 := integral_mono_ae (h'.int hφ) i1 (by
    filter_upwards [h'] with g hg
    have := layer_up hφ hg.1 V (d := d)
    rwa [min_eq_left hg.2] at this)
  rw [i2] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [mul_add, Finset.mul_sum, Nat.cast_zero, zero_mul]
  refine add_le_add (by push_cast; exact le_rfl) (Finset.sum_le_sum fun v hv => ?_)
  have hv := Finset.mem_range.1 hv
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hφ (by push_cast; nlinarith)))
  rw [tails_get s F c hF v hv]
  refine (mul_le_mul_of_nonneg_left (tail_up h (by positivity)) (by positivity)).trans ?_
  have h2 := hc.two h (shift_mono (chi_mono) (s*d - v*d))
  push_cast at h2 ⊢
  refine (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M))).trans ?_
  rw [← wsum_mul]
  refine wsum_mono fun i hi => ?_
  rw [← wsum_mul]
  refine wsum_mono fun j hj => ?_
  rw [pad_get c F s _ (by omega)]
  split_ifs with h3
  · have h4 : V + i + j ≤ v + 2*(c.length-1) := by omega
    have h5 : ((V + i + j : ℕ):ℝ) ≤ (v + 2*(c.length-1) : ℕ) := by exact_mod_cast h4
    rw [hV] at h5; push_cast at h5
    rw [chi_zero (by nlinarith)]; simp
  · refine le_trans (mul_le_mul_of_nonneg_left (chi_mono (le_of_eq ?_)) (by positivity)) (hl _ (by omega))
    have h4 : (V - 1 - v + i + j - 2*(c.length-1) + 1) + v = s + i + j := by omega
    have h5 : (((V - 1 - v + i + j - 2*(c.length-1) + 1) + v : ℕ):ℝ) = (s+i+j:ℕ) := by rw [h4]
    rw [Nat.cast_add] at h5
    rw [eq_sub_of_add_eq h5]; push_cast; ring

/-! ### The mean after the last step -/

/-- The mean of (t - Y²)⁺. -/
def psi (t : ℝ) : ℝ := ∫ y, max 0 (t - y^2) ∂gaussianReal 0 1

theorem psi_int (t : ℝ) : Integrable (fun y => max 0 (t - y^2)) (gaussianReal 0 1) := by
  refine (integrable_const |t|).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (by linarith [le_abs_self t, sq_nonneg y])

theorem psi_mono : Monotone psi := fun s t h =>
  integral_mono (psi_int s) (psi_int t) fun y => max_le_max le_rfl (by linarith)

theorem psi_lo (hd : 0 < d) (x : ℕ) : d * ∑ k ∈ Finset.range x, chi (k*d) ≤ psi (x*d) := by
  obtain ⟨i1, i2⟩ := ite_int (ν := gaussianReal 0 1) x
    (fun v y => ((v+1:ℕ):ℝ)*d ≤ max 0 (x*d - y^2)) (fun _ => d)
    (fun v => measurableSet_le measurable_const (by fun_prop)) 0
  have h1 := integral_mono i1 (psi_int (x*d)) fun y => by
    have := layer_lo monotone_id hd.le (le_max_left 0 (x*d - y^2)) x
    refine le_trans (le_of_eq ?_) (this.trans (min_le_left _ _))
    simp only [id]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · push_cast; ring
    · rfl
  rw [i2, zero_add] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv := Finset.mem_range.1 hv
  rw [mul_comm d, chi]
  congr 2; ext y
  have e : ((x-1-v:ℕ):ℝ) = x - (v+1:ℕ) := by
    have : (x-1-v)+(v+1) = x := by omega
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  have : 0 < ((v+1:ℕ):ℝ)*d := by positivity
  change y^2 ≤ _ ↔ _ ≤ max 0 _
  rw [e, le_max_iff]
  exact ⟨fun h => .inr (by linarith), fun h => h.elim (fun h => absurd this (not_lt.2 h))
    fun h => by linarith⟩

theorem psi_up (hd : 0 < d) (x : ℕ) : psi (x*d) ≤ d * ∑ k ∈ Finset.range x, chi ((k+1:ℕ)*d) := by
  obtain ⟨i1, i2⟩ := ite_int (ν := gaussianReal 0 1) x
    (fun v y => (v:ℝ)*d < max 0 (x*d - y^2)) (fun _ => d)
    (fun v => measurableSet_lt measurable_const (by fun_prop)) 0
  have h1 := integral_mono (psi_int (x*d)) i1 fun y => by
    have := layer_up monotone_id (le_max_left 0 (x*d - y^2)) x (d := d)
    rw [min_eq_left (max_le (by positivity) (by linarith [sq_nonneg y]))] at this
    refine this.trans (le_of_eq ?_)
    simp only [id]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · push_cast; ring
    · rfl
  rw [i2, zero_add] at h1
  refine h1.trans ?_
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  have hv := Finset.mem_range.1 hv
  rw [mul_comm d]
  refine mul_le_mul_of_nonneg_right (measureReal_mono (fun y hy => ?_) (measure_ne_top _ _)) hd.le
  have e : ((x-1-v:ℕ):ℝ) = x - (v+1:ℕ) := by
    have : (x-1-v)+(v+1) = x := by omega
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  have : 0 ≤ ((x-1-v:ℕ):ℝ)*d := by positivity
  change _ < max 0 _ at hy
  change y^2 ≤ _
  rcases lt_max_iff.1 hy with h | h
  · exact absurd h (not_lt.2 this)
  · rw [e] at h; linarith

theorem step_mean {K' : ℝ} (h' : Supp (stepLaw a ν) K') :
    ∫ g, g ∂stepLaw a ν = ∫ q : ℝ × ℝ, psi (a+(q.1+q.2)) ∂ν.prod ν := by
  have h1 : Integrable (fun g : ℝ => g) (stepLaw a ν) := h'.int monotone_id
  rw [stepLaw, integral_map (f := fun g : ℝ => g) (step_meas a).aemeasurable
    aestronglyMeasurable_id]
  rw [stepLaw] at h1
  replace h1 : Integrable (fun q : (ℝ × ℝ) × ℝ => max 0 (a - q.2^2 + q.1.1 + q.1.2))
    ((ν.prod ν).prod (gaussianReal 0 1)) := h1.comp_measurable (step_meas a)
  rw [integral_prod _ h1]
  refine integral_congr_ae (ae_of_all _ fun q => integral_congr_ae (ae_of_all _ fun y => ?_))
  change max 0 _ = max 0 _
  congr 1; ring

theorem fin_get (s : ℕ) (F c : List ℕ) (hF : s + 2*(c.length-1) ≤ F.length) :
    (fin s F c : ℝ) = wsum c fun i => wsum c fun j =>
      ∑ k ∈ Finset.range (s+i+j), (F.getD k 0 : ℝ) := by
  rw [fin, dot_eq]
  refine Finset.sum_congr rfl fun i hi => congrArg _ ?_
  beta_reduce
  rw [corr_get]
  refine Finset.sum_congr rfl fun j hj => congrArg _ ?_
  beta_reduce
  have hi := Finset.mem_range.1 hi
  have hj := Finset.mem_range.1 hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, sums_get _ _ _ (by omega), ← add_assoc]
  push_cast; simp

theorem fin_lo {s : ℕ} (hc : Lo d ν c) (h : Supp ν K) (hd : 0 < d)
    (hF : s + 2*(c.length-1) ≤ F.length) (hl : ∀ k < F.length, (F.getD k 0 : ℝ) ≤ M*chi (k*d))
    {K' : ℝ} (h' : Supp (stepLaw (s*d) ν) K') :
    d * fin s F c ≤ (total c*total c*M:ℕ) * ∫ g, g ∂stepLaw (s*d) ν := by
  rw [step_mean h', fin_get s F c hF, ← wsum_mul]
  have h2 := hc.two h (shift_mono psi_mono (s*d))
  push_cast
  refine le_trans ?_ (le_of_le_of_eq (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)) (by ring))
  rw [← wsum_mul]
  refine wsum_mono fun i hi => ?_
  rw [← wsum_mul, ← wsum_mul]
  refine wsum_mono fun j hj => ?_
  have h3 := psi_lo hd (s+i+j)
  rw [show s*d + (i*d+j*d) = ((s+i+j:ℕ):ℝ)*d by push_cast; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg M))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => hl k (by have := Finset.mem_range.1 hk; omega)

theorem fin_up {s : ℕ} (hc : Up d ν c) (h : Supp ν K) (hd : 0 < d)
    (hF : s + 2*(c.length-1) ≤ F.length)
    (hl : ∀ k < F.length, M*chi ((k+1:ℕ)*d) ≤ (F.getD k 0 : ℝ))
    {K' : ℝ} (h' : Supp (stepLaw (s*d) ν) K') :
    (total c*total c*M:ℕ) * ∫ g, g ∂stepLaw (s*d) ν ≤ d * fin s F c := by
  rw [step_mean h', fin_get s F c hF, ← wsum_mul]
  have h2 := hc.two h (shift_mono psi_mono (s*d))
  push_cast
  refine (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M))).trans ?_
  rw [← wsum_mul]
  refine wsum_mono fun i hi => ?_
  rw [← wsum_mul, ← wsum_mul]
  refine wsum_mono fun j hj => ?_
  have h3 := psi_up hd (s+i+j)
  rw [show s*d + (i*d+j*d) = ((s+i+j:ℕ):ℝ)*d by push_cast; ring]
  refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg M)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => hl k (by have := Finset.mem_range.1 hk; omega)

/-- The start for the lower bound: no gain. -/
theorem lo_start (h : Supp ν K) (d : ℝ) : Lo d ν [1] := by
  intro φ hφ
  have h1 := integral_mono_ae (integrable_const (φ 0)) (h.int hφ)
    (by filter_upwards [h] with g hg using hφ hg.1)
  simpa [wsum, total] using h1

/-- The start for the upper bound: a gain of one step. -/
theorem up_start (h : Supp ν K) (hK : K ≤ d) : Up d ν [0, 1] := by
  intro φ hφ
  have h1 := integral_mono_ae (h.int hφ) (integrable_const (φ d))
    (by filter_upwards [h] with g hg using hφ (hg.2.trans hK))
  simpa [wsum, total, Finset.sum_range_succ] using h1

end OracleCount.Halving
