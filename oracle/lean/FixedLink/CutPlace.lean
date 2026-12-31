import FixedLink.EmptyBin
import Mathlib.Tactic

/-! # Where a best partition cuts

Let f be a density in H¹[0,1] that is not constant, and let t be a best choice of cuts
0 = t 0 ≤ … ≤ t k = 1 for f itself, with the averages of f as heights. Empty bins are allowed.

* `square_cuts`: for the squared error every bin of t has positive width, neighbouring heights
  differ, and f at a cut is the mean of the two neighbouring heights.
* `log_cuts`: the same for the Kullback-Leibler loss with the logarithmic mean. All heights are
  positive.

`FixedLink/Exists.lean` shows that best choices of cuts exist. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open GeneralPilot
variable {k : ℕ} {f φ : ℝ → ℝ} {t : Fin (k+1) → ℝ}

/-! ### The two losses -/

theorem h1_cont (h : H1Density f) : ContinuousOn f (uIcc 0 1) := h.ac.continuousOn

/-- The squared error of any histogram, empty bins allowed. -/
theorem step_loss (h : H1Density f) (ht : t ∈ Cuts k 0) (c : Fin k → ℝ) :
    loss f (step t c) = ∑ i, (c i^2 * width t i - 2 * (c i * mass f t i)) +
      ∫ x in (0:ℝ)..1, f x^2 := by
  have hc := h1_cont h
  have h2 : IntervalIntegrable (fun x => step t c x^2) volume 0 1 := by
    simp_rw [sq,step_mul]
    exact int_sum fun i _ => integrable_ind ((step_int t c).const_mul _)
  have h3 : IntervalIntegrable (fun x => step t c x * f x) volume 0 1 := by
    simp_rw [step_mul]
    exact int_sum fun i _ => integrable_ind (hc.intervalIntegrable.const_mul _)
  have h4 : IntervalIntegrable (fun x => f x^2) volume 0 1 := (hc.pow 2).intervalIntegrable
  have e : loss f (step t c) = (∫ x in (0:ℝ)..1, step t c x^2) -
      2 * (∫ x in (0:ℝ)..1, step t c x * f x) + ∫ x in (0:ℝ)..1, f x^2 := by
    rw [loss,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub h2
      (h3.const_mul 2),← intervalIntegral.integral_add (h2.sub (h3.const_mul 2)) h4]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [e,integral_step_sq le_rfl ht,integral_step_mul le_rfl ht c hc.intervalIntegrable,
    Finset.sum_sub_distrib,Finset.mul_sum]
  rfl

theorem width_zero {i : Fin k} (h : width t i = 0) : mass f t i = 0 := by
  have : t i.succ = t i.castSucc := sub_eq_zero.1 h
  rw [mass,this,intervalIntegral.integral_same]

theorem average_loss' (h : H1Density f) (ht : t ∈ Cuts k 0) :
    loss f (average f t) = (∫ x in (0:ℝ)..1, f x^2) - gain (fun x => x^2) f t := by
  rw [average,step_loss h ht,gain,add_comm,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (height f t i)^2 * width t i - 2*(height f t i * mass f t i) = -(width t i * height f t i^2)
  by_cases hw : width t i = 0
  · rw [hw,width_zero hw]; ring
  · have : mass f t i = height f t i * width t i := by rw [height]; field_simp
    rw [this]; ring

/-- The averages are the best heights, also when bins are empty. -/
theorem average_min (h : H1Density f) (ht : t ∈ Cuts k 0) (c : Fin k → ℝ) :
    loss f (average f t) ≤ loss f (step t c) := by
  rw [average,step_loss h ht,step_loss h ht]
  refine add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
  change (height f t i)^2 * width t i - 2*(height f t i * mass f t i) ≤ _
  by_cases hw : width t i = 0
  · rw [hw,width_zero hw]; simp
  · have hp : 0 ≤ width t i := ht.2.2 i
    have : mass f t i = height f t i * width t i := by rw [height]; field_simp
    rw [this]
    linarith [mul_nonneg hp (sq_nonneg (c i - height f t i))]

theorem average_kl (h : H1Density f) (ht : t ∈ Cuts k 0) :
    kl f (average f t) = (∫ x in (0:ℝ)..1, f x * Real.log (f x)) - gain ent f t := by
  have hc := h1_cont h
  have h1 : IntervalIntegrable (fun x => f x * Real.log (f x)) volume 0 1 :=
    (Real.continuous_mul_log.comp_continuousOn hc).intervalIntegrable
  let c := fun i => Real.log (height f t i)
  have h2 : IntervalIntegrable (fun x => step t c x * f x) volume 0 1 := by
    simp_rw [step_mul]
    exact int_sum fun i _ => integrable_ind (hc.intervalIntegrable.const_mul _)
  have h3 : gain ent f t = ∫ x in (0:ℝ)..1, step t c x * f x := by
    rw [integral_step_mul le_rfl ht c hc.intervalIntegrable,gain]
    refine Finset.sum_congr rfl fun i _ => ?_
    change width t i * (height f t i * c i) = c i * mass f t i
    by_cases hw : width t i = 0
    · rw [hw,width_zero hw]; ring
    · have : mass f t i = height f t i * width t i := by rw [height]; field_simp
      rw [this]; ring
  rw [h3,kl,← intervalIntegral.integral_sub h1 h2]
  refine intervalIntegral.integral_congr_ae (ae_Ico.mono fun x hx hx' => ?_)
  obtain ⟨i,hi⟩ := exists_bin ht (hx hx')
  have hm := mono le_rfl ht
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨(hx hx').1,(hx hx').2.le⟩
  have e1 : average f t x = height f t i := step_eq hm _ hi
  rw [e1,step_eq hm c hi]
  by_cases h0 : f x = 0
  · simp [h0]
  have hh : height f t i ≠ 0 := fun hz => by
    have hlt : t i.castSucc < t i.succ := hi.1.trans_lt hi.2
    have hc' := h.dens.cont
    have hp : 0 < ∫ y in t i.castSucc..t i.succ, ext f y :=
      intervalIntegral.integral_pos hlt hc'.continuousOn (fun y _ => h.dens.nonneg y)
        ⟨x,⟨hi.1,hi.2.le⟩,(h.dens.nonneg x).lt_of_ne (by rw [ext_eq hx1]; exact Ne.symm h0)⟩
    rw [← prim_sub hc',← mass_prim h ht] at hp
    rcases div_eq_zero_iff.1 hz with h4 | h4
    · exact hp.ne' h4
    · exact (sub_pos.2 hlt).ne' h4
  rw [Real.log_div h0 hh]; ring

theorem square_convex : StrictConvexOn ℝ (Ici 0) fun x : ℝ => x^2 :=
  strictConvexOn_pow le_rfl

/-! ### The theorems -/

/-- The cuts t are a best choice for the density f and the squared error. Bins may be empty. -/
def SquareBest (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : Prop :=
  t ∈ Cuts k 0 ∧ ∀ u ∈ Cuts k 0, loss f (average f t) ≤ loss f (average f u)

/-- The cuts t are a best choice for the density f and the Kullback-Leibler loss. -/
def LogBest (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : Prop :=
  t ∈ Cuts k 0 ∧ ∀ u ∈ Cuts k 0, kl f (average f t) ≤ kl f (average f u)

theorem square_target (h : H1Density f) : SquareBest f t ↔ Target (fun x => x^2) f t := by
  constructor
  · intro ht
    refine ⟨ht.1,fun u hu => ?_⟩
    have := ht.2 u hu
    rw [average_loss' h ht.1,average_loss' h hu] at this
    linarith
  · intro ht
    refine ⟨ht.mem,fun u hu => ?_⟩
    rw [average_loss' h ht.mem,average_loss' h hu]
    linarith [ht.best u hu]

theorem log_target (h : H1Density f) : LogBest f t ↔ Target ent f t := by
  constructor
  · intro ht
    refine ⟨ht.1,fun u hu => ?_⟩
    have := ht.2 u hu
    rw [average_kl h ht.1,average_kl h hu] at this
    linarith
  · intro ht
    refine ⟨ht.mem,fun u hu => ?_⟩
    rw [average_kl h ht.mem,average_kl h hu]
    linarith [ht.best u hu]

/-- A density that is not constant is somewhere different from 1. -/
theorem not_one (hne : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, f x ≠ f y) :
    ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1 := by
  by_contra! h1
  obtain ⟨x,hx,y,hy,hxy⟩ := hne
  exact hxy ((h1 x hx).trans (h1 y hy).symm)

/-- **Where a best partition cuts, squared error.** Let f be a density in H¹[0,1] that is not
constant, and t a best choice of the cuts of k bins for f. Then every bin has positive width. The
heights a, b of two neighbouring bins differ, and f at the cut between them is (a+b)/2. -/
theorem square_cuts (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, f x ≠ f y)
    (ht : SquareBest f t) :
    (∀ i : Fin k, t i.castSucc < t i.succ) ∧
    ∀ i i' : Fin k, i'.castSucc = i.succ → height f t i ≠ height f t i' ∧
      f (t i.succ) = (height f t i + height f t i') / 2 := by
  have hT := (square_target h).1 ht
  have hn := not_one hne
  refine ⟨hT.wide square_convex h hn,fun i i' hi => ?_⟩
  have hd := hT.differ square_convex h hn hi
  refine ⟨hd,?_⟩
  have hp (a : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*a) a := by simpa using hasDerivAt_pow 2 a
  have he := hT.stationary square_convex h hn hi (hp _) (hp _)
  have h1 : (height f t i - height f t i') * (2*f (t i.succ) - (height f t i + height f t i')) = 0 := by
    linear_combination he
  have := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hd)
  linarith

/-- **Where a best partition cuts, likelihood.** Let f be a density in H¹[0,1] that is not
constant, and t a best choice of the cuts of k bins for the Kullback-Leibler loss. Then every bin
has positive width. If k ≥ 2 the heights a, b of two neighbouring bins are positive and differ, and
f at the cut between them is their logarithmic mean (a-b)/(log a - log b). -/
theorem log_cuts (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, f x ≠ f y)
    (ht : LogBest f t) :
    (∀ i : Fin k, t i.castSucc < t i.succ) ∧
    ∀ i i' : Fin k, i'.castSucc = i.succ → 0 < height f t i ∧ 0 < height f t i' ∧
      Real.log (height f t i) ≠ Real.log (height f t i') ∧
      f (t i.succ) = (height f t i - height f t i') /
        (Real.log (height f t i) - Real.log (height f t i')) := by
  have hT := (log_target h).1 ht
  have hn := not_one hne
  refine ⟨hT.wide ent_convex h hn,fun i i' hi => ?_⟩
  obtain ⟨ha,hb⟩ := hT.not_zero h hn hi
  have hd := hT.differ ent_convex h hn hi
  have hl : Real.log (height f t i) ≠ Real.log (height f t i') := fun he =>
    hd (Real.log_injOn_pos ha hb he)
  refine ⟨ha,hb,hl,?_⟩
  have he := hT.stationary ent_convex h hn hi (Real.hasDerivAt_mul_log ha.ne')
    (Real.hasDerivAt_mul_log hb.ne')
  unfold ent at he
  rw [eq_div_iff (sub_ne_zero.2 hl)]
  linear_combination he

end OracleCount.FactorFour.FixedLink
