module

public import H1Counts.Density
import Mathlib.Tactic

/-! # A density that looks like f on one block and is positive next to it

The block [a,a+ℓ) of f is moved to [1/2,1/2+ℓ). On the two intervals of length ℓ/4 next to it the
new density F is linear, and on the rest it is a constant γ. The total mass is affine in γ, so γ can
be chosen, and it is close to one for short blocks. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure

variable {f g ψ : ℝ → ℝ} {a c d x y ℓ γ M : ℝ}

/-- The point of [c,d] nearest to x. -/
def clamp (c d x : ℝ) : ℝ := max c (min x d)

theorem clamp_low (h : x ≤ c) : clamp c d x = c := max_eq_left ((min_le_left _ _).trans h)

theorem clamp_high (hcd : c ≤ d) (h : d ≤ x) : clamp c d x = d := by
  rw [clamp, min_eq_right h, max_eq_right hcd]

theorem clamp_mid (h1 : c ≤ x) (h2 : x ≤ d) : clamp c d x = x := by
  rw [clamp, min_eq_left h2, max_eq_right h1]

theorem clamp_mem (hcd : c ≤ d) (x : ℝ) : clamp c d x ∈ Icc c d :=
  ⟨le_max_left _ _, max_le hcd (min_le_right _ _)⟩

theorem clamp_cont (c d : ℝ) : Continuous (clamp c d) := by unfold clamp; fun_prop

theorem ind_int (hψ : ∀ a b, IntervalIntegrable ψ volume a b) (c d a b : ℝ) :
    IntervalIntegrable ((Ioc c d).indicator ψ) volume a b :=
  ⟨(hψ a b).1.indicator measurableSet_Ioc, (hψ a b).2.indicator measurableSet_Ioc⟩

/-- The integral of a function that is cut off outside [c,d]. -/
theorem ind_ftc (hψ : ∀ a b, IntervalIntegrable ψ volume a b) (hcd : c ≤ d) (x y : ℝ) :
    ∫ t in x..y, (Ioc c d).indicator ψ t = ∫ t in clamp c d x..clamp c d y, ψ t := by
  have hi := ind_int hψ c d
  have zero {u v : ℝ} (huv : u ≤ v) (h : v ≤ c ∨ d ≤ u) :
      ∫ t in u..v, (Ioc c d).indicator ψ t = 0 := by
    rw [intervalIntegral.integral_of_le huv]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => indicator_of_notMem (fun h' => ?_) _
    rcases h with h | h
    · linarith [ht.2, h'.1]
    · linarith [ht.1, h'.2]
  have inner {u : ℝ} (h1 : c ≤ u) (h2 : u ≤ d) :
      ∫ t in c..u, (Ioc c d).indicator ψ t = ∫ t in c..u, ψ t := by
    rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      indicator_of_mem (show t ∈ Ioc c d from ⟨ht.1, ht.2.trans h2⟩) _
  have key (z : ℝ) : ∫ t in c..z, (Ioc c d).indicator ψ t = ∫ t in c..clamp c d z, ψ t := by
    rcases le_total z c with h | h
    · rw [clamp_low h, intervalIntegral.integral_same, intervalIntegral.integral_symm,
        zero h (.inl le_rfl), neg_zero]
    rcases le_total z d with h' | h'
    · rw [clamp_mid h h', inner h h']
    · rw [clamp_high hcd h', ← intervalIntegral.integral_add_adjacent_intervals (hi c d) (hi d z),
        zero h' (.inr le_rfl), add_zero, inner hcd le_rfl]
  rw [← intervalIntegral.integral_interval_sub_left (hi c y) (hi c x), key, key,
    intervalIntegral.integral_interval_sub_left (hψ _ _) (hψ _ _)]

/-- The share of the constant γ: one away from the block, zero on it, and linear in between. -/
def away (ℓ x : ℝ) : ℝ := (1 - (clamp (1/2-ℓ/4) (1/2) x - (1/2-ℓ/4))/(ℓ/4)) +
  (clamp (1/2+ℓ) (1/2+ℓ+ℓ/4) x - (1/2+ℓ))/(ℓ/4)

/-- The moved density. -/
def localDens (f : ℝ → ℝ) (a ℓ γ x : ℝ) : ℝ := f (a - 1/2 + clamp (1/2) (1/2+ℓ) x) +
  (1 - (clamp (1/2-ℓ/4) (1/2) x - (1/2-ℓ/4))/(ℓ/4))*(γ - f a) +
  (clamp (1/2+ℓ) (1/2+ℓ+ℓ/4) x - (1/2+ℓ))/(ℓ/4)*(γ - f (a+ℓ))

/-- Its derivative. -/
def localSlope (f g : ℝ → ℝ) (a ℓ γ x : ℝ) : ℝ :=
  (Ioc (1/2) (1/2+ℓ)).indicator (fun x => g (x + (a - 1/2))) x -
  (Ioc (1/2-ℓ/4) (1/2)).indicator (fun _ => (γ - f a)/(ℓ/4)) x +
  (Ioc (1/2+ℓ) (1/2+ℓ+ℓ/4)).indicator (fun _ => (γ - f (a+ℓ))/(ℓ/4)) x

theorem away_cont (ℓ : ℝ) : Continuous (away ℓ) := by
  have h1 := clamp_cont (1/2-ℓ/4) (1/2)
  have h2 := clamp_cont (1/2+ℓ) (1/2+ℓ+ℓ/4)
  unfold away; fun_prop

theorem away_left (hℓ : 0 < ℓ) (hx : x ≤ 1/2) : away ℓ x = min 1 ((1/2-x)/(ℓ/4)) := by
  have hh : 0 < ℓ/4 := by linarith
  rw [away, clamp_low (c := 1/2+ℓ) (by linarith), sub_self, zero_div, add_zero]
  rcases le_total x (1/2-ℓ/4) with h | h
  · rw [clamp_low h, sub_self, zero_div, sub_zero, min_eq_left]
    rw [one_le_div hh]; linarith
  · rw [clamp_mid h hx, min_eq_right]
    · field_simp; ring
    · rw [div_le_one hh]; linarith

theorem away_mid (hℓ : 0 < ℓ) (h1 : 1/2 ≤ x) (h2 : x ≤ 1/2+ℓ) : away ℓ x = 0 := by
  rw [away, clamp_high (by linarith) h1, clamp_low h2, sub_self, zero_div, add_zero,
    sub_sub_cancel, div_self (by positivity), sub_self]

theorem away_right (hℓ : 0 < ℓ) (hx : 1/2+ℓ ≤ x) : away ℓ x = min 1 ((x-(1/2+ℓ))/(ℓ/4)) := by
  have hh : 0 < ℓ/4 := by linarith
  rw [away, clamp_high (c := 1/2-ℓ/4) (by linarith) (by linarith), sub_sub_cancel,
    div_self hh.ne', sub_self, zero_add]
  rcases le_total x (1/2+ℓ+ℓ/4) with h | h
  · rw [clamp_mid hx h, min_eq_right]
    rw [div_le_one hh]; linarith
  · rw [clamp_high (by linarith) h, add_sub_cancel_left, div_self hh.ne', min_eq_left]
    rw [one_le_div hh]; linarith

theorem away_mem (hℓ : 0 < ℓ) (x : ℝ) : away ℓ x ∈ Icc (0:ℝ) 1 := by
  have hh : 0 < ℓ/4 := by linarith
  rcases le_total x (1/2) with h | h
  · rw [away_left hℓ h]
    exact ⟨le_min zero_le_one (div_nonneg (by linarith) hh.le), min_le_left _ _⟩
  rcases le_total x (1/2+ℓ) with h' | h'
  · rw [away_mid hℓ h h']; simp
  · rw [away_right hℓ h']
    exact ⟨le_min zero_le_one (div_nonneg (by linarith) hh.le), min_le_left _ _⟩

/-- The new density is a mean of f and γ. -/
theorem localDens_eq (hℓ : 0 < ℓ) (x : ℝ) : localDens f a ℓ γ x =
    (1 - away ℓ x)*f (a - 1/2 + clamp (1/2) (1/2+ℓ) x) + γ*away ℓ x := by
  rw [localDens, away]
  rcases le_total x (1/2) with h | h
  · rw [clamp_low (c := 1/2) h, clamp_low (c := 1/2+ℓ) (by linarith),
      show a - 1/2 + 1/2 = a by ring]
    ring
  rcases le_total x (1/2+ℓ) with h' | h'
  · rw [clamp_high (c := 1/2-ℓ/4) (by linarith) h, clamp_low (c := 1/2+ℓ) h', sub_self, zero_div,
      sub_sub_cancel, div_self (by positivity)]
    ring
  · rw [clamp_high (c := 1/2-ℓ/4) (by linarith) h, clamp_high (c := 1/2) (by linarith) h',
      sub_sub_cancel, div_self (by positivity), show a - 1/2 + (1/2+ℓ) = a+ℓ by ring]
    ring

theorem localDens_ftc (hD : Dens f g) (hℓ : 0 < ℓ) :
    Continuous (localDens f a ℓ γ) ∧
    (∀ x y, IntervalIntegrable (localSlope f g a ℓ γ) volume x y) ∧
    ∀ x y, localDens f a ℓ γ y - localDens f a ℓ γ x = ∫ t in x..y, localSlope f g a ℓ γ t := by
  have hs (x y : ℝ) : IntervalIntegrable (fun t => g (t + (a-1/2))) volume x y := by
    simpa using (hD.int (x+(a-1/2)) (y+(a-1/2))).comp_add_right (a-1/2)
  have hc (r : ℝ) (x y : ℝ) : IntervalIntegrable (fun _ : ℝ => r) volume x y :=
    intervalIntegrable_const
  have i1 := ind_int hs (1/2) (1/2+ℓ)
  have i2 := ind_int (hc ((γ - f a)/(ℓ/4))) (1/2-ℓ/4) (1/2)
  have i3 := ind_int (hc ((γ - f (a+ℓ))/(ℓ/4))) (1/2+ℓ) (1/2+ℓ+ℓ/4)
  refine ⟨?_, fun x y => ((i1 x y).sub (i2 x y)).add (i3 x y), fun x y => ?_⟩
  · have h1 := clamp_cont (1/2-ℓ/4) (1/2)
    have h2 := clamp_cont (1/2+ℓ) (1/2+ℓ+ℓ/4)
    have h3 := clamp_cont (1/2) (1/2+ℓ)
    have h4 := hD.cont
    unfold localDens; fun_prop
  · unfold localSlope
    rw [intervalIntegral.integral_add ((i1 x y).sub (i2 x y)) (i3 x y),
      intervalIntegral.integral_sub (i1 x y) (i2 x y), ind_ftc hs (by linarith),
      ind_ftc (hc _) (by linarith), ind_ftc (hc _) (by linarith),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral.integral_comp_add_right (fun t => g t), ← hD.ftc]
    simp only [localDens, smul_eq_mul, add_comm _ (a-1/2)]
    ring

/-- The mass of the part next to the block is small. -/
theorem away_mass (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1/4) : (∫ x in (0:ℝ)..1, (1 - away ℓ x)) ≤ 3/2*ℓ := by
  have hi (x y : ℝ) : IntervalIntegrable (fun x => 1 - away ℓ x) volume x y :=
    (continuous_const.sub (away_cont ℓ)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2-ℓ/4)) (hi (1/2-ℓ/4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1/2-ℓ/4) (1/2+ℓ+ℓ/4))
      (hi (1/2+ℓ+ℓ/4) 1)]
  have hh : 0 < ℓ/4 := by linarith
  have e1 : (∫ x in (0:ℝ)..(1/2-ℓ/4), (1 - away ℓ x)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => ?_]
    · simp
    rw [uIcc_of_le (by linarith)] at hx
    simp only
    rw [away_left hℓ (by linarith [hx.2]), min_eq_left, sub_self]
    rw [one_le_div hh]; linarith [hx.2]
  have e2 : (∫ x in (1/2+ℓ+ℓ/4)..1, (1 - away ℓ x)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => ?_]
    · simp
    rw [uIcc_of_le (by linarith)] at hx
    simp only
    rw [away_right hℓ (by linarith [hx.1]), min_eq_left, sub_self]
    rw [one_le_div hh]; linarith [hx.1]
  have e3 : (∫ x in (1/2-ℓ/4)..(1/2+ℓ+ℓ/4), (1 - away ℓ x)) ≤
      ∫ _ in (1/2-ℓ/4)..(1/2+ℓ+ℓ/4), (1:ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
      fun x _ => by linarith [(away_mem hℓ x).1]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at e3
  linarith

/-- **The density for one block.** -/
theorem exists_local (hD : Dens f g) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1/4) (hMℓ : M*ℓ ≤ 1/4) (ha : 0 ≤ a) (hb : a+ℓ ≤ 1) : ∃ F G : ℝ → ℝ, Dens F G ∧
      (∀ x, F x ≤ M+4) ∧ (∀ y ∈ Icc 0 ℓ, F (1/2+y) = f (a+y)) ∧
      (∀ x ≤ 1/2, 1/4*min 1 ((1/2-x)/(ℓ/4)) ≤ F x) ∧
      (∀ x, 1/2+ℓ ≤ x → 1/4*min 1 ((x-(1/2+ℓ))/(ℓ/4)) ≤ F x) ∧
      (∫ x in (0:ℝ)..1, |G x|) ≤ (∫ x in (0:ℝ)..1, |g x|) + 2*(M+4) ∧
      ∀ x, G x ^ 2 ≤ (Ioc (1/2) (1/2+ℓ)).indicator (fun x => g (x + (a-1/2)) ^ 2) x +
        (Ioc (1/2) (1/2+ℓ))ᶜ.indicator (fun _ => (4*(M+4)/ℓ)^2) x := by
  have hh : 0 < ℓ/4 := by linarith
  let p (x : ℝ) := a - 1/2 + clamp (1/2) (1/2+ℓ) x
  have hp (x) : p x ∈ Icc (0:ℝ) 1 := by
    have := clamp_mem (c := 1/2) (d := 1/2+ℓ) (by linarith) x
    exact ⟨by simp only [p]; linarith [this.1], by simp only [p]; linarith [this.2]⟩
  have hpc : Continuous p := continuous_const.add (clamp_cont _ _)
  have hM0 : 0 ≤ M := (hD.nonneg 0).trans (hM 0 (by simp))
  have ha1 := hM a ⟨ha, by linarith⟩
  have hb1 := hM (a+ℓ) ⟨by linarith, hb⟩
  have ha0 := hD.nonneg a
  have hb0 := hD.nonneg (a+ℓ)
  have i1 : IntervalIntegrable (fun x => 1 - away ℓ x) volume 0 1 :=
    (continuous_const.sub (away_cont ℓ)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (away ℓ) volume 0 1 := (away_cont ℓ).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => (1 - away ℓ x)*f (p x)) volume 0 1 :=
    ((continuous_const.sub (away_cont ℓ)).mul (hD.cont.comp hpc)).intervalIntegrable _ _
  -- the masses of the two parts
  let P := ∫ x in (0:ℝ)..1, away ℓ x
  let Q := ∫ x in (0:ℝ)..1, (1 - away ℓ x)*f (p x)
  have hP : 5/8 ≤ P := by
    have h1 := away_mass hℓ hℓ1
    rw [intervalIntegral.integral_sub intervalIntegrable_const i2,
      intervalIntegral.integral_const] at h1
    simp only [sub_zero, smul_eq_mul, mul_one] at h1
    change 1 - P ≤ _ at h1
    linarith
  have hP1 : P ≤ 1 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one i2
      (intervalIntegrable_const (c := (1:ℝ))) fun x _ => (away_mem hℓ x).2
    simpa using h1
  have hQ0 : 0 ≤ Q := intervalIntegral.integral_nonneg_of_forall zero_le_one fun x =>
    mul_nonneg (by linarith [(away_mem hℓ x).2]) (hD.nonneg _)
  have hQ : Q ≤ 3/8 := by
    have h1 : Q ≤ ∫ x in (0:ℝ)..1, (1 - away ℓ x)*M :=
      intervalIntegral.integral_mono_on zero_le_one i3 (i1.mul_const M) fun x _ =>
        mul_le_mul_of_nonneg_left (hM _ (hp x)) (by linarith [(away_mem hℓ x).2])
    rw [intervalIntegral.integral_mul_const] at h1
    have h2 := mul_le_mul_of_nonneg_right (away_mass hℓ hℓ1) hM0
    linarith
  let γ := (1-Q)/P
  have hP0 : 0 < P := by linarith
  have hγ1 : 1/4 ≤ γ := by rw [le_div_iff₀ hP0]; linarith
  have hγ2 : γ ≤ 4 := by rw [div_le_iff₀ hP0]; linarith
  have heq (x) := localDens_eq (f := f) (a := a) (γ := γ) hℓ x
  obtain ⟨h1, h2, h3⟩ := localDens_ftc (a := a) (γ := γ) hD hℓ
  have hlow (x) : 1/4*away ℓ x ≤ localDens f a ℓ γ x := by
    have h4 := away_mem hℓ x
    have h5 : 0 ≤ (1 - away ℓ x)*f (p x) := mul_nonneg (by linarith [h4.2]) (hD.nonneg _)
    have h6 := mul_le_mul_of_nonneg_right hγ1 h4.1
    rw [heq]
    linarith
  -- the squared slope
  have hs1 : |γ - f a| ≤ M+4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs2 : |γ - f (a+ℓ)| ≤ M+4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hS (x) : localSlope f g a ℓ γ x ^ 2 ≤
      (Ioc (1/2) (1/2+ℓ)).indicator (fun x => g (x + (a-1/2)) ^ 2) x +
        (Ioc (1/2) (1/2+ℓ))ᶜ.indicator (fun _ => (4*(M+4)/ℓ)^2) x := by
    have hq {r : ℝ} (hr : |r| ≤ M+4) : (r/(ℓ/4))^2 ≤ (4*(M+4)/ℓ)^2 := by
      rw [show r/(ℓ/4) = 4*r/ℓ by field_simp, div_pow, div_pow]
      refine div_le_div_of_nonneg_right (sq_le_sq' ?_ ?_) (by positivity) <;>
        linarith [abs_le.mp hr]
    have hq0 := sq_nonneg (4*(M+4)/ℓ)
    unfold localSlope
    by_cases c1 : x ∈ Ioc (1/2) (1/2+ℓ)
    · rw [indicator_of_mem c1, indicator_of_mem c1, indicator_of_notMem (notMem_compl_iff.mpr c1),
        indicator_of_notMem fun c2 : x ∈ Ioc (1/2-ℓ/4) (1/2) => by linarith [c1.1, c2.2],
        indicator_of_notMem fun c2 : x ∈ Ioc (1/2+ℓ) (1/2+ℓ+ℓ/4) => by linarith [c1.2, c2.1],
        sub_zero, add_zero, add_zero]
    · rw [indicator_of_notMem c1, indicator_of_notMem c1, indicator_of_mem (mem_compl c1)]
      by_cases c2 : x ∈ Ioc (1/2-ℓ/4) (1/2)
      · rw [indicator_of_mem c2,
          indicator_of_notMem fun c3 : x ∈ Ioc (1/2+ℓ) (1/2+ℓ+ℓ/4) => by linarith [c2.2, c3.1]]
        have := hq hs1
        rw [zero_sub, add_zero, zero_add, neg_sq]
        exact this
      · rw [indicator_of_notMem c2]
        by_cases c3 : x ∈ Ioc (1/2+ℓ) (1/2+ℓ+ℓ/4)
        · rw [indicator_of_mem c3, sub_zero, zero_add, zero_add]
          exact hq hs2
        · rw [indicator_of_notMem c3]
          simpa using hq0
  have hs (x y : ℝ) : IntervalIntegrable (fun t => g (t + (a-1/2))) volume x y := by
    simpa using (hD.int (x+(a-1/2)) (y+(a-1/2))).comp_add_right (a-1/2)
  have hs' (x y : ℝ) : IntervalIntegrable (fun t => g (t + (a-1/2)) ^ 2) volume x y := by
    simpa using (hD.sq (x+(a-1/2)) (y+(a-1/2))).comp_add_right (a-1/2)
  have hc (r : ℝ) (x y : ℝ) : IntervalIntegrable (fun _ : ℝ => r) volume x y :=
    intervalIntegrable_const
  refine ⟨localDens f a ℓ γ, localSlope f g a ℓ γ, ⟨h1, fun x => ?_, h2, fun x y => ?_, h3, ?_⟩,
    fun x => ?_, fun y hy => ?_, fun x hx => ?_, fun x hx => ?_, ?_, hS⟩
  · exact (mul_nonneg (by norm_num) (away_mem hℓ x).1).trans (hlow x)
  · have hb := (ind_int hs' (1/2) (1/2+ℓ) x y).add (hc ((4*(M+4)/ℓ)^2) x y)
    refine hb.mono_fun ((h2 x y).aestronglyMeasurable_restrict_uIoc.pow 2) (ae_of_all _ fun t => ?_)
    refine (Real.norm_of_nonneg (sq_nonneg (localSlope f g a ℓ γ t))).le.trans ?_
    refine (hS t).trans ((add_le_add le_rfl ?_).trans (le_abs_self _))
    exact indicator_le_self' (fun _ _ => sq_nonneg _) t
  · have e : (fun x => localDens f a ℓ γ x) = fun x => (1 - away ℓ x)*f (p x) + γ*away ℓ x :=
      funext heq
    rw [e, intervalIntegral.integral_add i3 (i2.const_mul γ), intervalIntegral.integral_const_mul]
    change Q + (1-Q)/P*P = 1
    rw [div_mul_cancel₀ _ hP0.ne']; ring
  · have h4 := away_mem hℓ x
    rw [heq]
    have h5 := mul_le_mul_of_nonneg_left (hM _ (hp x)) (show 0 ≤ 1 - away ℓ x by linarith [h4.2])
    have h6 := mul_le_mul_of_nonneg_right hγ2 h4.1
    have h7 := mul_nonneg hM0 h4.1
    change (1 - away ℓ x)*f (p x) + _ ≤ _
    linarith [h4.2]
  · rw [heq, away_mid hℓ (by linarith [hy.1]) (by linarith [hy.2]),
      clamp_mid (by linarith [hy.1]) (by linarith [hy.2])]
    rw [sub_zero, one_mul, mul_zero, add_zero]
    congr 1; ring
  · rw [← away_left hℓ hx]; exact hlow x
  · rw [← away_right hℓ hx]; exact hlow x
  · -- the total variation
    have j1 := ind_int (fun x y => (hs x y).abs) (1/2) (1/2+ℓ) 0 1
    have j2 := ind_int (hc ((M+4)/(ℓ/4))) (1/2-ℓ/4) (1/2) 0 1
    have j3 := ind_int (hc ((M+4)/(ℓ/4))) (1/2+ℓ) (1/2+ℓ+ℓ/4) 0 1
    have h4 : (∫ x in (0:ℝ)..1, |localSlope f g a ℓ γ x|) ≤ ∫ x in (0:ℝ)..1,
        ((Ioc (1/2) (1/2+ℓ)).indicator (fun x => |g (x + (a - 1/2))|) x +
        (Ioc (1/2-ℓ/4) (1/2)).indicator (fun _ => (M+4)/(ℓ/4)) x +
        (Ioc (1/2+ℓ) (1/2+ℓ+ℓ/4)).indicator (fun _ => (M+4)/(ℓ/4)) x) := by
      refine intervalIntegral.integral_mono_on zero_le_one (h2 0 1).abs ((j1.add j2).add j3)
        fun x _ => ?_
      have hq {r : ℝ} (S : Set ℝ) (hr : |r| ≤ M+4) :
          |S.indicator (fun _ => r/(ℓ/4)) x| ≤ S.indicator (fun _ => (M+4)/(ℓ/4)) x := by
        by_cases c : x ∈ S
        · rw [indicator_of_mem c, indicator_of_mem c, abs_div, abs_of_pos hh]
          gcongr
        · rw [indicator_of_notMem c, indicator_of_notMem c, abs_zero]
      have hq' : |(Ioc (1/2) (1/2+ℓ)).indicator (fun x => g (x + (a - 1/2))) x| =
          (Ioc (1/2) (1/2+ℓ)).indicator (fun x => |g (x + (a - 1/2))|) x := by
        by_cases c : x ∈ Ioc (1/2) (1/2+ℓ)
        · rw [indicator_of_mem c, indicator_of_mem c]
        · rw [indicator_of_notMem c, indicator_of_notMem c, abs_zero]
      unfold localSlope
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hq'.le ?_)) ?_)
      · exact hq _ hs1
      · exact hq _ hs2
    refine h4.trans ?_
    rw [intervalIntegral.integral_add (j1.add j2) j3, intervalIntegral.integral_add j1 j2,
      ind_ftc (fun x y => (hs x y).abs) (by linarith), ind_ftc (hc _) (by linarith),
      ind_ftc (hc _) (by linarith), intervalIntegral.integral_const,
      intervalIntegral.integral_const, clamp_low (x := 0) (c := 1/2) (by norm_num),
      clamp_high (x := 1) (c := 1/2) (by linarith) (by linarith),
      clamp_low (x := 0) (c := 1/2-ℓ/4) (by linarith),
      clamp_high (x := 1) (c := 1/2-ℓ/4) (by linarith) (by norm_num),
      clamp_low (x := 0) (c := 1/2+ℓ) (by linarith),
      clamp_high (x := 1) (c := 1/2+ℓ) (by linarith) (by linarith),
      intervalIntegral.integral_comp_add_right (fun t => |g t|),
      show 1/2 + (a-1/2) = a by ring, show 1/2+ℓ+(a-1/2) = a+ℓ by ring]
    have h5 : (∫ x in a..a+ℓ, |g x|) ≤ ∫ x in (0:ℝ)..1, |g x| :=
      intervalIntegral.integral_mono_interval ha (by linarith) hb
        (ae_of_all _ fun _ => abs_nonneg _) (hD.int 0 1).abs
    have h6 : (1/2 - (1/2-ℓ/4))•((M+4)/(ℓ/4)) = M+4 := by
      rw [smul_eq_mul, sub_sub_cancel, mul_div_cancel₀ _ hh.ne']
    have h7 : (1/2+ℓ+ℓ/4 - (1/2+ℓ))•((M+4)/(ℓ/4)) = M+4 := by
      rw [smul_eq_mul, add_sub_cancel_left, mul_div_cancel₀ _ hh.ne']
    rw [h6, h7]
    linarith

end OracleCount.AlmostSure
