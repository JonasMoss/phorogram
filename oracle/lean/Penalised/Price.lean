module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The local long/short bin objective on a sloping cell.
This is deterministic calculus and assumes no asymptotic sample law. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Price

/-- Price p per bin, reward v per selected extreme. -/
def cost (A v p u y : ℝ) := A / u^2 + p*(u+y) - v*min y ((u+y)/2)

/-- Global optimum among positive long counts and nonnegative short counts. -/
def Optimal (A v p u y : ℝ) : Prop :=
  0 < u ∧ 0 ≤ y ∧ ∀ x z : ℝ, 0 < x → 0 ≤ z → cost A v p u y ≤ cost A v p x z

def effective (v p : ℝ) := if p < v then 2*p-v else p

def root (A t : ℝ) := (2*A/t) ^ ((3:ℝ)⁻¹)

/-- At the top transition all allocations between zero and u are allowed. -/
def Allocation (v p u y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ u ∧ (v < p → y = 0) ∧ (p < v → y = u)

variable {A v p u y t : ℝ}

theorem effective_pos (hv : 0 < v) (hp : v/2 < p) : 0 < effective v p := by
  unfold effective
  split <;> linarith

theorem root_pos (hA : 0 < A) (ht : 0 < t) : 0 < root A t := by
  unfold root
  positivity

theorem root_cube (hA : 0 < A) (ht : 0 < t) : root A t ^ 3 = 2*A/t := by
  simpa only [Nat.cast_ofNat, root] using
    Real.rpow_inv_natCast_pow (x := 2*A/t) (by positivity) (n := 3) (by decide)

private theorem reduce (hp : v/2 < p) (hu : 0 < u) (hy : 0 ≤ y) :
    A/u^2 + effective v p*u ≤ cost A v p u y ∧
    (cost A v p u y = A/u^2 + effective v p*u ↔ Allocation v p u y) := by
  unfold cost effective Allocation
  rcases le_or_gt y u with h|h
  · rw [min_eq_left (by linarith : y ≤ (u+y)/2)]
    rcases lt_trichotomy p v with h'|rfl|h'
    · rw [ite_eq_left h']
      refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h'.le) (sub_nonneg.mpr h)], ?_⟩
      constructor
      · intro he
        refine ⟨hy,h,fun hh => (not_lt.mpr h'.le hh).elim, fun _ => ?_⟩
        by_contra hne
        nlinarith [mul_pos (sub_pos.mpr h') (sub_pos.mpr (lt_of_le_of_ne h hne))]
      · intro ha
        rw [ha.2.2.2 h']
        ring
    · rw [ite_eq_right (lt_irrefl p), show A/u^2 + p*(u+y) - p*y = A/u^2 + p*u by ring]
      simp [hy,h]
    · rw [ite_eq_right (not_lt.mpr h'.le)]
      refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h'.le) hy], ?_⟩
      constructor
      · intro he
        refine ⟨hy,h,fun _ => ?_,fun hh => (not_lt.mpr h'.le hh).elim⟩
        by_contra hne
        nlinarith [mul_pos (sub_pos.mpr h') (lt_of_le_of_ne hy (Ne.symm hne))]
      · intro ha
        rw [ha.2.2.1 h']
        ring
  · rw [min_eq_right (by linarith : (u+y)/2 ≤ y)]
    have hpos := mul_pos (sub_pos.mpr hp) (sub_pos.mpr h)
    have hlt : A/u^2 + (if p < v then 2*p-v else p)*u <
        A/u^2 + p*(u+y) - v*((u+y)/2) := by
      split
      · nlinarith
      · next h' => nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h')) hu.le]
    exact ⟨hlt.le, iff_of_false hlt.ne' (fun ha => (not_le.mpr h) ha.2.1)⟩

/-- Cubic tangency certificate, with the complete excess explicit. -/
theorem excess (hA : 0 < A) (ht : 0 < t) (hu : 0 < u) :
    A/u^2 + t*u - 3*t*root A t/2 =
      t*(u-root A t)^2*(2*u+root A t)/(2*u^2) := by
  have h := (eq_div_iff ht.ne').mp (root_cube hA ht)
  field_simp
  nlinarith

private theorem lower (hA : 0 < A) (hv : 0 < v) (hp : v/2 < p)
    (hu : 0 < u) (hy : 0 ≤ y) :
    3*effective v p*root A (effective v p)/2 ≤ cost A v p u y ∧
    (cost A v p u y = 3*effective v p*root A (effective v p)/2 ↔
      u = root A (effective v p) ∧ Allocation v p u y) := by
  have ht := effective_pos hv hp
  have hr := root_pos hA ht
  have he := excess hA ht hu
  have hb : 3*effective v p*root A (effective v p)/2 ≤ A/u^2 + effective v p*u :=
    sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ effective v p *
      (u-root A (effective v p))^2 * (2*u+root A (effective v p))/(2*u^2)))
  obtain ⟨hl,ha⟩ := reduce (A := A) hp hu hy
  refine ⟨hb.trans hl, ?_⟩
  constructor
  · intro h
    have hh := le_antisymm hl (h.le.trans hb)
    refine ⟨?_, ha.mp hh.symm⟩
    by_contra hne
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hw : 0 < effective v p * (u-root A (effective v p))^2 *
        (2*u+root A (effective v p))/(2*u^2) :=
      div_pos (mul_pos (mul_pos ht hs) (by positivity)) (by positivity)
    linarith
  · rintro ⟨hh,hy'⟩
    rw [ha.mpr hy']
    apply sub_eq_zero.mp
    rw [he, hh]
    simp

/-- Exact phase diagram, including the full continuum of ties at p = v. -/
theorem optimal_iff (hA : 0 < A) (hv : 0 < v) (hp : v/2 < p) :
    Optimal A v p u y ↔ u = root A (effective v p) ∧ Allocation v p u y := by
  have hr := root_pos hA (effective_pos hv hp)
  constructor
  · rintro ⟨hu,hy,h⟩
    let r := root A (effective v p)
    let z := if p < v then r else 0
    have hz : Allocation v p r z := by
      unfold z Allocation
      split
      · next h' => exact ⟨hr.le,le_rfl,fun h'' => (not_lt.mpr h'.le h'').elim,fun _ => rfl⟩
      · next h' => exact ⟨le_rfl,hr.le,fun _ => rfl,fun h'' => (h' h'').elim⟩
    have hw := h r z hr hz.1
    rw [(lower hA hv hp hr hz.1).2.mpr ⟨rfl,hz⟩] at hw
    exact (lower hA hv hp hu hy).2.mp (le_antisymm hw (lower hA hv hp hu hy).1)
  · rintro ⟨rfl,ha⟩
    refine ⟨hr,ha.1,fun x z hx hz => ?_⟩
    rw [(lower hA hv hp hr ha.1).2.mpr ⟨rfl,ha⟩]
    exact (lower hA hv hp hx hz).1

/-- At half price the infimum is zero and cannot be attained. -/
theorem half (hA : 0 < A) (hv : 0 < v) :
    (∀ x z : ℝ, 0 < x → 0 ≤ z → 0 < cost A v (v/2) x z) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 < x ∧ cost A v (v/2) x x < ε) := by
  unfold cost
  constructor
  · intro x z hx _
    have h := mul_le_mul_of_nonneg_left (min_le_right z ((x+z)/2)) hv.le
    linarith [show 0 < A/x^2 by positivity]
  · intro ε hε
    let x := A/ε+1
    have h : 0 < A/ε := div_pos hA hε
    have hx : 0 < x := by unfold x; positivity
    refine ⟨x,hx,?_⟩
    rw [show (x+x)/2 = x by ring, min_self]
    have h₁ : A/ε < x^2 := by unfold x; nlinarith
    have h₂ := (div_lt_iff₀ hε).mp h₁
    have h₃ : A/x^2 < ε := (div_lt_iff₀ (by positivity : 0 < x^2)).mpr (by linarith)
    linarith

/-- Below half price the objective is unbounded below, already on y = u. -/
theorem below_half (hA : 0 < A) (hp : p < v/2) (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ cost A v p x x < M := by
  obtain ⟨x,hx⟩ := exists_gt (max 1 ((A-M)/(v-2*p)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  have hx' : 0 < x := by linarith
  refine ⟨x,hx',?_⟩
  unfold cost
  rw [show (x+x)/2 = x by ring, min_self]
  have h₃ := (div_lt_iff₀ (by linarith : 0 < v-2*p)).mp h₂
  have h₄ : A/x^2 ≤ A := (div_le_iff₀ (by positivity : 0 < x^2)).mpr
    (le_mul_of_one_le_right hA.le (by nlinarith))
  linarith

theorem no_optimal (hA : 0 < A) (hv : 0 < v) (hp : p ≤ v/2) :
    ¬Optimal A v p u y := by
  rintro ⟨hu,hy,h⟩
  rcases hp.eq_or_lt with rfl|hp
  · obtain ⟨hs,ha⟩ := half hA hv
    obtain ⟨x,hx,hx'⟩ := ha _ (hs u y hu hy)
    exact hx'.not_ge (h x x hx hx.le)
  · obtain ⟨x,hx,hx'⟩ := below_half hA hp (cost A v p u y)
    exact hx'.not_ge (h x x hx hx.le)

/-- The loss on the matched scale, divided by the minimum critical loss. -/
def ratio (A v u y : ℝ) := (A/u^2 + v*y) / (v*root A v/2)

/-- Cube root of the effective price ratio. -/
def q (v p : ℝ) := (effective v p / v)^((3:ℝ)⁻¹)

private theorem ratio_eq (hA : 0 < A) (hv : 0 < v) (hu : 0 < u) :
    ratio A v u y = (root A v/u)^2 + 2*y/root A v := by
  have hr := root_pos hA hv
  have h := (eq_div_iff hv.ne').mp (root_cube hA hv)
  unfold ratio
  field_simp
  nlinarith

theorem optimal_scale (hA : 0 < A) (hv : 0 < v) (hp : v/2 < p)
    (ho : Optimal A v p u y) : q v p * u = root A v := by
  rw [((optimal_iff hA hv hp).mp ho).1]
  have ht := effective_pos hv hp
  unfold q root
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Above the transition the loss multiplier is (p/v)^(2/3). -/
theorem ratio_high (hA : 0 < A) (hv : 0 < v) (hp : v < p)
    (ho : Optimal A v p u y) : ratio A v u y = q v p ^ 2 := by
  have h : v/2 < p := by linarith
  have hy := ((optimal_iff hA hv h).mp ho).2.2.2.1 hp
  have he := (eq_div_iff ho.1.ne').mpr (optimal_scale hA hv h ho)
  rw [ratio_eq hA hv ho.1, ← he, hy]
  simp

/-- At the transition the endpoint multipliers are 1 and 3. -/
theorem ratio_tie (hA : 0 < A) (hv : 0 < v)
    (ho : Optimal A v v u y) : ratio A v u y = 1 + 2*y/u := by
  have he := ((optimal_iff hA hv (by linarith : v/2 < v)).mp ho).1
  simp only [effective, lt_self_iff_false, ↓reduceIte] at he
  rw [ratio_eq hA hv ho.1, ← he, div_self ho.1.ne', one_pow]

/-- Strictly between the two thresholds q is the cube root of 2p/v-1. -/
theorem ratio_middle (hA : 0 < A) (hv : 0 < v) (hp : v/2 < p) (hp' : p < v)
    (ho : Optimal A v p u y) : ratio A v u y = q v p ^ 2 + 2 / q v p := by
  have hy := ((optimal_iff hA hv hp).mp ho).2.2.2.2 hp'
  have he := (eq_div_iff ho.1.ne').mpr (optimal_scale hA hv hp ho)
  have hr := root_pos hA hv
  have hu := ho.1
  rw [ratio_eq hA hv hu, he, hy]
  field_simp

/-- Positive bias coefficient excludes a finite minimiser at the lower threshold. -/
theorem exists_optimal_iff (hA : 0 < A) (hv : 0 < v) :
    (∃ u y, Optimal A v p u y) ↔ v/2 < p := by
  constructor
  · rintro ⟨u,y,ho⟩
    exact lt_of_not_ge (fun hp => no_optimal hA hv hp ho)
  · intro hp
    let r := root A (effective v p)
    have hr : 0 < r := root_pos hA (effective_pos hv hp)
    refine ⟨r, if p < v then r else 0, (optimal_iff hA hv hp).mpr ⟨rfl, ?_⟩⟩
    unfold Allocation
    split
    · next h => exact ⟨hr.le,le_rfl,fun h' => (not_lt.mpr h.le h').elim,fun _ => rfl⟩
    · next h => exact ⟨le_rfl,hr.le,fun _ => rfl,fun h' => (h h').elim⟩

end OracleCount.Penalised.Price
