module
public import HaarRisk.ShiftClass
import Mathlib.Tactic

/-! Moving a dyadic grid by a small amount. The band score of a halved cell changes by a
small deterministic amount, plus a price for each observation that crosses an edge. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

variable {f : ℝ → ℝ} {l r m a b M B s u D δ x e : ℝ} {n : ℕ} {X : Fin n → ℝ}

/-- One if some edge of the grid s+uℤ lies in (x-D,x], zero otherwise. -/
def crosses (s u D x : ℝ) : ℝ := if ⌊(x-s)/u⌋ = ⌊(x-D-s)/u⌋ then 0 else 1

theorem crosses_nonneg (s u D x : ℝ) : 0 ≤ crosses s u D x := by
  unfold crosses; split <;> norm_num

theorem crosses_le (s u D x : ℝ) : crosses s u D x ≤ 1 := by
  unfold crosses; split <;> norm_num

theorem crosses_measurable (s u D : ℝ) : Measurable (crosses s u D) := by
  unfold crosses
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
    measurable_const measurable_const

private theorem same_side (hu : 0 < u) (hd : δ ≤ D) (h0 : 0 ≤ δ) (k : ℤ)
    (h : ⌊(x-s)/u⌋ = ⌊(x-D-s)/u⌋) : x < s+k*u ↔ x-δ < s+k*u := by
  constructor
  · intro h'; linarith
  intro h'
  have h1 : (x-D-s)/u < k := by rw [div_lt_iff₀ hu]; linarith
  have h2 := Int.floor_lt.mpr h1
  rw [← h, Int.floor_lt, div_lt_iff₀ hu] at h2
  linarith

private theorem hit_shift (x l r δ : ℝ) : hit x (l+δ) (r+δ) = hit (x-δ) l r := by
  unfold hit
  congr 1
  rw [le_sub_iff_add_le, sub_lt_iff_lt_add]

private theorem mass_hit (X : Fin n → ℝ) (l r : ℝ) :
    sampleMass X l r = (∑ i, hit (X i) l r)/n := rfl

/-- The number of crossing observations, counted once before and once after the move. -/
def crossMass (s u D δ : ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  ∑ i, crosses s u D (X i) * (hit (X i) l r + hit (X i-δ) l r)

private theorem coef_move (hu : 0 < u) (hd : δ ≤ D) (h0 : 0 ≤ δ) (hlr : l < r)
    (hl : ∃ k : ℤ, l = s+k*u) (ht : ∃ k : ℤ, (l+r)/2 = s+k*u) (hr : ∃ k : ℤ, r = s+k*u) :
    |sampleCoef X l r - sampleCoef X (l+δ) (r+δ)| ≤ crossMass s u D δ X l r / n := by
  unfold sampleCoef crossMass
  rw [show (l+δ+(r+δ))/2 = (l+r)/2+δ by ring]
  simp only [mass_hit, hit_shift]
  rw [← sub_div, ← sub_div, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hlt : l < (l+r)/2 := by linarith
  have htr : (l+r)/2 < r := by linarith
  obtain ⟨k1,h1⟩ := hl
  obtain ⟨k2,h2⟩ := ht
  obtain ⟨k3,h3⟩ := hr
  by_cases h : ⌊(X i-s)/u⌋ = ⌊(X i-D-s)/u⌋
  · have e1 := same_side hu hd h0 k1 h
    have e2 := same_side hu hd h0 k2 h
    have e3 := same_side hu hd h0 k3 h
    rw [← h1] at e1
    rw [← h2] at e2
    rw [← h3] at e3
    have q1 : hit (X i) l ((l+r)/2) = hit (X i-δ) l ((l+r)/2) := by
      unfold hit; simp only [← not_lt, e1, e2]
    have q2 : hit (X i) ((l+r)/2) r = hit (X i-δ) ((l+r)/2) r := by
      unfold hit; simp only [← not_lt, e2, e3]
    rw [q1, q2, sub_self, abs_zero]
    exact mul_nonneg (crosses_nonneg _ _ _ _) (add_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _))
  · rw [show crosses s u D (X i) = 1 from ite_eq_right h, one_mul,
      ← hit_add hlt htr, ← hit_add hlt htr]
    have := hit_nonneg (X i) l ((l+r)/2)
    have := hit_nonneg (X i) ((l+r)/2) r
    have := hit_nonneg (X i-δ) l ((l+r)/2)
    have := hit_nonneg (X i-δ) ((l+r)/2) r
    rw [abs_le]
    constructor <;> linarith

private theorem int_bounds (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B)
    (h : l ≤ r) : 0 ≤ (∫ x in l..r, f x) ∧ (∫ x in l..r, f x) ≤ B*(r-l) := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall h h0, ?_⟩
  have := intervalIntegral.integral_mono_on (f := f) (g := fun _ => B) h (hf.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume)) (fun x _ => hB x)
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

private theorem haar_move (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B)
    (hδ : 0 ≤ δ) (l r : ℝ) : |haarCoef f l r - haarCoef f (l+δ) (r+δ)| ≤ 2*B*δ := by
  have hi (u v : ℝ) : IntervalIntegrable f volume u v := hf.intervalIntegrable _ _
  have e (u v : ℝ) : (∫ x in u..v, f x) - (∫ x in (u+δ)..(v+δ), f x) =
      (∫ x in u..(u+δ), f x) - ∫ x in v..(v+δ), f x := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi u v) (hi v (v+δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi u (u+δ)) (hi (u+δ) (v+δ))
    linarith
  have hb (u : ℝ) := int_bounds hf h0 hB (show u ≤ u+δ by linarith)
  unfold haarCoef
  rw [show (l+δ+(r+δ))/2 = (l+r)/2+δ by ring]
  have e1 := e l ((l+r)/2)
  have e2 := e ((l+r)/2) r
  obtain ⟨a1,b1⟩ := hb l
  obtain ⟨a2,b2⟩ := hb ((l+r)/2)
  obtain ⟨a3,b3⟩ := hb r
  rw [add_sub_cancel_left] at b1 b2 b3
  rw [abs_le]
  constructor <;> linarith

private theorem haar_size (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B)
    (hlr : l ≤ r) : |haarCoef f l r| ≤ B*((r-l)/2) := by
  obtain ⟨a1,b1⟩ := int_bounds hf h0 hB (show l ≤ (l+r)/2 by linarith)
  obtain ⟨a2,b2⟩ := int_bounds hf h0 hB (show (l+r)/2 ≤ r by linarith)
  rw [show (l+r)/2-l = (r-l)/2 by ring] at b1
  rw [show r-(l+r)/2 = (r-l)/2 by ring] at b2
  unfold haarCoef
  rw [abs_le]
  constructor <;> linarith

private theorem clip_sq (hM : 0 ≤ M) (x y : ℝ) :
    min (x^2) M ≤ min (y^2) M + 2*√M*|x-y| := by
  have hs := Real.sq_sqrt hM
  have hs0 := Real.sqrt_nonneg M
  have ht : |x| ≤ |y| + |x-y| := by
    have := abs_add_le y (x-y); rwa [add_sub_cancel] at this
  have hd := abs_nonneg (x-y)
  have hy := abs_nonneg y
  rcases le_total (y^2) M with h | h
  · rw [min_eq_left h]
    have hy' : |y| ≤ √M := Real.abs_le_sqrt h
    rcases le_total |x| √M with h1 | h1
    · refine (min_le_left _ _).trans ?_
      rw [← sq_abs x, ← sq_abs y]
      nlinarith [abs_nonneg x]
    · refine (min_le_right _ _).trans ?_
      rw [← sq_abs y]
      nlinarith
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))

/-- Deterministic part of the change at one node. -/
def moveErr (B M a m δ : ℝ) : ℝ := 2*B^2*(m^3*δ) + 4*√M/√a*B*(m^2*δ)

theorem moveErr_nonneg (hB : 0 ≤ B) (hm : 0 ≤ m) (hδ : 0 ≤ δ) : 0 ≤ moveErr B M a m δ := by
  unfold moveErr; positivity

private theorem node_move (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B)
    (hM : 0 ≤ M) (ha : 0 < a) (hm : 0 < m) (hmn : m^3 = n)
    (hu : 0 < u) (hd : δ ≤ D) (hδ : 0 ≤ δ) (hlr : l < r)
    (hl : ∃ k : ℤ, l = s+k*u) (ht : ∃ k : ℤ, (l+r)/2 = s+k*u) (hr : ∃ k : ℤ, r = s+k*u) :
    nodeScore f m a b M X l ((l+r)/2) r ≤ nodeScore f m a b M X (l+δ) ((l+r)/2+δ) (r+δ) +
      moveErr B M a m δ + 2*√M/√a/m * crossMass s u D δ X l r := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  have hw := sub_pos.mpr hlr
  have hn : (0:ℝ) < n := hmn ▸ pow_pos hm 3
  have hcm : 0 ≤ crossMass s u D δ X l r := Finset.sum_nonneg fun i _ =>
    mul_nonneg (crosses_nonneg _ _ _ _) (add_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _))
  have he0 := moveErr_nonneg (M := M) (a := a) hB0 hm.le hδ
  unfold nodeScore
  rw [show r+δ-(l+δ) = r-l by ring]
  split
  case isFalse => positivity
  rename_i hband
  rw [show (l+r)/2+δ = (l+δ+(r+δ))/2 by ring, trueEnergy_half hf n hlr,
    trueEnergy_half hf n (by linarith : l+δ < r+δ), noiseEnergy_half hf X hlr,
    noiseEnergy_half hf X (by linarith : l+δ < r+δ), show r+δ-(l+δ) = r-l by ring]
  set c := haarCoef f l r
  set c' := haarCoef f (l+δ) (r+δ)
  have hc : |c-c'| ≤ 2*B*δ := haar_move hf h0 hB hδ l r
  have h1 : (n:ℝ)*(c^2/(r-l)) ≤ n*(c'^2/(r-l)) + 2*B^2*(m^3*δ) := by
    have b1 : |c| ≤ B*((r-l)/2) := haar_size hf h0 hB hlr.le
    have b2 : |c'| ≤ B*((r-l)/2) := by
      have := haar_size hf h0 hB (show l+δ ≤ r+δ by linarith)
      rwa [show r+δ-(l+δ) = r-l by ring] at this
    have b3 : c^2 - c'^2 ≤ 2*B*δ*(B*(r-l)) := by
      calc c^2-c'^2 = (c-c')*(c+c') := by ring
        _ ≤ |c-c'| * |c+c'| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ _ := mul_le_mul hc ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
    rw [hmn, ← sub_le_iff_le_add', ← mul_sub, ← sub_div]
    calc (n:ℝ)*((c^2-c'^2)/(r-l)) ≤ n*(2*B*δ*(B*(r-l))/(r-l)) := by gcongr
      _ = _ := by field_simp
  set e := errCoef f X l r
  set e' := errCoef f X (l+δ) (r+δ)
  have he : |e-e'| ≤ crossMass s u D δ X l r/n + 2*B*δ := by
    have h2 := coef_move (X := X) hu hd hδ hlr hl ht hr
    calc |e-e'| = |(sampleCoef X l r - sampleCoef X (l+δ) (r+δ)) - (c-c')| := by
          unfold e e' errCoef; congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h2 hc)
  have hz : √(n/(r-l)) ≤ m^2/√a := by
    rw [← Real.sqrt_sq (sq_nonneg m), ← Real.sqrt_div (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hw ha, ← hmn]
    nlinarith [mul_le_mul_of_nonneg_left hband.1 (pow_pos hm 3).le]
  have h2 : min (n*(e^2/(r-l))) M ≤ min (n*(e'^2/(r-l))) M +
      (4*√M/√a*B*(m^2*δ) + 2*√M/√a/m * crossMass s u D δ X l r) := by
    have hq (e : ℝ) : (n:ℝ)*(e^2/(r-l)) = (√(n/(r-l))*e)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hq, hq]
    refine (clip_sq hM _ _).trans (add_le_add_right ?_ _)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc 2*√M*(√(n/(r-l))*|e-e'|) ≤
        2*√M*(m^2/√a*(crossMass s u D δ X l r/n + 2*B*δ)) := by gcongr
      _ = _ := by rw [← hmn]; field_simp; ring
  have h3 : 0 ≤ 4*√M/√a*B*(m^2*δ) + 2*√M/√a/m * crossMass s u D δ X l r := by positivity
  unfold moveErr
  have h4 : 0 ≤ 2*B^2*(m^3*δ) := by positivity
  rw [add_assoc, add_assoc, ← min_add_add_right]
  refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
  · linarith
  · linarith

theorem crossMass_nonneg (s u D δ : ℝ) (X : Fin n → ℝ) (l r : ℝ) :
    0 ≤ crossMass s u D δ X l r := Finset.sum_nonneg fun _ _ =>
  mul_nonneg (crosses_nonneg _ _ _ _) (add_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _))

theorem crossMass_add {t : ℝ} (hl : l < t) (hr : t < r) (s u D δ : ℝ) (X : Fin n → ℝ) :
    crossMass s u D δ X l t + crossMass s u D δ X t r = crossMass s u D δ X l r := by
  unfold crossMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hit_add hl hr, ← hit_add hl hr]
  ring

theorem crossMass_le (s u D δ : ℝ) (X : Fin n → ℝ) (l r : ℝ) :
    crossMass s u D δ X l r ≤ 2 * ∑ i, crosses s u D (X i) := by
  have h (x : ℝ) : hit x l r ≤ 1 := by unfold hit; split <;> norm_num
  rw [crossMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [h (X i), h (X i-δ)]) (crosses_nonneg _ _ _ _)

/-- The band score of a halved cell after a small move of the cell. -/
theorem bisect_move (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B)
    (hM : 0 ≤ M) (ha : 0 < a) (hm : 0 < m) (hmn : m^3 = n)
    (hu : 0 < u) (hd : δ ≤ D) (hδ : 0 ≤ δ) (d : ℕ)
    (hl : ∃ k : ℤ, l = s+k*u) (hr : r = l + 2^d*u) :
    (bisect d l r).score f m a b M X l r ≤
      (bisect d (l+δ) (r+δ)).score f m a b M X (l+δ) (r+δ) +
        (2^d-1)*moveErr B M a m δ + d*(2*√M/√a/m * crossMass s u D δ X l r) := by
  induction d generalizing l r with
  | zero => simp [bisect, Tree.score, Tree.fold]
  | succ d ih =>
    have hp : 0 < 2^d*u := by positivity
    have hlr : l < r := by rw [hr, pow_succ]; linarith
    have hmid : (l+r)/2 = l+2^d*u := by rw [hr, pow_succ]; ring
    obtain ⟨k,hk⟩ := hl
    have ht : ∃ k : ℤ, (l+r)/2 = s+k*u := ⟨k+2^d, by rw [hmid, hk]; push_cast; ring⟩
    have hr' : ∃ k : ℤ, r = s+k*u := ⟨k+2^(d+1), by rw [hr, hk]; push_cast; ring⟩
    have hn := node_move (X := X) (b := b) hf h0 hB hM ha hm hmn hu hd hδ hlr ⟨k,hk⟩ ht hr'
    have hL := ih ⟨k,hk⟩ hmid
    have hR := ih ht (show r = (l+r)/2 + 2^d*u by rw [hmid, hr, pow_succ]; ring)
    have hadd := crossMass_add (l := l) (t := (l+r)/2) (r := r) (by linarith) (by linarith) s u D δ X
    unfold Tree.score at hL hR ⊢
    rw [bisect, bisect, Tree.fold, Tree.fold, show (l+δ+(r+δ))/2 = (l+r)/2+δ by ring]
    rw [← hadd] at hn ⊢
    rw [pow_succ]
    push_cast
    linarith

end OracleCount.HaarRisk
