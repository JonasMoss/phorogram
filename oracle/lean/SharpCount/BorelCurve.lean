module

public import SharpCount.BorelCharge
public import SharpCount.CompletionSplit
public import H1Counts.Compete
import Mathlib.Tactic

/-! # The fitted curve on an interval where f is positive

The curve is defined on [l,r] in probability time and is constant outside. So its energy on [0,1]
is the loss on [l,r] divided by the minimum of f. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {f g u : ℝ → ℝ} {X : Fin n → ℝ} {C : Bins} {T lo hi l r x E p q a b : ℝ}

/-- Closest point of [p,q]. -/
def clamp (p q t : ℝ) : ℝ := max p (min q t)

theorem clamp_mem (h : p ≤ q) (t : ℝ) : clamp p q t ∈ Icc p q :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clamp_eq {t : ℝ} (h : t ∈ Icc p q) : clamp p q t = t := by
  rw [clamp, min_eq_right h.2, max_eq_right h.1]

theorem clamp_mono (p q : ℝ) : Monotone (clamp p q) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clamp_sub {s t : ℝ} (h : s ≤ t) : clamp p q t - clamp p q s ≤ t - s := by
  unfold clamp
  rcases le_total p (min q s) with h1 | h1 <;> rcases le_total p (min q t) with h2 | h2 <;>
  rcases le_total q s with h3 | h3 <;> rcases le_total q t with h4 | h4 <;>
  simp_all only [max_eq_left, max_eq_right, min_eq_left, min_eq_right] <;> linarith

/-- A constant extension has the same energy. -/
theorem energy_clamp (hu : HasEnergyOn u p q E) (hpq : p ≤ q) (a b : ℝ) :
    HasEnergyOn (fun t => u (clamp p q t)) a b E := by
  classical
  refine ⟨hu.nonneg, ?_⟩
  intro ι _ s t h
  let J := {i : ι // clamp p q (s i) < clamp p q (t i)}
  have hd : DisjointIntervals p q (fun i : J => clamp p q (s i)) (fun i => clamp p q (t i)) := by
    refine ⟨fun i => (clamp_mem hpq _).1, fun i => i.2, fun i => (clamp_mem hpq _).2, ?_⟩
    intro i j hij
    exact (h.sep fun h' => hij (Subtype.ext h')).imp (fun h => clamp_mono p q h)
      fun h => clamp_mono p q h
  refine le_trans ?_ (hu.bound hd)
  let φ (i : ι) : ℝ := (u (clamp p q (t i)) - u (clamp p q (s i)))^2 /
    (clamp p q (t i) - clamp p q (s i))
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => clamp p q (s i) < clamp p q (t i)), φ i =
      ∑ i : J, φ i := Finset.sum_subtype _ (fun i => by simp) φ
  change _ ≤ ∑ i : J, φ i
  rw [← h1, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hi) (clamp_sub (h.lt i).le)
  · have : clamp p q (s i) = clamp p q (t i) :=
      le_antisymm (clamp_mono p q (h.lt i).le) (not_lt.mp hi)
    simp [this]

/-- The fitted curve of C on [l,r] in probability time, constant outside. -/
def spotCurve (f : ℝ → ℝ) (X : Fin n → ℝ) (C : Bins) (T l r y : ℝ) : ℝ :=
  curve f X C T l r (clamp (T*prim f l) (T*prim f r) (T*y))/√T

theorem spotCurve_energy (s : Spot f lo hi l r) (hD : Dens f g) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hC : FreePartition C) :
    HasEnergyOn (spotCurve f X C T l r) 0 1 ((n:ℝ)*histLoss f X C/lo) := by
  have h1 := s.curve_energy (X := X) hD hT hn hC le_rfl s.lt.le le_rfl
  have hi : IntervalIntegrable (fun z => (histogram X C z - f z)^2) volume 0 1 :=
    (hC.integrate X (fun c z => (c - f z)^2) (by intro c; have := hD.cont; fun_prop)).1
  have h2 : (∫ z in l..r, (histogram X C z - f z)^2) ≤ histLoss f X C :=
    intervalIntegral.integral_mono_interval s.left s.lt.le s.right
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
  have h3 := h1.mono le_rfl le_rfl (E' := (n:ℝ)*histLoss f X C/lo) (by have := s.pos; gcongr)
  have h4 := (energy_clamp h3 (mul_le_mul_of_nonneg_left (hD.mono s.lt.le) hT.le) 0 (0+T)).rescale
    hT 0
  simp only [zero_add, sub_zero] at h4
  exact h4

theorem root_cube (hT : 0 < T) (hn : (n:ℝ) = T^3) : √(n:ℝ) = T*√T := by
  rw [hn, show T^3 = T^2*T by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]

/-- On [l,r] the curve gives the fitted count. -/
theorem spotCurve_fit (s : Spot f lo hi l r) (hD : Dens f g) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hx : x ∈ Icc l r) :
    fitAt n (spotCurve f X C T l r) (n*prim f x) = n*∫ z in (0:ℝ)..x, histogram X C z := by
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have h1 : T*prim f x ∈ Icc (T*prim f l) (T*prim f r) :=
    ⟨mul_le_mul_of_nonneg_left (hD.mono hx.1) hT.le, mul_le_mul_of_nonneg_left (hD.mono hx.2) hT.le⟩
  have h2 : √T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  rw [fitAt, mul_div_cancel_left₀ _ hn0.ne', spotCurve, clamp_eq h1, s.curve_eq hD hT hx,
    root_cube hT hn, hn]
  field_simp
  ring

/-! ### Counts in probability time -/

theorem scaled_lt (hD : Dens f g) (hpos : ∀ i, 0 < f (X i)) (hn : 0 < n) (i : Fin n) :
    scaled (fun i => prim f (X i)) i < n*prim f x ↔ X i < x := by
  rw [scaled, mul_lt_mul_iff_right₀ (by exact_mod_cast hn)]
  exact ⟨fun h => lt_of_not_ge fun hle => (hD.mono hle).not_gt h,
    fun h => hD.prim_lt h (.inl (hpos i))⟩

theorem scaled_le (hD : Dens f g) (hpos : ∀ i, 0 < f (X i)) (hn : 0 < n) (i : Fin n) :
    scaled (fun i => prim f (X i)) i ≤ n*prim f x ↔ X i ≤ x := by
  rw [scaled, mul_le_mul_iff_right₀ (by exact_mod_cast hn)]
  exact ⟨fun h => le_of_not_gt fun hlt => (hD.prim_lt hlt (.inr (hpos i))).not_ge h,
    fun h => hD.mono h⟩

theorem countLt_scaled (hD : Dens f g) (hpos : ∀ i, 0 < f (X i)) (hn : 0 < n) (x : ℝ) :
    countLt (scaled fun i => prim f (X i)) (n*prim f x) = countLt X x := by
  simp only [countLt, scaled_lt hD hpos hn]

theorem countLe_scaled (hD : Dens f g) (hpos : ∀ i, 0 < f (X i)) (hn : 0 < n) (x : ℝ) :
    countLe (scaled fun i => prim f (X i)) (n*prim f x) = countLe X x := by
  simp only [countLe, scaled_le hD hpos hn]

end OracleCount.SharpCount
