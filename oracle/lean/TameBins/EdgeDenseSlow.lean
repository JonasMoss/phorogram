module

public import TameBins.EdgeInterface
public import TameBins.LongMonoGain
public import TameBins.ZoneCompEvent
import Mathlib.Tactic

/-!
# Dense cells: the geometry of a shell

If `t f(t)` varies slowly, a shell `[T,2T]` is one zone (`shell_zone`), its mass is of the order of
`λ(T) = T n f(T)`, and `λ(T) = 25 K³` for its number `K` of units (`lam_eq`). For a place `p` in the
shell, `Φ(l) = n |∫_p^l |f - f(p)||` is at least a multiple of the mass between `l` and the cell,
if `l` is outside of the cell by a factor of 2 (`bend_left`, `bend_right`).
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TameBins.Edge.Dense
open Zone (IsZone unit units)
open Long (bend)

variable {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {T c d l r p x y : ℝ}

/-- `I` without the pole. -/
def off (I : Set ℝ) : Set ℝ := I ∩ Ioi 0

theorem fall (h : Slow f I) (hx : x ∈ off I) (hy : y ∈ off I) (hxy : x ≤ y) :
    f y ≤ f x * (x / y) ^ (7 / 8 : ℝ) := by
  have hx0 : 0 < x := hx.2
  have hy0 : 0 < y := hy.2
  rw [Real.div_rpow hx0.le hy0.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h.fall x hx.1 y hy.1 hx0 hxy

theorem rise (h : Slow f I) (hx : x ∈ off I) (hy : y ∈ off I) (hxy : x ≤ y) :
    f x * (x / y) ^ (9 / 8 : ℝ) ≤ f y := by
  have hx0 : 0 < x := hx.2
  have hy0 : 0 < y := hy.2
  rw [Real.div_rpow hx0.le hy0.le, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact h.rise x hx.1 y hy.1 hx0 hxy

theorem anti (h : Slow f I) : AntitoneOn f (off I) := fun x hx y hy hxy => by
  have hx0 : 0 < x := hx.2
  refine (fall h hx hy hxy).trans (mul_le_of_le_one_right (h.pos x hx.1 hx0).le ?_)
  exact Real.rpow_le_one (div_nonneg hx0.le (hx0.le.trans hxy))
    ((div_le_one (hx0.trans_le hxy)).2 hxy) (by norm_num)

/-- A power of a fraction, compared with a fraction. -/
theorem rpow_le_of {a b : ℝ} {j k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : k ≠ 0)
    (h : a ^ j ≤ b ^ k) : a ^ (j / k : ℝ) ≤ b := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine (pow_le_pow_iff_left₀ (by positivity) hb hk).1 ?_
  rwa [← Real.rpow_natCast, ← Real.rpow_mul ha, div_mul_cancel₀ _ hk', Real.rpow_natCast]

theorem le_rpow_of {a b : ℝ} {j k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : k ≠ 0)
    (h : b ^ k ≤ a ^ j) : b ≤ a ^ (j / k : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine (pow_le_pow_iff_left₀ hb (by positivity) hk).1 ?_
  rwa [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha, div_mul_cancel₀ _ hk', Real.rpow_natCast]

/-- At a larger place, by a factor of at least `4/3`, the density is smaller by a factor. -/
theorem drop (h : Slow f I) (hx : x ∈ off I) (hy : y ∈ off I) (hxy : 4 * x ≤ 3 * y) :
    f y ≤ 4 / 5 * f x := by
  have hx0 : 0 < x := hx.2
  have hy0 : 0 < y := hy.2
  have h1 : (3 / 4 : ℝ) ^ (7 / 8 : ℝ) ≤ 4 / 5 := by
    have := rpow_le_of (a := 3 / 4) (b := 4 / 5) (j := 7) (k := 8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact_mod_cast this
  have h2 : (x / y) ^ (7 / 8 : ℝ) ≤ (3 / 4 : ℝ) ^ (7 / 8 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hy0]; linarith) (by norm_num)
  have h3 := h.pos x hx.1 hx0
  calc _ ≤ f x * (x / y) ^ (7 / 8 : ℝ) := fall h hx hy (by linarith)
    _ ≤ f x * (4 / 5) := by gcongr; exact h2.trans h1
    _ = _ := mul_comm _ _

/-- At a larger place, by a factor of at most 2, the density is not much smaller. -/
theorem keep (h : Slow f I) (hx : x ∈ off I) (hy : y ∈ off I) (hxy : x ≤ y) (h2 : y ≤ 2 * x) :
    16 / 35 * f x ≤ f y := by
  have hx0 : 0 < x := hx.2
  have hy0 : 0 < y := hy.2
  have h1 : (16 / 35 : ℝ) ≤ (1 / 2 : ℝ) ^ (9 / 8 : ℝ) := by
    have := le_rpow_of (a := 1 / 2) (b := 16 / 35) (j := 9) (k := 8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact_mod_cast this
  have h2 : (1 / 2 : ℝ) ^ (9 / 8 : ℝ) ≤ (x / y) ^ (9 / 8 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by rw [le_div_iff₀ hy0]; linarith) (by norm_num)
  have h3 := h.pos x hx.1 hx0
  calc _ = f x * (16 / 35) := mul_comm _ _
    _ ≤ f x * (x / y) ^ (9 / 8 : ℝ) := by gcongr; exact h1.trans h2
    _ ≤ _ := rise h hx hy hxy

theorem Icc_off (h : Slow f I) (hx : x ∈ off I) (hy : y ∈ I) : Icc x y ⊆ off I := fun _ hz =>
  ⟨h.interval.out hx.1 hy hz, lt_of_lt_of_le hx.2 hz.1⟩

/-- **A shell is one zone.** -/
theorem shell_zone (h : Slow f I) (hT : T ∈ off I) (hT2 : 2 * T ∈ I) :
    IsZone f (f T) (f T / (5 * T)) T (2 * T) := by
  have hT0 : 0 < T := hT.2
  have hφ := h.pos T hT.1 hT0
  have hs := Icc_off h hT hT2
  refine ⟨by linarith, by positivity, fun x hx => ?_, fun x hx => anti h hT (hs hx) hx.1,
    .inr fun x hx y hy hxy => ⟨?_, ?_⟩⟩
  · linarith [keep h hT (hs hx) hx.1 hx.2]
  · have hx0 : 0 < x := (hs hx).2
    have hy0 : 0 < y := (hs hy).2
    have k1 := keep h hT (hs hx) hx.1 hx.2
    have k2 := fall h (hs hx) (hs hy) hxy
    have k3 : (x / y) ^ (7 / 8 : ℝ) ≤ 1 + 7 / 8 * (x / y - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := x / y - 1) (p := 7 / 8)
        (by linarith [div_pos hx0 hy0]) (by norm_num) (by norm_num)
      rwa [add_sub_cancel] at this
    have hfx := h.pos x (hs hx).1 hx0
    have k4 : f x * (7 / 8 * ((y - x) / y)) ≤ f x - f y := by
      have := k2.trans (mul_le_mul_of_nonneg_left k3 hfx.le)
      have e : (y - x) / y = 1 - x / y := by field_simp
      rw [e]; linarith
    refine le_trans ?_ k4
    have k5 : (y - x) / (2 * T) ≤ (y - x) / y := by
      have := sub_nonneg.2 hxy
      gcongr; exact hy.2
    have k6 : 0 ≤ (y - x) / (2 * T) := div_nonneg (sub_nonneg.2 hxy) (by positivity)
    calc _ = 16 / 35 * f T * (7 / 8 * ((y - x) / (2 * T))) := by field_simp; ring
      _ ≤ _ := by gcongr
  · have hx0 : 0 < x := (hs hx).2
    have hy0 : 0 < y := (hs hy).2
    have k2 := rise h (hs hx) (hs hy) hxy
    have k3 : 1 + 9 / 8 * (x / y - 1) ≤ (x / y) ^ (9 / 8 : ℝ) := by
      have := one_add_mul_self_le_rpow_one_add (s := x / y - 1) (p := 9 / 8)
        (by linarith [div_pos hx0 hy0]) (by norm_num)
      rwa [add_sub_cancel] at this
    have hfx := h.pos x (hs hx).1 hx0
    have k4 : f x - f y ≤ f x * (9 / 8 * ((y - x) / y)) := by
      have := (mul_le_mul_of_nonneg_left k3 hfx.le).trans k2
      have e : (y - x) / y = 1 - x / y := by field_simp
      rw [e]; linarith
    refine k4.trans ?_
    have k5 : (y - x) / y ≤ (y - x) / T := by
      have := sub_nonneg.2 hxy
      gcongr; exact hy.1
    have k6 : 0 ≤ (y - x) / T := div_nonneg (sub_nonneg.2 hxy) hT0.le
    have k7 := anti h hT (hs hx) hx.1
    calc _ ≤ f T * (9 / 8 * ((y - x) / T)) := by
          have : 0 ≤ (y - x) / y := div_nonneg (sub_nonneg.2 hxy) hy0.le
          gcongr
      _ ≤ f T * (8 / 5 * ((y - x) / T)) :=
        mul_le_mul_of_nonneg_left (by linarith) hφ.le
      _ = _ := by field_simp

/-- **`λ` in terms of the number of units.** -/
theorem lam_eq (h : Slow f I) (hn : 0 < n) (hT : T ∈ off I) (hT2 : 2 * T ∈ I) :
    lam f n T = 25 * units n (f T) (f T / (5 * T)) T (2 * T) ^ 3 := by
  have hT0 : 0 < T := hT.2
  have hZ := shell_zone h hT hT2
  have hφ := h.pos T hT.1 hT0
  have h1 := Zone.unit_cube hn hφ hZ.slope_pos
  have h2 := Zone.unit_pos hn hφ hZ.slope_pos
  have h3 : units n (f T) (f T / (5 * T)) T (2 * T) = T / unit n (f T) (f T / (5 * T)) := by
    rw [units]; congr 1; ring
  rw [h3, lam]
  set u := unit n (f T) (f T / (5 * T))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp at h1 ⊢
  nlinarith

theorem int_f (hf : Density f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.integrable.intervalIntegrable

/-- The mass of a shell. -/
theorem shell_mass (hf : Density f) (h : Slow f I) (hT : T ∈ off I) (hT2 : 2 * T ∈ I) :
    lam f n T / 4 ≤ mass f n (2 * T) - mass f n T ∧ mass f n (2 * T) - mass f n T ≤ lam f n T := by
  have hT0 : 0 < T := hT.2
  have hZ := shell_zone h hT hT2
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hle : T ≤ 2 * T := by linarith
  have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const (int_f hf _ _) hZ.low
  have h2 := intervalIntegral.integral_mono_on hle (int_f hf _ _) intervalIntegrable_const hZ.top
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  rw [mass_sub hf, lam]
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hn'; linarith
  · have := mul_le_mul_of_nonneg_left h2 hn'; linarith

theorem lam_top (h : Slow f I) (hT : T ∈ off I) (hx : x ∈ off I) (h1 : T ≤ x) (h2 : x ≤ 2 * T) :
    lam f n x ≤ 2 * lam f n T := by
  have hT0 : 0 < T := hT.2
  have h3 := anti h hT hx h1
  have h4 := h.pos x hx.1 hx.2
  have h5 := h.pos T hT.1 hT0
  have h6 : (n : ℝ) * f x ≤ n * f T := by gcongr
  calc lam f n x ≤ 2 * T * (n * f T) := mul_le_mul h2 h6 (by positivity) (by positivity)
    _ = _ := by rw [lam]; ring

/-! ## The places outside of the cell -/

/-- **To the left of the cell.** -/
theorem bend_left (hf : Density f) (h : Slow f I) (hl : l ∈ off I) (hlc : 2 * l ≤ c)
    (hp : p ∈ off I) (hcp : c ≤ p) :
    (mass f n c - mass f n l) / 16 ≤ n * bend f p l := by
  have hl0 : 0 < l := hl.2
  have hs := Icc_off h hl hp.1
  set m := (l + c) / 2 with hm
  have k1 : l ≤ m := by linarith
  have k2 : m ≤ c := by linarith
  have hi (a b : ℝ) := int_f hf a b
  have hg (a b : ℝ) : IntervalIntegrable (fun x => |f x - f p|) volume a b :=
    ((hi a b).sub intervalIntegrable_const).abs
  -- the outer half has the larger mass
  have a1 : ∫ x in m..c, f x ≤ ∫ x in l..m, f x := by
    have b1 := intervalIntegral.integral_mono_on k2 (hi _ _) (intervalIntegrable_const (c := f m))
      fun x hx => anti h (hs ⟨k1, by linarith⟩) (hs ⟨by linarith [hx.1], by linarith [hx.2]⟩) hx.1
    have b2 := intervalIntegral.integral_mono_on k1 (intervalIntegrable_const (c := f m)) (hi _ _)
      fun x hx => anti h (hs ⟨hx.1, by linarith [hx.2]⟩) (hs ⟨k1, by linarith⟩) hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at b1 b2
    have e : m - l = c - m := by rw [hm]; ring
    rw [e] at b2
    linarith
  have a2 : 1 / 5 * ∫ x in l..m, f x ≤ ∫ x in l..m, |f x - f p| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on k1 ((hi _ _).const_mul _) (hg _ _) fun x hx => ?_
    have := drop h (hs ⟨hx.1, by linarith [hx.2]⟩) hp (by linarith [hx.2])
    exact le_trans (by linarith) (le_abs_self _)
  have a3 : 0 ≤ ∫ x in m..p, |f x - f p| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
  have a4 : 0 ≤ ∫ x in l..m, f x := intervalIntegral.integral_nonneg k1 fun x _ => hf.nonneg x
  have a5 : bend f p l = (∫ x in l..m, |f x - f p|) + ∫ x in m..p, |f x - f p| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg _ _) (hg _ _), bend,
      intervalIntegral.integral_symm, abs_neg, abs_of_nonneg
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)]
  rw [mass_sub hf, ← intervalIntegral.integral_add_adjacent_intervals (hi l m) (hi m c), a5,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg

/-- **To the right of the cell.** -/
theorem bend_right (hf : Density f) (h : Slow f I) (hd : d ∈ off I) (hr : r ∈ I) (hdr : 2 * d ≤ r)
    (hp : p ∈ off I) (hpd : p ≤ d) :
    (mass f n r - mass f n d) / 16 ≤ n * bend f p r := by
  have hd0 : 0 < d := hd.2
  have hs := Icc_off h hp hr
  set m := 3 / 2 * d with hm
  have hi (a b : ℝ) := int_f hf a b
  have hg (a b : ℝ) : IntervalIntegrable (fun x => |f x - f p|) volume a b :=
    ((hi a b).sub intervalIntegrable_const).abs
  have a1 : ∫ x in d..m, f x ≤ 35 / 16 * ∫ x in m..2 * d, f x := by
    have b1 := intervalIntegral.integral_mono_on (show d ≤ m by linarith) (hi _ _)
      (intervalIntegrable_const (c := f d))
      fun x hx => anti h hd (hs ⟨by linarith [hx.1], by linarith [hx.2]⟩) hx.1
    have b2 := intervalIntegral.integral_mono_on (show m ≤ 2 * d by linarith)
      (intervalIntegrable_const (c := f (2 * d))) (hi _ _)
      fun x hx => anti h (hs ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (hs ⟨by linarith, by linarith⟩) hx.2
    have b3 := keep h hd (hs ⟨by linarith, by linarith⟩ : 2 * d ∈ off I) (by linarith) le_rfl
    rw [intervalIntegral.integral_const, smul_eq_mul] at b1 b2
    have b4 := mul_le_mul_of_nonneg_left b3 hd0.le
    have e1 : m - d = d / 2 := by rw [hm]; ring
    have e2 : 2 * d - m = d / 2 := by rw [hm]; ring
    rw [e1] at b1
    rw [e2] at b2
    linarith
  have a2 : 1 / 4 * ∫ x in m..r, f x ≤ ∫ x in m..r, |f x - f p| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) ((hi _ _).const_mul _) (hg _ _)
      fun x hx => ?_
    have := drop h hp (hs ⟨by linarith [hx.1], hx.2⟩) (by linarith [hx.1])
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have a3 : 0 ≤ ∫ x in p..m, |f x - f p| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
  have a4 : 0 ≤ ∫ x in m..2 * d, f x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => hf.nonneg x
  have a6 : 0 ≤ ∫ x in 2 * d..r, f x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => hf.nonneg x
  have a7 := intervalIntegral.integral_add_adjacent_intervals (hi m (2 * d)) (hi (2 * d) r)
  have a5 : bend f p r = (∫ x in p..m, |f x - f p|) + ∫ x in m..r, |f x - f p| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg _ _) (hg _ _), bend, abs_of_nonneg
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)]
  rw [mass_sub hf, ← intervalIntegral.integral_add_adjacent_intervals (hi d m) (hi m r), a5,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg

/-- Beyond the cell `f` is far from its values in the shell. -/
theorem far_ratio (h : Slow f I) (hp : p ∈ off I) {z : ℝ} (hx : x ∈ off I)
    (hz : x < z ∧ 2 * z ≤ p ∨ 2 * p ≤ z ∧ z < x) : 1 / 5 * f x ≤ |f x - f p| := by
  have hx0 : 0 < x := hx.2
  have hp0 : 0 < p := hp.2
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := drop h hx hp (by linarith)
    exact le_trans (by linarith) (le_abs_self _)
  · have := drop h hp hx (by linarith)
    have := h.pos x hx.1 hx0
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

end TameBins.Edge.Dense
