module

public import TameBins.EdgeInterface
import Mathlib.Tactic

/-!
# The interval as a row of cells

`division : Division`. First, `λ(x) = n x f(x)` changes at most by an eighth of the mass
(`lam_right`, `lam_left`), and the mass of a stretch is about `λ` times the logarithm of the
quotient of its ends (`mass_le_log`, `log_le_mass`). So each cell multiplies `λ + 12 M₀` by at most
`2^(1/8)`, in both directions (`Cell.size`), and this is `Grows`. The row is built shell by shell
(`shells`): a row up to `w`, and a rest `[w, 2^k]` with `λ ≤ L` and a mass below `M₀`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge.Divide
open Relation (ReflTransGen)

variable {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {a b c d w x y L M₀ l : ℝ}

/-! ### `λ` and the mass -/

theorem split_rpow (h : 0 < x) (p : ℝ) : x = x ^ p * x ^ (1 - p) := by
  rw [← Real.rpow_add h]; simp

/-- `λ` rises at most like `x^(1/8)`. -/
theorem lam_up (hs : Slow f I) (hx : x ∈ I) (hy : y ∈ I) (h0 : 0 < x) (h : x ≤ y) :
    lam f n y ≤ (y / x) ^ (1 / 8 : ℝ) * lam f n x := by
  have h1 := hs.fall x hx y hy h0 h
  have hy0 := h0.trans_le h
  have e1 := split_rpow h0 (7 / 8)
  have e2 := split_rpow hy0 (7 / 8)
  norm_num at e1 e2
  have p1 : 0 < x ^ (1 / 8 : ℝ) := by positivity
  rw [Real.div_rpow hy0.le h0.le, div_mul_eq_mul_div, le_div_iff₀ p1]
  calc lam f n y * x ^ (1 / 8 : ℝ)
      = n * (y ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) * (f y * y ^ (7 / 8 : ℝ)) := by
        unfold lam; nth_rw 1 [e2]; ring
    _ ≤ n * (y ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) * (f x * x ^ (7 / 8 : ℝ)) := by gcongr
    _ = y ^ (1 / 8 : ℝ) * lam f n x := by
        unfold lam; nth_rw 4 [e1]; ring

/-- `λ` falls at most like `x^(-1/8)`. -/
theorem lam_down (hs : Slow f I) (hx : x ∈ I) (hy : y ∈ I) (h0 : 0 < x) (h : x ≤ y) :
    lam f n x ≤ (y / x) ^ (1 / 8 : ℝ) * lam f n y := by
  have h1 := hs.rise x hx y hy h0 h
  have hy0 := h0.trans_le h
  have e1 : x ^ (9 / 8 : ℝ) = x * x ^ (1 / 8 : ℝ) := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add h0, Real.rpow_one]
  have e2 : y ^ (9 / 8 : ℝ) = y * y ^ (1 / 8 : ℝ) := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hy0, Real.rpow_one]
  rw [e1, e2] at h1
  have p1 : 0 < x ^ (1 / 8 : ℝ) := by positivity
  rw [Real.div_rpow hy0.le h0.le, div_mul_eq_mul_div, le_div_iff₀ p1]
  have : (0:ℝ) ≤ n := n.cast_nonneg
  calc lam f n x * x ^ (1 / 8 : ℝ) = n * (f x * (x * x ^ (1 / 8 : ℝ))) := by unfold lam; ring
    _ ≤ n * (f y * (y * y ^ (1 / 8 : ℝ))) := by gcongr
    _ = _ := by unfold lam; ring

/-- A lower bound for the density gives one for the mass. -/
theorem le_mass (hf : Density f) (hab : a ≤ b) {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume a b)
    (h : ∀ x ∈ Icc a b, φ x ≤ n * f x) : ∫ x in a..b, φ x ≤ mass f n b - mass f n a := by
  rw [mass_sub hf, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab hφ
    (hf.integrable.intervalIntegrable.const_mul _) h

theorem no_zero (h0 : 0 < a) (h : a ≤ b) : (0:ℝ) ∉ uIcc a b := by
  rw [uIcc_of_le h]; exact fun h => absurd h.1 (not_le.2 h0)

/-- `λ` changes at most by an eighth of the mass: up. -/
theorem lam_right (hf : Density f) (hs : Slow f I) (hab : a ≤ b) (h0 : 0 < a) (hI : Icc a b ⊆ I) :
    lam f n b ≤ lam f n a + (mass f n b - mass f n a) / 8 := by
  have hb0 := h0.trans_le hab
  have hb := hI ⟨hab, le_rfl⟩
  have p1 : 0 < b ^ (1 / 8 : ℝ) := by positivity
  have h1 := le_mass (n := n) hf hab (φ := fun x => lam f n b / b ^ (1 / 8 : ℝ) * x ^ (-(7 / 8) : ℝ))
    ((intervalIntegral.intervalIntegrable_rpow (.inr (no_zero h0 hab))).const_mul _) fun x hx => by
      have hx0 := h0.trans_le hx.1
      have h2 := lam_up (n := n) hs (hI hx) hb hx0 hx.2
      rw [Real.div_rpow hb0.le hx0.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
      have e : x ^ (-(7 / 8) : ℝ) = x ^ (1 / 8 : ℝ) / x := by
        rw [← Real.rpow_sub_one hx0.ne']; norm_num
      rw [e, div_mul_div_comm, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := h2
        _ = _ := by unfold lam; ring
  rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num))] at h1
  norm_num at h1
  have h2 := lam_up (n := n) hs (hI ⟨le_rfl, hab⟩) hb h0 hab
  rw [Real.div_rpow hb0.le h0.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
  have h3 : lam f n b / b ^ (1 / 8 : ℝ) * ((b ^ (1 / 8 : ℝ) - a ^ (1 / 8 : ℝ)) * 8) =
      8 * lam f n b - 8 * (lam f n b * a ^ (1 / 8 : ℝ) / b ^ (1 / 8 : ℝ)) := by field_simp
  have h4 : lam f n b * a ^ (1 / 8 : ℝ) / b ^ (1 / 8 : ℝ) ≤ lam f n a := by
    rw [div_le_iff₀ p1]; linarith
  have h5 : lam f n b / b ^ (1 / 8 : ℝ) * ((b ^ (1 / 8 : ℝ) - a ^ (1 / 8 : ℝ)) * 8) ≤
      mass f n b - mass f n a := by simpa only [one_div, div_inv_eq_mul] using h1
  linarith

/-- `λ` changes at most by an eighth of the mass: down. -/
theorem lam_left (hf : Density f) (hs : Slow f I) (hab : a ≤ b) (h0 : 0 < a) (hI : Icc a b ⊆ I) :
    lam f n a ≤ lam f n b + (mass f n b - mass f n a) / 8 := by
  have hb0 := h0.trans_le hab
  have ha := hI ⟨le_rfl, hab⟩
  have p1 : 0 < a ^ (1 / 8 : ℝ) := by positivity
  have p2 : 0 < b ^ (1 / 8 : ℝ) := by positivity
  have h1 := le_mass (n := n) hf hab (φ := fun x => lam f n a * a ^ (1 / 8 : ℝ) * x ^ (-(9 / 8) : ℝ))
    ((intervalIntegral.intervalIntegrable_rpow (.inr (no_zero h0 hab))).const_mul _) fun x hx => by
      have hx0 := h0.trans_le hx.1
      have h2 := lam_down (n := n) hs ha (hI hx) h0 hx.1
      rw [Real.div_rpow hx0.le h0.le, div_mul_eq_mul_div, le_div_iff₀ p1] at h2
      have e : x ^ (-(9 / 8) : ℝ) = (x * x ^ (1 / 8 : ℝ))⁻¹ := by
        rw [Real.rpow_neg hx0.le, show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hx0,
          Real.rpow_one]
      rw [e, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := h2
        _ = _ := by unfold lam; ring
  rw [intervalIntegral.integral_const_mul, integral_rpow (.inr ⟨by norm_num, no_zero h0 hab⟩)] at h1
  have e (x : ℝ) (hx : 0 < x) : x ^ (-(9 / 8) + 1 : ℝ) = (x ^ (1 / 8 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hx.le]; norm_num
  rw [e a h0, e b hb0] at h1
  have h2 := lam_down (n := n) hs ha (hI ⟨hab, le_rfl⟩) h0 hab
  rw [Real.div_rpow hb0.le h0.le, div_mul_eq_mul_div, le_div_iff₀ p1] at h2
  have h3 : lam f n a * a ^ (1 / 8 : ℝ) *
      (((b ^ (1 / 8 : ℝ))⁻¹ - (a ^ (1 / 8 : ℝ))⁻¹) / (-(9 / 8) + 1)) =
      8 * lam f n a - 8 * (lam f n a * a ^ (1 / 8 : ℝ) / b ^ (1 / 8 : ℝ)) := by field_simp; ring
  have h4 : lam f n a * a ^ (1 / 8 : ℝ) / b ^ (1 / 8 : ℝ) ≤ lam f n b := by
    rw [div_le_iff₀ p2]; linarith
  linarith

theorem log_le_mass (hf : Density f) (hab : a ≤ b) (h0 : 0 < a) (h : ∀ x ∈ Icc a b, l ≤ lam f n x) :
    l * Real.log (b / a) ≤ mass f n b - mass f n a := by
  have h1 := le_mass (n := n) hf hab (φ := fun x => l * x⁻¹)
    ((intervalIntegral.intervalIntegrable_inv (fun x hx => ?_) continuousOn_id).const_mul _)
    fun x hx => ?_
  · rwa [intervalIntegral.integral_const_mul, integral_inv (no_zero h0 hab)] at h1
  · exact fun (e : x = 0) => no_zero h0 hab (e ▸ hx)
  · rw [← div_eq_mul_inv, div_le_iff₀ (h0.trans_le hx.1)]
    exact (h x hx).trans (le_of_eq (by unfold lam; ring))

theorem mass_le_log (hf : Density f) (hab : a ≤ b) (h0 : 0 < a) (h : ∀ x ∈ Icc a b, lam f n x ≤ l) :
    mass f n b - mass f n a ≤ l * Real.log (b / a) := by
  rw [mass_sub hf, ← integral_inv (no_zero h0 hab), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (hf.integrable.intervalIntegrable.const_mul _)
    ((intervalIntegral.intervalIntegrable_inv (fun x hx => ?_) continuousOn_id).const_mul _)
    fun x hx => ?_
  · exact fun (e : x = 0) => no_zero h0 hab (e ▸ hx)
  · rw [← div_eq_mul_inv, le_div_iff₀ (h0.trans_le hx.1)]
    exact (le_of_eq (by unfold lam; ring)).trans (h x hx)

/-- The factor by which `λ` changes at most if `x` is doubled. -/
def ρ : ℝ := 2 ^ (1 / 8 : ℝ)

theorem ρ_pow : ρ ^ 8 = 2 := by
  rw [ρ, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num

theorem ρ_pos : 0 < ρ := by unfold ρ; positivity

theorem ρ_le : ρ ≤ 11 / 10 := by
  by_contra! h
  have := pow_lt_pow_left₀ h (by norm_num) (show 8 ≠ 0 by norm_num)
  rw [ρ_pow] at this; norm_num at this

theorem le_ρ : 13 / 12 ≤ ρ := by
  by_contra! h
  have := pow_lt_pow_left₀ h ρ_pos.le (show 8 ≠ 0 by norm_num)
  rw [ρ_pow] at this; norm_num at this

theorem ρ_nat (j : ℕ) : ρ ^ j = 2 ^ ((j : ℝ) / 8) := by
  rw [ρ, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; ring_nf

/-- In a shell `λ` changes at most by the factor `ρ`. -/
theorem lam_shell (hf : Density f) (hs : Slow f I) (h0 : 0 < a) (hI : Icc a (2 * a) ⊆ I)
    (hx : x ∈ Icc a (2 * a)) (hy : y ∈ Icc a (2 * a)) : lam f n x ≤ ρ * lam f n y := by
  have key {u v : ℝ} (hu : 0 < u) (hv : v ≤ 2 * u) (huv : u ≤ v) : (v / u) ^ (1 / 8 : ℝ) ≤ ρ :=
    Real.rpow_le_rpow (div_nonneg (hu.le.trans huv) hu.le) (by rwa [div_le_iff₀ hu]) (by norm_num)
  have hx0 := h0.trans_le hx.1
  have hy0 := h0.trans_le hy.1
  have h1 := lam_nonneg hf n hy0.le
  rcases le_total x y with h | h
  · exact (lam_down hs (hI hx) (hI hy) hx0 h).trans
      (mul_le_mul_of_nonneg_right (key hx0 (by linarith [hx.1, hy.2]) h) h1)
  · exact (lam_up hs (hI hy) (hI hx) hy0 h).trans
      (mul_le_mul_of_nonneg_right (key hy0 (by linarith [hy.1, hx.2]) h) h1)

/-! ### Cells -/

/-- A cell of the row, dense or sparse. -/
def Cell (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) (L M₀ c d : ℝ) : Prop := 0 < c ∧ Icc c d ⊆ I ∧ 2 * c ≤ d ∧
  1 / 2 ≤ mass f n d - mass f n c ∧ (IsDense f n L M₀ c d ∨ IsSparse f n L M₀ c d)

/-- The mass of a cell, and `λ` at both ends. -/
theorem Cell.size (hf : Density f) (hs : Slow f I) (hL : 1 ≤ L) (hM : L ≤ M₀)
    (h : Cell f I n L M₀ c d) :
    mass f n d - mass f n c ≤ lam f n c + 3 * M₀ ∧ mass f n d - mass f n c ≤ lam f n d + 3 * M₀ ∧
      lam f n d + 12 * M₀ ≤ ρ * (lam f n c + 12 * M₀) ∧
      lam f n c + 12 * M₀ ≤ ρ * (lam f n d + 12 * M₀) := by
  obtain ⟨h0, hI, h2, -, h⟩ := h
  have hcd : c ≤ d := by linarith
  have p1 := lam_nonneg hf n h0.le
  have p2 := lam_nonneg hf n (h0.le.trans hcd)
  have r1 := ρ_le
  have r2 := le_ρ
  rcases h with ⟨T, t1, t2, -, t4, t5⟩ | ⟨s1, s2, s3⟩
  · have hT0 := h0.trans_le t1
    have hT : T ≤ 2 * T := by linarith
    have hI2 : Icc T (2 * T) ⊆ I := (Icc_subset_Icc t1 t2).trans hI
    have a1 := lam_right (n := n) hf hs t1 h0 ((Icc_subset_Icc le_rfl (hT.trans t2)).trans hI)
    have a2 := lam_left (n := n) hf hs t2 (by linarith) ((Icc_subset_Icc (t1.trans hT) le_rfl).trans hI)
    have a1' := lam_left (n := n) hf hs t1 h0 ((Icc_subset_Icc le_rfl (hT.trans t2)).trans hI)
    have a2' := lam_right (n := n) hf hs t2 (by linarith)
      ((Icc_subset_Icc (t1.trans hT) le_rfl).trans hI)
    have hl : T ∈ Icc T (2 * T) := ⟨le_rfl, hT⟩
    have hr : 2 * T ∈ Icc T (2 * T) := ⟨hT, le_rfl⟩
    have b1 := lam_shell (n := n) hf hs hT0 hI2 hr hl
    have b2 := lam_shell (n := n) hf hs hT0 hI2 hl hr
    have q1 := lam_nonneg hf n hT0.le
    have q2 := lam_nonneg hf n (hT0.le.trans hT)
    have key (y : ℝ) (hy : y ∈ Icc T (2 * T)) : mass f n (2 * T) - mass f n T ≤ lam f n y := by
      have h3 := mass_le_log (n := n) hf hT hT0 (l := ρ * lam f n y)
        fun x hx => lam_shell hf hs hT0 hI2 hx hy
      rw [mul_div_assoc, div_self hT0.ne', mul_one] at h3
      have h4 := Real.log_two_lt_d9
      have h5 := lam_nonneg hf n (hT0.le.trans hy.1)
      have h6 : ρ * Real.log 2 ≤ 1 := by nlinarith [Real.log_pos one_lt_two, ρ_pos]
      nlinarith
    have c1 := key _ hl
    have c2 := key _ hr
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> nlinarith [ρ_pos]
  · have a1 := s1 c ⟨le_rfl, hcd⟩
    have a2 := s1 d ⟨hcd, le_rfl⟩
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> nlinarith [ρ_pos]

/-- With `λ ≤ L` and at least the mass `M₀` an interval is long. -/
theorem long (hf : Density f) (hL : 1 ≤ L) (hM : L ≤ M₀) (h0 : 0 < c) (hcd : c ≤ d)
    (h : ∀ x ∈ Icc c d, lam f n x ≤ L) (hm : M₀ ≤ mass f n d - mass f n c) : 2 * c ≤ d := by
  have h1 := mass_le_log hf hcd h0 h
  have h2 : 1 ≤ Real.log (d / c) := by
    by_contra! h3
    nlinarith
  have h3 := (Real.le_log_iff_exp_le (div_pos (h0.trans_le hcd) h0)).1 h2
  have h4 := Real.add_one_le_exp (1:ℝ)
  have h5 : 2 ≤ d / c := by linarith
  rwa [le_div_iff₀ h0] at h5

/-- A sparse stretch is one cell or two cells. -/
theorem sparse_cells (hf : Density f) (hL : 1 ≤ L) (hM : L ≤ M₀) (h0 : 0 < c) (hcd : c ≤ d)
    (hI : Icc c d ⊆ I) (h : ∀ x ∈ Icc c d, lam f n x ≤ L) (hm : M₀ ≤ mass f n d - mass f n c)
    (hm' : mass f n d - mass f n c ≤ 3 * M₀) : ReflTransGen (Cell f I n L M₀) c d := by
  have key {c' d' : ℝ} (h1 : c ≤ c') (h2 : c' ≤ d') (h3 : d' ≤ d)
      (h4 : M₀ ≤ mass f n d' - mass f n c') (h5 : mass f n d' - mass f n c' ≤ 2 * M₀) :
      Cell f I n L M₀ c' d' := by
    have h6 : ∀ x ∈ Icc c' d', lam f n x ≤ L := fun x hx => h x ⟨h1.trans hx.1, hx.2.trans h3⟩
    exact ⟨h0.trans_le h1, (Icc_subset_Icc h1 h3).trans hI, long hf hL hM (h0.trans_le h1) h2 h6 h4,
      by linarith, .inr ⟨h6, h4, h5⟩⟩
  rcases le_or_gt (mass f n d - mass f n c) (2 * M₀) with h1 | h1
  · exact .single (key le_rfl hcd le_rfl hm h1)
  have hcont : Continuous (mass f n) :=
    continuous_const.mul (intervalIntegral.continuous_primitive
      (fun _ _ => hf.integrable.intervalIntegrable) 0)
  obtain ⟨q, hq, e⟩ := intermediate_value_Icc hcd hcont.continuousOn
    (show (mass f n c + mass f n d) / 2 ∈ Icc (mass f n c) (mass f n d) from
      ⟨by linarith, by linarith⟩)
  exact .tail (.single (key le_rfl hq.1 hq.2 (by linarith) (by linarith)))
    (key hq.1 hq.2 le_rfl (by linarith) (by linarith))

/-! ### The row -/

/-- **Shell by shell.** There is a row up to `w`, and the rest `[w,b]` has `λ ≤ L` and a mass below
`M₀`. If `w` is not the first point, then the row can take what comes after `w`. -/
theorem shells (hf : Density f) (hs : Slow f I) (hL : 1 ≤ L) (hM : L ≤ M₀) (h0 : 0 < a) (m : ℕ) :
    Icc a (2 ^ m * a) ⊆ I → ∃ w ∈ Icc a (2 ^ m * a), ReflTransGen (Cell f I n L M₀) a w ∧
      (w = a ∨ ∀ e, w ≤ e → Icc a e ⊆ I → (∀ x ∈ Icc w e, lam f n x ≤ L) →
        mass f n e - mass f n w ≤ M₀ → ReflTransGen (Cell f I n L M₀) a e) ∧
      (w < 2 ^ m * a → ∀ x ∈ Icc w (2 ^ m * a), lam f n x ≤ L) ∧
      mass f n (2 ^ m * a) - mass f n w < M₀ := by
  induction m with
  | zero =>
    intro _
    refine ⟨a, by simp, .refl, .inl rfl, fun h => absurd h (by simp), ?_⟩
    simp only [pow_zero, one_mul, sub_self]; linarith
  | succ m ih =>
    intro hI
    have e : 2 ^ (m + 1) * a = 2 * (2 ^ m * a) := by ring
    rw [e] at hI ⊢
    set b := 2 ^ m * a
    have hb0 : 0 < b := by positivity
    have hb : b ≤ 2 * b := by linarith
    obtain ⟨w, hw, w1, w2, w3, w4⟩ := ih ((Icc_subset_Icc le_rfl hb).trans hI)
    have hw0 := h0.trans_le hw.1
    have hI2 : Icc b (2 * b) ⊆ I := (Icc_subset_Icc (hw.1.trans hw.2) le_rfl).trans hI
    by_cases hd : ∃ x ∈ Icc b (2 * b), L ≤ lam f n x
    · -- a dense shell ends a cell
      obtain ⟨x, hx, hx1⟩ := hd
      have key (e : ℝ) (he : 2 * b ≤ e) (hIe : Icc a e ⊆ I) (hm : mass f n e - mass f n (2 * b) ≤ M₀) :
          Cell f I n L M₀ w e := by
        refine ⟨hw0, (Icc_subset_Icc hw.1 le_rfl).trans hIe, by linarith [hw.2], ?_,
          .inl ⟨b, hw.2, he, ⟨x, hx, hx1⟩, w4.le, hm⟩⟩
        have h1 := log_le_mass (n := n) hf hb hb0 (l := L / ρ) fun y hy => by
          rw [div_le_iff₀ ρ_pos, mul_comm]
          exact hx1.trans (lam_shell hf hs hb0 hI2 hx hy)
        rw [mul_div_assoc, div_self hb0.ne', mul_one] at h1
        have h2 := Real.log_two_gt_d9
        have h3 : 10 / 11 ≤ L / ρ := by
          rw [le_div_iff₀ ρ_pos]; linarith [ρ_le]
        have h4 := mass_mono hf n hw.2
        have h5 := mass_mono hf n he
        nlinarith
      refine ⟨2 * b, ⟨by linarith [hw.1, hw.2], le_rfl⟩, w1.tail (key _ le_rfl hI (by linarith)),
        .inr fun e he hIe _ hm => w1.tail (key e he hIe hm), fun h => absurd h (lt_irrefl _), by linarith⟩
    push Not at hd
    have h1 : ∀ x ∈ Icc w (2 * b), lam f n x ≤ L := by
      intro x hx
      rcases le_or_gt b x with h | h
      · exact (hd x ⟨h, hx.2⟩).le
      · exact w3 (hx.1.trans_lt h) x ⟨hx.1, h.le⟩
    have h2 := mass_le_log hf hb hb0 fun x hx => (hd x hx).le
    rw [mul_div_assoc, div_self hb0.ne', mul_one] at h2
    have h3 : mass f n (2 * b) - mass f n b ≤ L := by nlinarith [Real.log_two_lt_d9]
    rcases lt_or_ge (mass f n (2 * b) - mass f n w) M₀ with h4 | h4
    · exact ⟨w, ⟨hw.1, hw.2.trans hb⟩, w1, w2, fun _ => h1, h4⟩
    -- a sparse cell
    have hwb : w ≤ 2 * b := hw.2.trans hb
    have key (e : ℝ) (he : 2 * b ≤ e) (hIe : Icc a e ⊆ I) (hl : ∀ x ∈ Icc (2 * b) e, lam f n x ≤ L)
        (hm : mass f n e - mass f n (2 * b) ≤ M₀) : ReflTransGen (Cell f I n L M₀) a e := by
      refine w1.trans (sparse_cells hf hL hM hw0 (hwb.trans he)
        ((Icc_subset_Icc hw.1 le_rfl).trans hIe) (fun x hx => ?_) ?_ (by linarith))
      · rcases le_total x (2 * b) with h | h
        exacts [h1 x ⟨hx.1, h⟩, hl x ⟨h, hx.2⟩]
      · linarith [mass_mono hf n he]
    refine ⟨2 * b, ⟨by linarith [hw.1, hw.2], le_rfl⟩, key _ le_rfl hI (fun x hx => ?_) (by linarith),
      .inr key, fun h => absurd h (lt_irrefl _), by linarith⟩
    exact h1 x ⟨hwb.trans hx.1, hx.2⟩

/-- A chain as a sequence. -/
theorem to_seq {R : ℝ → ℝ → Prop} (h : ReflTransGen R a b) :
    ∃ (N : ℕ) (y : ℕ → ℝ), y 0 = a ∧ y N = b ∧ ∀ k < N, R (y k) (y (k + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun k hk => absurd hk (by omega)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨N, y, h1, h2, h3⟩ := ih
    refine ⟨N + 1, fun k => if k ≤ N then y k else c, by simp [h1], by simp, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · simpa [hk.le, Nat.succ_le_of_lt hk] using h3 k hk
    · simpa [h2] using hbc

/-- The cells of a row grow slowly from both ends. -/
theorem grows (hf : Density f) (hs : Slow f I) (hL : 1 ≤ L) (hM : L ≤ M₀) {N : ℕ} {y : ℕ → ℝ}
    (hy : ∀ k < N, Cell f I n L M₀ (y k) (y (k + 1))) : Grows f n (12 * M₀) N y := by
  have hc := fun k hk => (hy k hk).size hf hs hL hM
  have h1 : ∀ j ≤ N, lam f n (y j) + 12 * M₀ ≤ ρ ^ j * (lam f n (y 0) + 12 * M₀) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h2 := (hc j hj).2.2.1
      have h3 := mul_le_mul_of_nonneg_left (ih (by omega)) ρ_pos.le
      rw [pow_succ]; linarith
  have h2 : ∀ m ≤ N, lam f n (y (N - m)) + 12 * M₀ ≤ ρ ^ m * (lam f n (y N) + 12 * M₀) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h2 := (hc (N - (m + 1)) (by omega)).2.2.2
      rw [show N - (m + 1) + 1 = N - m by omega] at h2
      have h3 := mul_le_mul_of_nonneg_left (ih (by omega)) ρ_pos.le
      rw [pow_succ]; linarith
  have hC {z : ℝ} (hz : 0 ≤ lam f n z) (j : ℕ) : ρ ^ j * (lam f n z + 12 * M₀) ≤
      12 * M₀ * (1 + lam f n z) * 2 ^ ((j : ℝ) / 8) := by
    rw [← ρ_nat, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ρ_pos.le _)
    nlinarith
  intro j hj
  have p0 := lam_nonneg hf n (hy 0 (by omega)).1.le
  have pN : 0 ≤ lam f n (y N) := by
    have h3 := hy (N - 1) (by omega)
    rw [show N - 1 + 1 = N by omega] at h3
    exact lam_nonneg hf n (by linarith [h3.1, h3.2.2.1])
  constructor
  · refine le_trans ?_ (hC p0 j)
    linarith [h1 j hj.le, (hc j hj).1]
  · refine le_trans ?_ (hC pN (N - 1 - j))
    have h3 := h2 (N - 1 - j) (by omega)
    rw [show N - (N - 1 - j) = j + 1 by omega] at h3
    linarith [(hc j hj).2.1]

end TameBins.Edge.Divide

namespace TameBins.Edge
open Divide

/-- **The interval as a row of cells.** -/
theorem division : Division := by
  intro L M₀ hL hM
  refine ⟨12 * M₀, by linarith, fun f I n i j hf hs hn hij hI => ?_⟩
  have h0 : (0:ℝ) < 2 ^ i := by positivity
  have e : (2:ℝ) ^ j = 2 ^ (j - i).toNat * 2 ^ i := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  obtain ⟨w, hw, w1, w2, w3, w4⟩ := shells (n := n) hf hs hL hM h0 (j - i).toNat (by rwa [← e])
  rw [← e] at hw w3 w4
  rcases w2 with rfl | w2
  · left; linarith
  right
  have h1 : Relation.ReflTransGen (Cell f I n L M₀) (2 ^ i) (2 ^ j) := by
    rcases hw.2.eq_or_lt with h | h
    · exact h ▸ w1
    · exact w2 _ hw.2 hI (w3 h) w4.le
  obtain ⟨N, y, y1, y2, y3⟩ := to_seq h1
  exact ⟨N, y, y1, y2, grows hf hs hL hM y3, fun k hk => ⟨(y3 k hk).2.2.1, (y3 k hk).2.2.2⟩⟩

end TameBins.Edge
