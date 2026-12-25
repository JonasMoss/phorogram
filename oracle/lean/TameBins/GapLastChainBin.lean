module

public import TameBins.GapLastInterface
public import TameBins.GapLastChainIneq
import Mathlib.Tactic

/-!
# One bin near a critical end

Section 2 of `oracle/notes/gap-critical-lean.md`. `f` is `Near` an end, `F` is a primitive of `f`, and
a bin `[a,b)` has the content `κ > 0`. `El` and `Er` are the energies at its two ends. `phi` is the
bound `Φ`. If the right end and its energy move with the speeds `x'`, `e'` in the cone
`Φ(x,E) x' < x² e' + 2 x E x'`, then so do the left end and its energy (`Prim.move`).
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Chain
open Edge (Kind)

variable {k : Kind} {f F : ℝ → ℝ} {R κ a b x : ℝ}

/-- A primitive of `f` in the zone. -/
structure Prim (k : Kind) (f F : ℝ → ℝ) (R : ℝ) : Prop where
  near : Near k f R
  der : ∀ x ∈ zone R k, HasDerivAt F (f x) x

def ht (κ a b : ℝ) : ℝ := κ / (b - a)
def av (F : ℝ → ℝ) (a b : ℝ) : ℝ := (F b - F a) / (b - a)
/-- The energy at the right end of a bin. -/
def Er (f F : ℝ → ℝ) (κ a b : ℝ) : ℝ := ht κ a b ^ 2 - 2 * ht κ a b * av F a b + 2 * ht κ a b * f b
/-- The energy at the left end of a bin. -/
def El (f F : ℝ → ℝ) (κ a b : ℝ) : ℝ := ht κ a b ^ 2 - 2 * ht κ a b * av F a b + 2 * ht κ a b * f a
/-- The loss of a bin. -/
def cost (F : ℝ → ℝ) (κ a b : ℝ) : ℝ := κ ^ 2 / (b - a) - 2 * κ * av F a b

/-- The lower bound for the speed of `x² E`. -/
def phi (f : ℝ → ℝ) : Kind → ℝ → ℝ → ℝ
  | .pole, _, _ => 0
  | .tail, x, E => x * (E / 16 - f x * √E)

/-! ## Monotone functions -/

theorem le_of_der {u u' : ℝ → ℝ} (hab : a ≤ b) (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x)
    (h : ∀ x ∈ Icc a b, 0 ≤ u' x) : u a ≤ u b := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hu x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  rw [(hu x (interior_subset hx)).deriv]
  exact h x (interior_subset hx)

namespace Prim

theorem sub (_ : Prim k f F R) (ha : a ∈ zone R k) (hb : b ∈ zone R k) : Icc a b ⊆ zone R k :=
  (ordConnected_zone R k).out ha hb

variable (h : Prim k f F R)
include h

theorem pos (hx : x ∈ zone R k) : 0 < f x := h.near.slow.pos x hx (h.near.pos_of_mem hx)

theorem der_f (hx : x ∈ zone R k) : HasDerivAt f (deriv f x) x :=
  (h.near.anal x hx).differentiableAt.hasDerivAt

theorem der_psi (hx : x ∈ zone R k) : HasDerivAt (psi f) (deriv (psi f) x) x :=
  (analyticAt_id.mul (h.near.anal x hx)).differentiableAt.hasDerivAt

theorem der_psi' (hx : x ∈ zone R k) :
    HasDerivAt (deriv (psi f)) (deriv (deriv (psi f)) x) x :=
  (analyticAt_id.mul (h.near.anal x hx)).deriv.differentiableAt.hasDerivAt

theorem psi_eq (hx : x ∈ zone R k) : deriv (psi f) x = f x + x * deriv f x := by
  have := ((hasDerivAt_id x).mul (h.der_f hx)).deriv
  simpa [psi] using! this

theorem anti (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a ≤ b) : f b ≤ f a := by
  have := le_of_der (u := fun x => -f x) hab (fun x hx => (h.der_f (h.sub ha hb hx)).neg)
    fun x hx => neg_nonneg.2 (h.near.falls x (h.sub ha hb hx)).le
  linarith

theorem av_mem (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    f b ≤ av F a b ∧ av F a b ≤ f a := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope F f hab
    (fun x hx => (h.der x (h.sub ha hb hx)).continuousAt.continuousWithinAt)
    (fun x hx => h.der x (h.sub ha hb (Ioo_subset_Icc_self hx)))
  have hcz := h.sub ha hb (Ioo_subset_Icc_self hc)
  rw [av, ← e]
  exact ⟨h.anti hcz hb hc.2.le, h.anti ha hcz hc.1.le⟩

/-- The mean is at most the mean of the values at the ends. -/
theorem av_convex (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    2 * av F a b ≤ f a + f b := by
  have := le_of_der (u := fun t => (t - a) * (f a + f t) - 2 * (F t - F a)) hab.le
    (fun t ht => (((hasDerivAt_id t).sub_const a).mul
      ((h.der_f (h.sub ha hb ht)).const_add (f a))).sub
        (((h.der t (h.sub ha hb ht)).sub_const (F a)).const_mul 2)) fun t ht => by
    have htz := h.sub ha hb ht
    have key : f t + deriv f t * (a - t) ≤ f a := by
      rcases ht.1.eq_or_lt with rfl | hat
      · simp
      · have := h.near.convex.slope_le_of_hasDerivAt ha htz hat (h.der_f htz)
        rw [slope_def_field, div_le_iff₀ (sub_pos.2 hat)] at this
        linarith
    simp only [id]
    linarith
  have hba := sub_pos.2 hab
  simp only [sub_self, zero_mul, mul_zero] at this
  have e : (b - a) * av F a b = F b - F a := by rw [av]; field_simp
  have : (b - a) * (2 * av F a b) ≤ (b - a) * (f a + f b) := by linarith
  exact le_of_mul_le_mul_left this hba

/-- `(ψ(a) - ψ(b))/(b - a)` is between the values of `-ψ'`. -/
theorem psi_slope (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    ∃ c ∈ Ioo a b, -deriv (psi f) c * (b - a) = a * f a - b * f b := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (psi f) (deriv (psi f)) hab
    (fun x hx => (h.der_psi (h.sub ha hb hx)).continuousAt.continuousWithinAt)
    (fun x hx => h.der_psi (h.sub ha hb (Ioo_subset_Icc_self hx)))
  refine ⟨c, hc, ?_⟩
  rw [e, psi, psi]
  field_simp [(sub_pos.2 hab).ne']
  ring

end Prim

/-! ## Tails and poles -/

theorem Prim.tail_g (h : Prim .tail f F R) (hx : x ∈ zone R .tail) :
    -deriv (psi f) x ≤ f x / 20000 := by
  by_contra! hc
  have hx0 := h.near.pos_of_mem hx
  have hs : Ici x ⊆ zone R .tail := fun y hy => lt_of_lt_of_le (show R < x from hx) hy
  set η := -deriv (psi f) x - f x / 20000
  have hη : 0 < η := sub_pos.2 hc
  have hψ : ∀ y ∈ Ici x, psi f y ≤ psi f x := fun y hy => by
    have := le_of_der (u := fun t => -psi f t) hy
      (fun t ht => (h.der_psi (hs ht.1)).neg) fun t ht => neg_nonneg.2 (h.near.bend t (hs ht.1)).1
    linarith
  have h1 : ∀ y ∈ Ici x, deriv (psi f) y ≤ -η := fun y hy => by
    have := le_of_der (u := fun t => -deriv (psi f) t - psi f x / 20000 * t⁻¹) hy
      (fun t ht => ((h.der_psi' (hs ht.1)).neg).sub
        ((hasDerivAt_inv (hx0.trans_le ht.1).ne').const_mul _)) fun t ht => by
      have ht0 : 0 < t := hx0.trans_le ht.1
      have h2 := (h.near.bend t (hs ht.1)).2.2
      have h3 : deriv (deriv (psi f)) t ≤ psi f x / 20000 / t ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hψ t ht.1]
      have h4 : psi f x / 20000 * -(t ^ 2)⁻¹ = -(psi f x / 20000 / t ^ 2) := by
        rw [div_eq_mul_inv]; ring
      rw [h4]; linarith
    have hy0 : 0 < y := hx0.trans_le hy
    have e : psi f x / 20000 * x⁻¹ = f x / 20000 := by rw [psi]; field_simp
    have : 0 ≤ psi f x / 20000 * y⁻¹ := by have := h.pos hx; rw [psi]; positivity
    simp only [η]; linarith
  have hx1 := h.pos hx
  have hy : x ≤ x + psi f x / η := le_add_of_nonneg_right (by rw [psi]; positivity)
  have h5 := le_of_der (u := fun t => -psi f t - η * t) hy
    (fun t ht => ((h.der_psi (hs ht.1)).neg).sub ((hasDerivAt_id t).const_mul η))
    fun t ht => by have := h1 t ht.1; simp only [mul_one]; linarith
  have h6 : 0 < psi f (x + psi f x / η) := mul_pos (hx0.trans_le hy) (h.pos (hs hy))
  have h7 : η * (x + psi f x / η) = η * x + psi f x := by field_simp
  linarith

theorem Prim.tail_cube (h : Prim .tail f F R) (ha : a ∈ zone R .tail) (hb : b ∈ zone R .tail)
    (hab : a < b) : av F a b ^ 3 ≤ 4096 * (f b ^ 2 * f a) := by
  have ha0 := h.near.pos_of_mem ha
  have hb0 := h.near.pos_of_mem hb
  have hfa := h.pos ha
  have hfb := h.pos hb
  obtain ⟨m1, m2⟩ := h.av_mem ha hb hab
  have hm : 0 < av F a b := hfb.trans_le m1
  have hr := h.near.slow.rise a ha b hb ha0 hab.le
  have hba := sub_pos.2 hab
  rcases le_or_gt b (2 * a) with h2 | h2
  · have h3 : f a ≤ 4 * f b := by
      have h4 : b ^ (9 / 8 : ℝ) ≤ 4 * a ^ (9 / 8 : ℝ) := by
        calc b ^ (9 / 8 : ℝ) ≤ (2 * a) ^ (9 / 8 : ℝ) := by gcongr
          _ = 2 ^ (9 / 8 : ℝ) * a ^ (9 / 8 : ℝ) := Real.mul_rpow (by norm_num) ha0.le
          _ ≤ 2 ^ (2 : ℝ) * a ^ (9 / 8 : ℝ) := by gcongr <;> norm_num
          _ = _ := by norm_num
      have h5 : 0 < a ^ (9 / 8 : ℝ) := by positivity
      refine le_of_mul_le_mul_right ?_ h5
      nlinarith
    calc av F a b ^ 3 ≤ f a ^ 3 := by gcongr
      _ = f a ^ 2 * f a := by ring
      _ ≤ (4 * f b) ^ 2 * f a := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (pow_pos hfb 2) hfa]
  · -- `F` is at most the integral of `f(b) (b/x)^(9/8)`
    set C := f b * b ^ (9 / 8 : ℝ)
    have hC : 0 < C := by positivity
    have h3 := le_of_der (u := fun t => -(8 * C * t ^ (-(1 / 8) : ℝ)) - F t) hab.le
      (fun t ht => (((Real.hasDerivAt_rpow_const (.inl (ha0.trans_le ht.1).ne')).const_mul
        (8 * C)).neg).sub (h.der t (h.sub ha hb ht))) fun t ht => by
      have ht0 : 0 < t := ha0.trans_le ht.1
      have h4 := h.near.slow.rise t (h.sub ha hb ht) b hb ht0 ht.2
      have h5 : t ^ (-(1 / 8) - 1 : ℝ) = (t ^ (9 / 8 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg ht0.le]; norm_num
      have h6 : f t ≤ C * (t ^ (9 / 8 : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h4
      rw [h5]; linarith
    have h4 : 0 ≤ 8 * C * b ^ (-(1 / 8) : ℝ) := by positivity
    have h5 : F b - F a ≤ 8 * C * a ^ (-(1 / 8) : ℝ) := by linarith
    have h6 : av F a b ≤ 16 * f b * (b ^ (1 / 8 : ℝ) * a ^ (-(1 / 8) : ℝ)) := by
      rw [av, div_le_iff₀ hba]
      refine h5.trans ?_
      have e : C = f b * (b * b ^ (1 / 8 : ℝ)) := by
        simp only [C]; rw [← Real.rpow_one_add' hb0.le (by norm_num)]; norm_num
      have h7 : 0 ≤ f b * (b ^ (1 / 8 : ℝ) * a ^ (-(1 / 8) : ℝ)) := by positivity
      rw [e]
      nlinarith
    set u := b ^ (1 / 8 : ℝ) * a ^ (-(1 / 8) : ℝ)
    have hu1 : 1 ≤ u := by
      have : u = (b / a) ^ (1 / 8 : ℝ) := by
        simp only [u]; rw [Real.div_rpow hb0.le ha0.le, Real.rpow_neg ha0.le]; rfl
      rw [this]
      exact Real.one_le_rpow ((one_le_div ha0).2 hab.le) (by norm_num)
    have hu8 : u ^ 8 * a = b := by
      simp only [u]
      rw [mul_pow, ← Real.rpow_mul_natCast hb0.le, ← Real.rpow_mul_natCast ha0.le]
      norm_num [Real.rpow_neg_one]
      field_simp
    have h8 : b * f b ≤ a * f a := by
      have := le_of_der (u := fun t => -psi f t) hab.le
        (fun t ht => (h.der_psi (h.sub ha hb ht)).neg)
        fun t ht => neg_nonneg.2 (h.near.bend t (h.sub ha hb ht)).1
      simp only [psi] at this; linarith
    have h9 : u ^ 3 * f b ≤ f a := by
      have : u ^ 8 * f b ≤ f a := by
        refine le_of_mul_le_mul_left ?_ ha0
        calc a * (u ^ 8 * f b) = u ^ 8 * a * f b := by ring
          _ ≤ _ := by rw [hu8]; exact h8
      refine le_trans ?_ this
      gcongr
      norm_num
    calc av F a b ^ 3 ≤ (16 * f b * u) ^ 3 := by gcongr
      _ = 4096 * (f b ^ 2 * (u ^ 3 * f b)) := by ring
      _ ≤ _ := by gcongr

end TameBins.Last.Chain
