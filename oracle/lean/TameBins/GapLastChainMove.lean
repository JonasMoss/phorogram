module

public import TameBins.GapLastChainBin
import Mathlib.Tactic

/-!
# How the energy passes through a bin

Section 2 of `oracle/notes/gap-critical-lean.md`: Lemma 3 and the use of Lemma 4. If the state
`(x,E)` at the right end of a bin moves in the cone `Cone`, then so does the state at the left end.
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Chain
open Edge (Kind)

variable {k : Kind} {f F : ℝ → ℝ} {R κ a b x E x' e' a' : ℝ}

/-- The mean of `-ψ'` on `[a,b]`. -/
def mg (f : ℝ → ℝ) (a b : ℝ) : ℝ := (a * f a - b * f b) / (b - a)

/-- The derivative of `E_r` in the right end. -/
def slope (f F : ℝ → ℝ) (κ a b : ℝ) : ℝ :=
  -(2 * Er f F κ a b / (b - a)) + 2 * ht κ a b * deriv f b

/-- The speeds `x'` and `e'` of `(x,E)` that a bin keeps. -/
def Cone (k : Kind) (f : ℝ → ℝ) (x E x' e' : ℝ) : Prop :=
  0 ≤ x' ∧ (0 < x' → 0 < E) ∧ phi f k x E * x' < x ^ 2 * e' + 2 * x * E * x'

theorem ht_pos (hκ : 0 < κ) (hab : a < b) : 0 < ht κ a b := div_pos hκ (sub_pos.2 hab)

theorem El_sub : El f F κ a b - Er f F κ a b = 2 * ht κ a b * (f a - f b) := by
  unfold El Er; ring

theorem mg_eq (hab : a < b) : (b - a) * mg f a b = a * f a - b * f b := by
  have := (sub_pos.2 hab).ne'
  unfold mg; field_simp

namespace Prim
variable (h : Prim k f F R)
include h

theorem El_ge (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    ht κ a b ^ 2 ≤ El f F κ a b := by
  have := mul_nonneg (ht_pos hκ hab).le (sub_nonneg.2 (h.av_mem ha hb hab).2)
  unfold El; linarith

theorem El_pos (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    0 < El f F κ a b := (pow_pos (ht_pos hκ hab) 2).trans_le (h.El_ge hκ ha hb hab)

theorem sum_pos (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    0 < El f F κ a b + Er f F κ a b := by
  have h1 := ht_pos hκ hab
  have := mul_nonneg h1.le (sub_nonneg.2 (h.av_convex ha hb hab))
  have := pow_pos h1 2
  unfold El Er; linarith

omit h in
/-- The numbers of a bin in a tail satisfy `Bin`. -/
theorem bin (h : Prim .tail f F R) (hκ : 0 < κ) (ha : a ∈ zone R .tail) (hb : b ∈ zone R .tail)
    (hab : a < b) (hE : 0 < Er f F κ a b) :
    Bin a b (f a) (f b) (av F a b) (-deriv (psi f) a) (-deriv (psi f) b) (mg f a b) (ht κ a b)
      (√(El f F κ a b)) (√(Er f F κ a b)) := by
  have hba := sub_pos.2 hab
  obtain ⟨m1, m2⟩ := h.av_mem ha hb hab
  have hl := h.El_pos hκ ha hb hab
  obtain ⟨c, hc, e⟩ := h.psi_slope ha hb hab
  have e : mg f a b = -deriv (psi f) c := by unfold mg; rw [← e]; field_simp
  have hs := h.sub ha hb
  have mono (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      deriv (psi f) x ≤ deriv (psi f) y :=
    le_of_der hxy (fun t ht => h.der_psi' (hs ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩))
      fun t ht => (h.near.bend t (hs ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)).2.1
  have e1 : (b - a) * av F a b = F b - F a := by unfold av; field_simp
  refine ⟨h.near.pos_of_mem ha, hab, h.pos hb, m1, m2, h.av_convex ha hb hab, h.tail_cube ha hb hab,
    mg_eq hab, neg_nonneg.2 (h.near.bend b hb).1, ?_, ?_, h.tail_g ha, ?_, ?_, ht_pos hκ hab,
    Real.sqrt_pos.2 hl, Real.sqrt_pos.2 hE, Real.sq_sqrt hl.le, Real.sq_sqrt hE.le⟩
  · rw [e]
    exact neg_le_neg (mono c (Ioo_subset_Icc_self hc) b (right_mem_Icc.2 hab.le) hc.2.le)
  · rw [e]
    exact neg_le_neg (mono a (left_mem_Icc.2 hab.le) c (Ioo_subset_Icc_self hc) hc.1.le)
  · have := le_of_der (u := fun t => psi f t + F t / 20000) hab.le
      (fun t ht => (h.der_psi (hs ht)).add ((h.der t (hs ht)).div_const _))
      fun t ht => by linarith [h.tail_g (hs ht)]
    simp only [psi] at this
    refine le_of_mul_le_mul_left ?_ hba
    rw [mg_eq hab]
    linarith
  · have := le_of_der (u := fun t => F t / 20000 + psi f t - t * deriv (psi f) t) hab.le
      (fun t ht => (((h.der t (hs ht)).div_const _).add (h.der_psi (hs ht))).sub
        ((hasDerivAt_id t).mul (h.der_psi' (hs ht)))) fun t ht => by
      have ht0 := h.near.pos_of_mem (hs ht)
      have h1 := (h.near.bend t (hs ht)).2.2
      have h2 : t * deriv (deriv (psi f)) t ≤ f t / 20000 := by
        refine le_of_mul_le_mul_left ?_ ht0
        rw [psi] at h1; linarith
      simp only [id]; linarith
    simp only [psi] at this
    have h3 := mg_eq (f := f) hab
    linarith

/-- **Lemma 4**, for tails and poles. -/
theorem facts (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) {P Q T : ℝ}
    (hP : P = phi f k b (Er f F κ a b) - 2 * ht κ a b * b * (mg f a b + deriv (psi f) b))
    (hQ : Q = phi f k a (El f F κ a b) + 2 * ht κ a b * a * (-deriv (psi f) a - mg f a b))
    (hT : T = a * b / (b - a) * (El f F κ a b + Er f F κ a b)) :
    Q < T ∧ (0 < Er f F κ a b → 0 < T + P ∧ P * Q ≤ T * (P - Q)) := by
  have hba := sub_pos.2 hab
  have ha0 := h.near.pos_of_mem ha
  have hb0 := h.near.pos_of_mem hb
  have hH := ht_pos hκ hab
  have hS := h.sum_pos hκ ha hb hab
  have hT0 : 0 < T := by rw [hT]; positivity
  obtain ⟨c, hc, e⟩ := h.psi_slope ha hb hab
  have e : mg f a b = -deriv (psi f) c := by unfold mg; rw [← e]; field_simp
  have hs := h.sub ha hb
  cases k with
  | pole =>
    have mono (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
        deriv (psi f) y ≤ deriv (psi f) x := by
      have := le_of_der (u := fun t => -deriv (psi f) t) hxy
        (fun t ht => (h.der_psi' (hs ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)).neg)
        fun t ht => neg_nonneg.2 (h.near.bend t (hs ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)).2
      linarith
    have h1 := mono c (Ioo_subset_Icc_self hc) b (right_mem_Icc.2 hab.le) hc.2.le
    have h2 := mono a (left_mem_Icc.2 hab.le) c (Ioo_subset_Icc_self hc) hc.1.le
    have hP0 : 0 ≤ P := by
      rw [hP, e, phi]
      have : 0 ≤ 2 * ht κ a b * b * (deriv (psi f) c - deriv (psi f) b) :=
        mul_nonneg (by positivity) (sub_nonneg.2 h1)
      linarith
    have hQ0 : Q ≤ 0 := by
      rw [hQ, e, phi]
      have : 0 ≤ 2 * ht κ a b * a * (deriv (psi f) a - deriv (psi f) c) :=
        mul_nonneg (by positivity) (sub_nonneg.2 h2)
      linarith
    exact ⟨hQ0.trans_lt hT0, fun _ => ⟨by linarith,
      (mul_nonpos_of_nonneg_of_nonpos hP0 hQ0).trans (mul_nonneg hT0.le (by linarith))⟩⟩
  | tail =>
    have hl := h.El_pos hκ ha hb hab
    constructor
    · have hfa := h.pos ha
      have hfb := h.pos hb
      have hm : ht κ a b ≤ √(El f F κ a b) := Real.le_sqrt_of_sq_le (h.El_ge hκ ha hb hab)
      have g1 := h.tail_g ha
      have g2 : 0 ≤ mg f a b := by
        rw [e]; exact neg_nonneg.2 (h.near.bend c (hs (Ioo_subset_Icc_self hc))).1
      have g3 := mg_eq (f := f) hab
      have g4 := El_sub (f := f) (F := F) (κ := κ) (a := a) (b := b)
      -- `a E_l ≤ a S / 2 + H a f(a)` and `a S ≤ T`
      have g5 : a * (El f F κ a b + Er f F κ a b) ≤ T := by
        rw [hT, div_mul_eq_mul_div, le_div_iff₀ hba]
        nlinarith [mul_pos (mul_pos ha0 ha0) hS]
      have g6 : a * El f F κ a b =
          a * (El f F κ a b + Er f F κ a b) / 2 + ht κ a b * (a * (f a - f b)) := by
        linear_combination a / 2 * g4
      have g7 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ a * f a)
      have g8 : 0 ≤ ht κ a b * a * mg f a b := by positivity
      have g9 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ ht κ a b * a)
      have g10 : 0 < ht κ a b * a * f a := by positivity
      have g11 : 0 < ht κ a b * a * f b := by positivity
      have g12 : 0 < a * (El f F κ a b + Er f F κ a b) := by positivity
      rw [hQ, phi]
      linarith
    · intro hE
      have := (h.bin hκ ha hb hab hE).step (P := P) (Q := Q) (q := a * b / (b - a))
        (by field_simp) (by rw [hP, phi, Real.sq_sqrt hE.le]; ring)
        (by rw [hQ, phi, Real.sq_sqrt hl.le]; ring)
      rwa [Real.sq_sqrt hE.le, Real.sq_sqrt hl.le, ← hT] at this

omit h in
theorem speed_eq (h : Prim k f F R) (_ : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b) :
    b ^ 2 * (e' - slope f F κ a b * x') = b ^ 2 * e' + 2 * b * Er f F κ a b * x' +
      x' * (a * b / (b - a) * (El f F κ a b + Er f F κ a b) -
        2 * ht κ a b * b * (mg f a b + deriv (psi f) b)) := by
  have hba := (sub_pos.2 hab).ne'
  have g3 := mg_eq (f := f) hab
  have g4 := El_sub (f := f) (F := F) (κ := κ) (a := a) (b := b)
  have g5 := h.psi_eq hb
  have g6 : El f F κ a b = Er f F κ a b + 2 * ht κ a b * (f a - f b) := by linarith
  rw [g6, g5, slope]
  generalize Er f F κ a b = E at *
  generalize ht κ a b = H at *
  field_simp
  linear_combination 2 * H * b * x' * g3

/-- **Up.** The energy at the right end increases faster than `E_r` for a fixed left end. -/
theorem up (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b)
    (hc : Cone k f b (Er f F κ a b) x' e') : 0 < e' - slope f F κ a b * x' := by
  obtain ⟨c1, c2, c3⟩ := hc
  have hb0 := h.near.pos_of_mem hb
  have h1 := h.speed_eq (κ := κ) (x' := x') (e' := e') ha hb hab
  obtain ⟨-, h2⟩ := h.facts hκ ha hb hab rfl rfl rfl
  refine pos_of_mul_pos_right (a := b ^ 2) ?_ (by positivity)
  rw [h1]
  rcases c1.eq_or_lt with rfl | c
  · simpa using c3
  · have := mul_pos c (h2 (c2 c)).1
    linarith

/-- **Lemma 3 and 4.** The left end moves in the cone, to the right. -/
theorem move (hκ : 0 < κ) (ha : a ∈ zone R k) (hb : b ∈ zone R k) (hab : a < b)
    (hc : Cone k f b (Er f F κ a b) x' e')
    (he : e' = (El f F κ a b + Er f F κ a b) / (b - a) * a' + slope f F κ a b * x') :
    0 < a' ∧ Cone k f a (El f F κ a b) a'
      ((2 * El f F κ a b / (b - a) + 2 * ht κ a b * deriv f a) * a' -
        (El f F κ a b + Er f F κ a b) / (b - a) * x') := by
  have hup := h.up hκ ha hb hab hc
  obtain ⟨c1, c2, c3⟩ := hc
  have hba := sub_pos.2 hab
  have ha0 := h.near.pos_of_mem ha
  have hb0 := h.near.pos_of_mem hb
  have hS := h.sum_pos hκ ha hb hab
  have h1 := h.speed_eq (κ := κ) (x' := x') (e' := e') ha hb hab
  obtain ⟨h3, h2⟩ := h.facts hκ ha hb hab rfl rfl rfl
  have e1 : e' - slope f F κ a b * x' = (El f F κ a b + Er f F κ a b) / (b - a) * a' := by
    rw [he]; ring
  rw [e1] at hup h1
  have ha' : 0 < a' := pos_of_mul_pos_right hup (by positivity)
  refine ⟨ha', ha'.le, fun _ => h.El_pos hκ ha hb hab, ?_⟩
  have e2 : a ^ 2 * ((2 * El f F κ a b / (b - a) + 2 * ht κ a b * deriv f a) * a' -
      (El f F κ a b + Er f F κ a b) / (b - a) * x') + 2 * a * El f F κ a b * a' =
      a' * (a * b / (b - a) * (El f F κ a b + Er f F κ a b) -
        2 * ht κ a b * a * (-deriv (psi f) a - mg f a b)) -
      a ^ 2 * ((El f F κ a b + Er f F κ a b) / (b - a)) * x' := by
    have g3 := mg_eq (f := f) hab
    have g4 := El_sub (f := f) (F := F) (κ := κ) (a := a) (b := b)
    have g5 := h.psi_eq ha
    have g6 : Er f F κ a b = El f F κ a b - 2 * ht κ a b * (f a - f b) := by linarith
    rw [g6, g5]
    generalize El f F κ a b = E at *
    generalize ht κ a b = H at *
    have := hba.ne'
    field_simp
    linear_combination -2 * H * a' * g3
  rw [e2]
  set S := El f F κ a b + Er f F κ a b
  set T := a * b / (b - a) * S with hT
  set Q := phi f k a (El f F κ a b) + 2 * ht κ a b * a * (-deriv (psi f) a - mg f a b) with hQ
  set P := phi f k b (Er f F κ a b) - 2 * ht κ a b * b * (mg f a b + deriv (psi f) b) with hP
  have hT0 : 0 < T := by positivity
  have hv : 0 < b ^ 2 * (S / (b - a)) := by positivity
  -- `b² S/h a' > x' (T + P)`
  have h4 : x' * (T + P) < b ^ 2 * (S / (b - a)) * a' := by
    calc x' * (T + P) < _ := by rw [hP]; linarith
      _ = b ^ 2 * (S / (b - a) * a') := h1.symm
      _ = _ := by ring
  have h5 : x' * T ^ 2 < b ^ 2 * (S / (b - a)) * a' * (T - Q) := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h4 (sub_pos.2 h3))
    rcases c1.eq_or_lt with rfl | c
    · simp
    · have := mul_nonneg c1 (sub_nonneg.2 (h2 (c2 c)).2)
      linarith
  have h6 : T ^ 2 = b ^ 2 * (S / (b - a)) * (a ^ 2 * (S / (b - a))) := by
    rw [hT]; field_simp
  rw [h6] at h5
  have h7 : a ^ 2 * (S / (b - a)) * x' < a' * (T - Q) :=
    lt_of_mul_lt_mul_left (by linarith) hv.le
  rw [hQ] at h7
  linarith

end Prim
end TameBins.Last.Chain
