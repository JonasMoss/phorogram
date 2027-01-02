module
public import BestCount.Many
public import BestCount.Numbers
import Mathlib.Tactic

/-! The loss at the best number of bins, for one path on which the noise behaves as expected. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts

variable {W : Path} {a d L H Λ e t y κ : ℝ} {l : List Bin} {m r : ℕ}

/-- l has the least cost among the partitions of [0,L] with m bins of width at least d: the exact least
squares fit to x²/2+W(x) with m bins. -/
def IsBest (d L : ℝ) (m : ℕ) (W : Path) (l : List Bin) : Prop :=
  BestWidth.Wide d 0 L l ∧ l.length = m ∧
    ∀ k, BestWidth.Wide d 0 L k → k.length = m → total (cost W 1 0 0) l ≤ total (cost W 1 0 0) k

/-- What is needed of the path. H = (6Λ)^(1/3) is the width of the real bins, and r their number. -/
structure Fine (e d L H Λ : ℝ) (r : ℕ) (W : Path) : Prop where
  noise : ∀ l, BestWidth.Wide d 0 L l → total (noise W) l ≤ (1+e)*Λ*short l+e*Λ*long l+e*(H^2*L)
  cross : ∀ l, BestWidth.Wide d 0 L l →
    |2*total (cross W 1) l| ≤ e*total (Penalised.Local.bias 1) l+e*(H^2*L)
  few : ∀ j : ℕ, j+1 ≤ r → ∃ l, BestWidth.Wide d 0 L l ∧ l.length = r+j ∧
    total (cost W 1 0 0) l ≤ (1/12+5*e)*(H^2*L)-(1-e)*Λ*j
  many : ∀ m : ℕ, L < m*(2*d) → m*d ≤ L → ∃ l, BestWidth.Wide d 0 L l ∧ l.length = m ∧
    total (cost W 1 0 0) l ≤ -(H^2*L)

/-- The sizes. -/
structure Sizes (e d L H Λ : ℝ) (r : ℕ) : Prop where
  d0 : 0 < d
  L0 : 0 < L
  H0 : 0 < H
  cube : H^3 = 6*Λ
  H1 : 1 ≤ e*H
  L1 : Λ ≤ e*(H^2*L)
  r1 : L ≤ r*H
  r2 : r*H ≤ L+H

theorem bias_nonneg (hd : 0 < d) (h : BestWidth.Wide d a L l) : 0 ≤ total (Penalised.Local.bias 1) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    have : 0 ≤ (b-a)^3/12 := by have : 0 ≤ b-a := by linarith
                                positivity
    simp only [total,List.map_cons,List.sum_cons,Penalised.Local.bias,one_pow,one_mul] at ih ⊢; linarith

/-- Jensen's inequality in the units of `lower_num`. -/
theorem bias_units (z : Sizes e d L H Λ r) (h : BestWidth.Wide d 0 L l) {x : ℝ} (hx : 0 ≤ x) :
    x^2/4*(1-6*e*(Λ*short l/(H^2*L)))-x^3*(Λ*long l/(H^2*L)) ≤ total (Penalised.Local.bias 1) l/(H^2*L) := by
  have H0 := z.H0
  have L0 := z.L0
  have g := bias_low z.d0 h (x := x*H) (by positivity)
  have P : 0 < H^2*L := by positivity
  rw [le_div_iff₀ P]
  have e1 : (x^2/4*(1-6*e*(Λ*short l/(H^2*L)))-x^3*(Λ*long l/(H^2*L)))*(H^2*L) =
      x^2/4*(H^2*L-e*(6*Λ)*short l)-x^3/6*(6*Λ)*long l := by field_simp
  rw [e1,← z.cube]
  have e2 : (x*H)^2/4*(L-0-short l)-(x*H)^3/6*long l = x^2/4*(H^2*L-1*H^2*short l)-x^3/6*H^3*long l := by ring
  rw [e2] at g
  have s0 := short_nonneg l
  have : 1*H^2*short l ≤ e*H*H^2*short l := by gcongr; exact z.H1
  have : x^2/4*(H^2*L-e*H^3*short l) ≤ x^2/4*(H^2*L-1*H^2*short l) := by gcongr x^2/4*(?_); linarith
  linarith

theorem lower_det (z : Sizes e d L H Λ r) (f : Fine e d L H Λ r W) (he : 0 < e) (he1 : e ≤ 1/100)
    (hy : 0 ≤ y) (hy1 : y < 1) (h1 : κ+8*e ≤ 1/12) (h2 : κ*(1-y^3) ≤ (y^2-y^3)/4-11*e) (hl : IsBest d L m W l) :
    κ*(H^2*L) ≤ total (risk W 1) l := by
  obtain ⟨w,hm,opt⟩ := hl
  have H0 := z.H0
  have L0 := z.L0
  have Λ0 : 0 < Λ := by have := z.cube; have : 0 < H^3 := by positivity
                        linarith
  have Λ1 := z.L1
  have fN := f.noise l w
  have fX := abs_le.mp (f.cross l w)
  have B0 := bias_nonneg z.d0 w
  have N0 := Wide.noise_nonneg (W := W) z.d0 w
  have eA := cost_parts W l
  have s0 := short_nonneg l
  have k0 := long_nonneg l
  have sk := short_add_long l
  rw [hm] at sk
  have J := fun x hx => bias_units (x := x) z w hx
  rw [risk_parts]
  set B := total (Penalised.Local.bias 1) l
  set N := total (noise W) l
  set X := total (cross W 1) l
  set A := total (cost W 1 0 0) l
  set s := short l
  set k := long l
  set P := H^2*L with hP
  have P0 : 0 < P := by positivity
  have real : Λ*r ≤ P/6+Λ := by
    have : H^3*r ≤ H^2*(L+H) := by nlinarith [mul_le_mul_of_nonneg_left z.r2 (sq_nonneg H)]
    rw [z.cube] at this; have := z.cube; nlinarith
  have real' : P/6 ≤ Λ*r := by
    have : H^2*L ≤ H^3*r := by nlinarith [mul_le_mul_of_nonneg_left z.r1 (sq_nonneg H)]
    rw [z.cube] at this; linarith
  have v0 : 0 ≤ Λ*s/P := by positivity
  have hb0 : 0 ≤ B/P := by positivity
  rcases lt_or_ge m r with c1|c1
  · -- few bins
    have hmr : (m:ℝ)+1 ≤ r := by exact_mod_cast c1
    have h3 : Λ*(s+k) ≤ P/6 := by rw [sk]; nlinarith
    have g := J 1 zero_le_one
    have h4 : Λ*s/P+Λ*k/P ≤ 1/6 := by rw [← add_div,div_le_iff₀ P0]; linarith
    have h5 : 0 ≤ Λ*k/P := by positivity
    have h6 : e*(Λ*s/P) ≤ e*(1/6) := mul_le_mul_of_nonneg_left (by linarith) he.le
    have : κ ≤ B/P := by linarith
    rw [le_div_iff₀ P0] at this; linarith
  rcases lt_or_ge m (2*r) with c2|c2
  · -- the added bins are noise
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le c1
    obtain ⟨l',w',g1,g2⟩ := f.few j (by omega)
    have g3 := opt l' w' g1
    push_cast at sk
    have h3 : Λ*s ≤ P/2 := by
      have : s ≤ 2*r := by
        have : ((r+j:ℕ):ℝ) ≤ ((2*r:ℕ):ℝ) := by exact_mod_cast c2.le
        push_cast at this; linarith
      have q1 : Λ*s ≤ Λ*(2*r) := by gcongr
      have q2 : e*P ≤ 1/100*P := by gcongr
      linarith
    have h4 : (1-e)*B+(1-2*e)*(Λ*k) ≤ (1/4+8*e)*P+2*e*(Λ*s) := by
      have : (j:ℝ) = s+k-r := by linarith
      rw [this] at g2
      have : (1-e)*(Λ*r) ≤ (1-e)*(P/6+Λ) := mul_le_mul_of_nonneg_left real (by linarith)
      nlinarith [mul_pos he P0]
    have h5 : (1-e)*(B/P)+(1-2*e)*(Λ*k/P) ≤ 1/4+8*e+2*e*(Λ*s/P) := by
      have := div_le_div_of_nonneg_right h4 P0.le
      have e1 : ((1-e)*B+(1-2*e)*(Λ*k))/P = (1-e)*(B/P)+(1-2*e)*(Λ*k/P) := by ring
      have e2 : ((1/4+8*e)*P+2*e*(Λ*s))/P = 1/4+8*e+2*e*(Λ*s/P) := by field_simp
      rwa [e1,e2] at this
    have : κ ≤ B/P := lower_num hy hy1 he.le he1 hb0 (by rw [div_le_iff₀ P0]; linarith) h5 (J y hy) h2
    rw [le_div_iff₀ P0] at this; linarith
  have hr : 1 ≤ r := by
    by_contra hc
    have : r = 0 := by omega
    subst this; have := z.r1; simp at this; linarith
  rcases le_or_gt ((m:ℝ)*(2*d)) L with c3|c3
  · -- all further bins are noise
    obtain ⟨l',w',g1,g2⟩ := f.few (r-1) (by omega)
    obtain ⟨l2,w2,g3,g4⟩ := refine_to z.d0 W w' (m-l'.length) (by
      rw [show l'.length+(m-l'.length) = m by omega]; linarith)
    have g5 := (opt l2 w2 (by omega)).trans (g4.trans g2)
    rw [Nat.cast_sub hr,Nat.cast_one] at g5
    have : (1-e)*(P/6) ≤ (1-e)*(Λ*r) := mul_le_mul_of_nonneg_left real' (by linarith)
    nlinarith [mul_pos he P0,mul_nonneg he.le B0]
  · obtain ⟨l',w',g1,g2⟩ := f.many m c3 (by
      have := BestWidth.Wide.length_le w; rw [hm] at this; linarith)
    have g3 := opt l' w' g1
    nlinarith [mul_pos he P0,mul_nonneg he.le B0]

theorem price (W : Path) (c : ℝ) (l : List Bin) : total (cost W 1 c 0) l = total (cost W 1 0 0) l+c*l.length := by
  induction l with
  | nil => simp [total]
  | cons z l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [ih]; unfold cost; push_cast; ring

/-- A fit with a price just above Λ has nearly the loss of the equal bins of width H. -/
theorem upper_det (z : Sizes e d L H Λ r) (f : Fine e d L H Λ r W) (he : 0 < e) (ht : 0 < t) (ht1 : t ≤ 1/20)
    (he1 : e ≤ t^4) (hl : IsFit d ((1+t)^3*Λ) L W l) : total (risk W 1) l ≤ (1/12+2*t)*(H^2*L) := by
  obtain ⟨w,opt⟩ := hl
  have H0 := z.H0
  have L0 := z.L0
  have Λ0 : 0 < Λ := by have := z.cube; have : 0 < H^3 := by positivity
                        linarith
  have hr : 1 ≤ r := by
    by_contra hc
    have : r = 0 := by omega
    subst this; have := z.r1; simp at this; linarith
  obtain ⟨l',w',g1,g2⟩ := f.few 0 (by omega)
  have g3 := opt l' w'
  rw [price W _ l,price W _ l',g1,cost_parts W l,← short_add_long l] at g3
  have fN := f.noise l w
  have fX := abs_le.mp (f.cross l w)
  have B0 := bias_nonneg z.d0 w
  have s0 := short_nonneg l
  have k0 := long_nonneg l
  have J := fun x hx => bias_units (x := x) z w hx
  rw [risk_parts]
  set B := total (Penalised.Local.bias 1) l
  set N := total (noise W) l
  set X := total (cross W 1) l
  set s := short l
  set k := long l
  set P := H^2*L with hP
  have P0 : 0 < P := by positivity
  have real : Λ*r ≤ P/6+Λ := by
    have : H^3*r ≤ H^2*(L+H) := by nlinarith [mul_le_mul_of_nonneg_left z.r2 (sq_nonneg H)]
    rw [z.cube] at this; have := z.cube; nlinarith
  have Λ1 := z.L1
  have y1 : (1+t)^3 ≤ 2 := by nlinarith [sq_nonneg t]
  have y0 : 0 < (1+t)^3 := by positivity
  have h1 : (1-e)*B+((1+t)^3-e)*(Λ*k)+((1+t)^3-1-e)*(Λ*s) ≤ (1/12+(1+t)^3/6+9*e)*P := by
    have a1 : (1+t)^3*(Λ*r) ≤ (1+t)^3*(P/6+Λ) := by gcongr
    have a2 : (1+t)^3*Λ ≤ 2*(e*P) := by gcongr
    push_cast at g2 g3
    nlinarith
  have h2 : (1-e)*(B/P)+((1+t)^3-e)*(Λ*k/P)+((1+t)^3-1-e)*(Λ*s/P) ≤ 1/12+(1+t)^3/6+9*e := by
    have := div_le_div_of_nonneg_right h1 P0.le
    rw [mul_div_cancel_right₀ _ P0.ne'] at this
    refine le_of_eq_of_le ?_ this; ring
  have h3 := upper_num ht ht1 he.le he1 (by positivity) (by positivity) (by positivity) h2 J
  have h4 : (B/P+((1+e)*(Λ*s/P)+e*(Λ*k/P)+e))*P = B+((1+e)*Λ*s+e*Λ*k+e*P) := by field_simp
  have h5 := mul_le_mul_of_nonneg_right h3 P0.le
  rw [h4] at h5
  linarith

/-- A fit with a price is best for its own number of bins. -/
theorem fit_best {c : ℝ} (h : IsFit d c L W l) : IsBest d L l.length W l := by
  refine ⟨h.1,rfl,fun k hk hn => ?_⟩
  have := h.2 k hk
  rw [price W _ l,price W _ k,hn] at this; linarith

end OracleCount.BestCount
