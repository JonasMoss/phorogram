module

public import PhiFinite.CellsKink
import Mathlib.Tactic

/-! # The knots of a partition near a kink of another one

c is the curve of a reference partition near its knot p, with the slopes s and s' on both sides. K is a
partition whose curve has nearly the same increments over cells of H points. The path has small
oscillation. Then K has a knot close to p, its curve is close to c, and the path is close to c at every
knot of K near p (`near_knots`). -/

open Finset
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpCount.Mesh PhiFinite

variable {d : ℝ} {W : ℕ → ℝ} {m : ℕ} {K : Finset ℕ}

/-- The curve on cells without a knot between them. -/
theorem Itp_line (hd : 0 < d) (hK : Part K m) {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ m)
    (h : ∀ k ∈ K, x < k → y ≤ k) :
    Itp d W K y = Itp d W K x + ((y:ℝ)-x)*(d*Slp d W K x) := by
  have h1 := Itp_sub (W := W) hd hK.2.1 hxy hy
  rw [sum_congr (g := fun _ => d*Slp d W K x) rfl fun z hz => ?_, sum_const, Nat.card_Ico,
    nsmul_eq_mul, Nat.cast_sub hxy] at h1
  · linarith
  · have hz' := mem_Ico.1 hz
    obtain ⟨e1, e2⟩ := same_bin hz'.1 fun k hk hk1 => hz'.2.trans_le (h k hk hk1)
    rw [Slp, Slp, e1, e2]

/-- A knot q of K, and the curve of K at the start of the cell of q. -/
theorem knot_cell (hd : 0 < d) (hK : Part K m) {H e q : ℕ} (hq : q ∈ K) (h1 : H ≤ e) (h2 : e ≤ q)
    (h2' : q ≤ e + H)    {η θ : ℝ}
    (osc : ∀ x, e ≤ x + H → x ≤ q → |W x - W q| ≤ η)
    (inc : |Itp d W K e - Itp d W K (e-H)| ≤ θ) : |W q - Itp d W K e| ≤ 3*η + θ := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (osc q (by omega) le_rfl)
  have hθ : 0 ≤ θ := (abs_nonneg _).trans inc
  have hqm := hK.2.2 q hq
  -- the first knot from e on
  obtain ⟨y, hy, hey, hyq, hno⟩ : ∃ y ∈ K, e ≤ y ∧ y ≤ q ∧ ∀ k ∈ K, e ≤ k → y ≤ k := by
    have hne : (K.filter fun k => e ≤ k).Nonempty := ⟨q, mem_filter.2 ⟨hq, h2⟩⟩
    have h3 := mem_filter.1 (min'_mem _ hne)
    exact ⟨_, h3.1, h3.2, min'_le _ _ (mem_filter.2 ⟨hq, h2⟩),
      fun k hk hk1 => min'_le _ _ (mem_filter.2 ⟨hk, hk1⟩)⟩
  have o1 := osc y (by omega) hyq
  rcases eq_or_lt_of_le hey with h3 | h3
  · rw [h3, Itp_knot d W hy, abs_sub_comm]; linarith
  · have hem : e ≤ m := h2.trans hqm
    have hym := hyq.trans hqm
    have hy0 := lo_mem hK.1 (Nat.zero_le e)
    set y0 := lo K e with hy0'
    have hl : y0 ≤ e := lo_le K e
    have e1 : Itp d W K e = W y0 + ((e:ℝ)-y0)*(d*Slp d W K y0) := by
      rw [Itp_line hd hK hl hem fun k hk hk1 => ?_, Itp_knot d W hy0]
      by_contra h4
      exact absurd (le_lo hk (not_le.1 h4).le) (not_le.2 hk1)
    have e2 : W y = W y0 + ((y:ℝ)-y0)*(d*Slp d W K y0) := by
      rw [← Itp_knot d W hy, Itp_line hd hK (hl.trans hey) hym fun k hk hk1 => ?_,
        Itp_knot d W hy0]
      rcases le_or_gt e k with h4 | h4
      · exact hno k hk h4
      · exact absurd (le_lo hk h4.le) (not_le.2 hk1)
    set S := d*Slp d W K y0
    have c1 : (y0:ℝ) ≤ e := by exact_mod_cast hl
    have c2 : (e:ℝ) < y := by exact_mod_cast h3
    have key : |W y - Itp d W K e| ≤ 2*η + θ := by
      have e3 : W y - Itp d W K e = ((y:ℝ)-e)*S := by rw [e1, e2]; ring
      rcases le_or_gt e (y0+H) with h4 | h4
      · have o2 := osc y0 h4 (hl.trans h2)
        have e4 : W y - W y0 = ((y:ℝ)-y0)*S := by rw [e2]; ring
        have h5 : |W y - W y0| ≤ 2*η := by
          have := abs_sub_le (W y) (W q) (W y0)
          rw [abs_sub_comm (W q)] at this; linarith
        rw [e3, abs_mul, abs_of_nonneg (by linarith)]
        rw [e4, abs_mul, abs_of_nonneg (by linarith)] at h5
        have : ((y:ℝ)-e)*|S| ≤ ((y:ℝ)-y0)*|S| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith
      · have e5 : Itp d W K (e-H) = W y0 + (((e-H:ℕ):ℝ)-y0)*S := by
          rw [Itp_line hd hK (show y0 ≤ e-H by omega) (by omega) fun k hk hk1 => ?_,
            Itp_knot d W hy0]
          by_contra h4
          exact absurd (le_lo hk (show k ≤ e by omega)) (not_le.2 hk1)
        have e6 : Itp d W K e - Itp d W K (e-H) = H*S := by
          rw [e1, e5, Nat.cast_sub h1]; ring
        rw [e6, abs_mul, abs_of_nonneg (Nat.cast_nonneg H)] at inc
        have c3 : (y:ℝ) - e ≤ H := by
          have : (y:ℝ) ≤ (e+H:ℕ) := by exact_mod_cast hyq.trans h2'
          push_cast at this; linarith
        rw [e3, abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [abs_nonneg S]
    have := abs_sub_le (W q) (W y) (Itp d W K e)
    rw [abs_sub_comm (W q) (W y)] at this; linarith

/-- What the path and the two curves satisfy near p, up to the distance R. -/
structure Close (d : ℝ) (W c : ℕ → ℝ) (K : Finset ℕ) (m p R H : ℕ) (s s' Y η η₁ : ℝ) : Prop where
  cell : 0 < H
  low : R ≤ p
  high : p + R ≤ m
  wide : 6*H ≤ R
  left : ∀ x, p ≤ x + R → x ≤ p → c x = W p - s*(((p:ℝ)-x)*d)
  right : ∀ x, p ≤ x → x ≤ p + R → c x = W p + s'*(((x:ℝ)-p)*d)
  sl : |s| ≤ Y
  sr : |s'| ≤ Y
  fine : 2*(Y*(H*d)) ≤ η
  osc : ∀ x y, p ≤ x + R → x ≤ y → y ≤ p + R → y ≤ x + 2*H → |W x - W y| ≤ η
  inc : ∀ a b, a ≤ b → p ≤ a*H + R → b*H ≤ p + R →
    |(Itp d W K (b*H) - Itp d W K (a*H)) - (c (b*H) - c (a*H))| ≤ η₁
  le : η₁ ≤ η

theorem Close.lip {c : ℕ → ℝ} {p R H : ℕ} {s s' Y η η₁ : ℝ} (h : Close d W c K m p R H s s' Y η η₁)
    (hd : 0 < d) {x y : ℕ} (h1 : p ≤ x + R) (h2 : x ≤ y) (h3 : y ≤ p + R) :
    |c y - c x| ≤ Y*(((y:ℝ)-x)*d) := by
  have hs := abs_le.1 h.sl
  have hs' := abs_le.1 h.sr
  have c2 : (x:ℝ) ≤ y := by exact_mod_cast h2
  rcases le_total y p with h4 | h4
  · rw [h.left y (by omega) h4, h.left x h1 (h2.trans h4)]
    have : W p - s*(((p:ℝ)-y)*d) - (W p - s*(((p:ℝ)-x)*d)) = s*(((y:ℝ)-x)*d) := by ring
    rw [this, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 c2) hd.le)]
    exact mul_le_mul_of_nonneg_right h.sl (mul_nonneg (sub_nonneg.2 c2) hd.le)
  · rcases le_total x p with h5 | h5
    · have c3 : (x:ℝ) ≤ p := by exact_mod_cast h5
      have c4 : (p:ℝ) ≤ y := by exact_mod_cast h4
      rw [h.right y h4 h3, h.left x h1 h5]
      have : W p + s'*(((y:ℝ)-p)*d) - (W p - s*(((p:ℝ)-x)*d)) =
        s'*(((y:ℝ)-p)*d) + s*(((p:ℝ)-x)*d) := by ring
      rw [this]
      have p1 : 0 ≤ ((y:ℝ)-p)*d := mul_nonneg (sub_nonneg.2 c4) hd.le
      have p2 : 0 ≤ ((p:ℝ)-x)*d := mul_nonneg (sub_nonneg.2 c3) hd.le
      rw [abs_le]; constructor <;> nlinarith
    · rw [h.right y h4 h3, h.right x h5 (h2.trans h3)]
      have : W p + s'*(((y:ℝ)-p)*d) - (W p + s'*(((x:ℝ)-p)*d)) = s'*(((y:ℝ)-x)*d) := by ring
      rw [this, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 c2) hd.le)]
      exact mul_le_mul_of_nonneg_right h.sr (mul_nonneg (sub_nonneg.2 c2) hd.le)

/-- K has a knot close to p. -/
theorem Close.knot {c : ℕ → ℝ} {p R H : ℕ} {s s' Y η η₁ : ℝ} (h : Close d W c K m p R H s s' Y η η₁)
    (hd : 0 < d) (hK : Part K m) (hσ : 2*η₁ < (s'-s)*(H*d)) :
    ∃ q ∈ K, p ≤ q + 2*H ∧ q ≤ p + 2*H := by
  have hH := h.cell
  have hw := h.wide
  have hl := h.low
  have hh := h.high
  by_contra hno
  push Not at hno
  have hdiv := Nat.div_add_mod p H
  have hmod := Nat.mod_lt p hH
  rw [mul_comm] at hdiv
  obtain ⟨a, ha⟩ : ∃ a, p/H = a+1 := ⟨p/H-1, by
    have : 1 ≤ p/H := (Nat.one_le_div_iff hH).2 (by omega)
    omega⟩
  rw [ha] at hdiv
  have e1 : (a+1)*H = a*H+H := by ring
  have e2 : (a+1+1)*H = a*H+H+H := by ring
  have e3 : (a+1+1+1)*H = a*H+H+H+H := by ring
  have k0 : ∀ k ∈ K, a*H < k → a*H+3*H ≤ k := fun k hk hk1 => by
    have := hno k hk (by omega); omega
  have line (y : ℕ) (h1 : a*H ≤ y) (h2 : y ≤ a*H+3*H) :=
    Itp_line (W := W) hd hK h1 (by omega) fun k hk hk1 => h2.trans (k0 k hk hk1)
  have l1 := line ((a+1)*H) (by omega) (by omega)
  have l2 := line ((a+1+1)*H) (by omega) (by omega)
  have l3 := line ((a+1+1+1)*H) (by omega) (by omega)
  have i1 := h.inc a (a+1) (by omega) (by omega) (by omega)
  have i2 := h.inc (a+1+1) (a+1+1+1) (by omega) (by omega) (by omega)
  rw [h.left (a*H) (by omega) (by omega), h.left ((a+1)*H) (by omega) (by omega), l1] at i1
  rw [h.right ((a+1+1)*H) (by omega) (by omega), h.right ((a+1+1+1)*H) (by omega) (by omega),
    l3, l2] at i2
  have j1 := abs_le.1 i1
  have j2 := abs_le.1 i2
  push_cast at j1 j2
  nlinarith

/-- **The knots near a kink of the reference.** -/
theorem Close.near {c : ℕ → ℝ} {p R H : ℕ} {s s' Y η η₁ : ℝ} (h : Close d W c K m p R H s s' Y η η₁)
    (hd : 0 < d) (hK : Part K m) (hσ : 2*η₁ < (s'-s)*(H*d)) :
    (∀ a, p ≤ a*H + R → a*H ≤ p + R → |Itp d W K (a*H) - c (a*H)| ≤ 9*η) ∧
    ∀ q ∈ K, p + 2*H ≤ q + R → q + 2*H ≤ p + R → |W q - c q| ≤ 15*η := by
  have hH := h.cell
  have hw := h.wide
  have hl := h.low
  have hh := h.high
  have hY : 0 ≤ Y := (abs_nonneg _).trans h.sl
  have hη : 0 ≤ η := le_trans (by positivity) h.fine
  -- a knot and the start of its cell
  have A (q : ℕ) (hq : q ∈ K) (h1 : p + 2*H ≤ q + R) (h2 : q + 2*H ≤ p + R) :
      |W q - Itp d W K (q/H*H)| ≤ 5*η ∧ |c q - c (q/H*H)| ≤ η ∧ q/H*H ≤ q ∧ q < q/H*H + H := by
    have hdiv := Nat.div_add_mod q H
    have hmod := Nat.mod_lt q hH
    rw [mul_comm] at hdiv
    have e0 : (q/H-1)*H = q/H*H - H := by rw [Nat.sub_mul, one_mul]
    refine ⟨?_, ?_, by omega, by omega⟩
    · have := knot_cell (W := W) (η := η) (θ := 2*η) hd hK (H := H) (e := q/H*H) hq (by omega)
        (by omega) (by omega) (fun x hx hx1 => h.osc x q (by omega) hx1 (by omega) (by omega)) ?_
      · linarith
      · have i1 := h.inc (q/H-1) (q/H) (Nat.sub_le _ _) (by omega) (by omega)
        have i2 := h.lip hd (x := (q/H-1)*H) (y := q/H*H) (by omega) (by omega) (by omega)
        rw [e0] at i1 i2
        have e3 : Y*(((q/H*H:ℕ):ℝ)-(q/H*H-H:ℕ))*d = Y*(H*d) := by
          rw [Nat.cast_sub (by omega)]; ring
        have i3 := abs_sub_abs_le_abs_sub (Itp d W K (q/H*H) - Itp d W K (q/H*H-H))
          (c (q/H*H) - c (q/H*H-H))
        have := h.fine
        have := h.le
        linarith
    · refine (h.lip hd (x := q/H*H) (y := q) (by omega) (by omega) (by omega)).trans ?_
      have : (q:ℝ) - (q/H*H:ℕ) ≤ H := by
        have : (q:ℝ) ≤ (q/H*H+H:ℕ) := by exact_mod_cast (by omega : q ≤ q/H*H+H)
        push_cast at this ⊢; linarith
      have h4 : Y*(((q:ℝ)-(q/H*H:ℕ))*d) ≤ Y*(H*d) := by gcongr
      have := h.fine
      have : 0 ≤ Y*(H*d) := by positivity
      linarith
  obtain ⟨q, hq, hq1, hq2⟩ := h.knot hd hK hσ
  obtain ⟨a1, a2, a3, a4⟩ := A q hq (by omega) (by omega)
  -- the curve c at q
  have a5 : |W q - c q| ≤ 2*η := by
    have o : |W q - W p| ≤ η := by
      rcases le_total q p with h1 | h1
      · exact h.osc q p (by omega) h1 (by omega) hq1
      · rw [abs_sub_comm]; exact h.osc p q (by omega) h1 (by omega) hq2
    have l : |W p - c q| ≤ Y*((2*H)*d) := by
      have e : W p = c p := by rw [h.right p le_rfl (by omega)]; ring
      rcases le_total q p with h1 | h1
      · rw [e]
        refine (h.lip hd (by omega) h1 (by omega)).trans ?_
        have : (p:ℝ) ≤ (q+2*H:ℕ) := by exact_mod_cast hq1
        push_cast at this; gcongr; linarith
      · rw [e, abs_sub_comm]
        refine (h.lip hd (by omega) h1 (by omega)).trans ?_
        have : (q:ℝ) ≤ (p+2*H:ℕ) := by exact_mod_cast hq2
        push_cast at this; gcongr; linarith
    have := abs_sub_le (W q) (W p) (c q)
    have := h.fine
    linarith
  have B (b : ℕ) (h1 : p ≤ b*H + R) (h2 : b*H ≤ p + R) :
      |Itp d W K (b*H) - c (b*H)| ≤ 9*η := by
    have b0 : |Itp d W K (q/H*H) - c (q/H*H)| ≤ 8*η := by
      have t1 := abs_le.1 a1; have t2 := abs_le.1 a2; have t3 := abs_le.1 a5
      rw [abs_le]; constructor <;> linarith
    have b1 : |(Itp d W K (b*H) - Itp d W K (q/H*H)) - (c (b*H) - c (q/H*H))| ≤ η := by
      refine le_trans ?_ h.le
      rcases le_total (q/H) b with h3 | h3
      · exact h.inc _ _ h3 (by omega) h2
      · have := h.inc b (q/H) h3 h1 (by omega)
        rw [← abs_neg]; convert this using 2; ring
    have t1 := abs_le.1 b0; have t2 := abs_le.1 b1
    rw [abs_le]; constructor <;> linarith
  refine ⟨B, fun k hk h1 h2 => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := A k hk h1 h2
  have b5 := B (k/H) (by omega) (by omega)
  have t1 := abs_le.1 b1; have t2 := abs_le.1 b2; have t3 := abs_le.1 b5
  rw [abs_le]; constructor <;> linarith

end OracleCount.MenuSharp
