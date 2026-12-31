module

public import MenuSharp.NearKnots
public import MenuSharp.SwapAll
import Mathlib.Tactic

/-! # The gain at a kink of the reference

At a kink p of the reference partition the knots of K are within z of p. They are replaced by a point t
near p that is at least as high as all of them. `gain_at` gives the interval, the farthest knot q and
the gain 2(κ-x)(W t - W q) - B|q-t|, where κ is the kink of the reference. -/

open Finset
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpCount.Mesh PhiFinite

variable {d : ℝ} {W c : ℕ → ℝ} {m : ℕ} {K : Finset ℕ}

theorem midp_near (hd : 0 < d) (hK : Part K m) {x : ℕ} (hx : x < m) {Λ : ℝ}
    (h : wid d (lo K x) (hi K x) ≤ Λ) : |(x:ℝ)*d - midp d K x| ≤ Λ := by
  have h1 : (lo K x : ℝ) ≤ x := by exact_mod_cast lo_le K x
  have h2 : (x:ℝ) ≤ hi K x := by exact_mod_cast (lt_hi hK.2.1 hx).le
  rw [wid] at h
  rw [midp, ← sub_mul, abs_mul, abs_of_pos hd]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hd.le) h
  rw [abs_le]; constructor <;> linarith

/-- The farthest knot from t. -/
theorem farthest {S : Finset ℕ} (hS : S.Nonempty) (t : ℕ) :
    ∃ q ∈ S, ∃ D : ℕ, (D:ℝ) = |(q:ℝ)-t| ∧ (∀ k ∈ S, t ≤ k + D ∧ k ≤ t + D) := by
  obtain ⟨q, hq, h⟩ := S.exists_max_image (fun k => (k-t) + (t-k)) hS
  refine ⟨q, hq, (q-t)+(t-q), ?_, fun k hk => ?_⟩
  · rcases le_total q t with h1 | h1
    · rw [abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast h1)), Nat.sub_eq_zero_of_le h1, zero_add,
        Nat.cast_sub h1]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h1)), Nat.sub_eq_zero_of_le h1, add_zero,
        Nat.cast_sub h1]
  · have := h k hk
    omega

theorem gain_num {Y x κ g E : ℝ} {α β s s' : ℝ} (hg : 0 ≤ g) (hE : 0 ≤ E)
    (hx1 : x ≤ 2) (hs : |s| ≤ Y) (hs' : |s'| ≤ Y) (h1 : |α-s| ≤ x/2) (h2 : |β-s'| ≤ x/2)
    (hκ : κ = s'-s) : 2*(κ-x)*g - 2*(Y+1)^2*E ≤ 2*(β-α)*g - |β^2-α^2| * E := by
  have a1 := abs_le.1 h1; have a2 := abs_le.1 h2
  have a3 := abs_le.1 hs; have a4 := abs_le.1 hs'
  have b1 : α^2 ≤ (Y+1)^2 := sq_le_sq' (by linarith) (by linarith)
  have b2 : β^2 ≤ (Y+1)^2 := sq_le_sq' (by linarith) (by linarith)
  have b3 : |β^2-α^2| ≤ 2*(Y+1)^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg β]
  have b4 := mul_le_mul_of_nonneg_right b3 hE
  have b5 : (κ-x)*g ≤ (β-α)*g := mul_le_mul_of_nonneg_right (by linarith) hg
  linarith

/-- **The gain at a kink.** -/
theorem gain_at {p R H z t : ℕ} {s s' Y η η₁ x Λ : ℝ} (h : Close d W c K m p R H s s' Y η η₁)
    (hd : 0 < d) (hK : Part K m) (hσ : 2*η₁ < (s'-s)*(H*d)) (hz : 2*H ≤ z) (hzR : 8*z ≤ R)
    (far : ∀ y, p ≤ y + R → y ≤ p + R → p + z ≤ y ∨ y + z ≤ p → 15*η < |W y - c y|)
    (ht1 : p ≤ t + z) (ht2 : t ≤ p + z) (hx : 0 ≤ x) (hx1 : x ≤ 2)
    (hsmall : 10*η + Y*(z*d) ≤ x/2*(R/2*d))
    (hw : ∀ y, p ≤ y + R → y < p + R → wid d (lo K y) (hi K y) ≤ Λ)
    (htop : ∀ q ∈ K, p < q + z → q < p + z → W q ≤ W t) (hosc : |W t - W p| ≤ η) :
    ∃ l r q D : ℕ, p ≤ l + R ∧ r ≤ p + R ∧ Place d (Λ + 2*(R*d)) K (midp d K) m l t r q D ∧
      p < q + z ∧ q < p + z ∧ (D:ℝ) = |(q:ℝ)-t| ∧
      2*((s'-s)-x)*(W t - W q) - 2*(Y+1)^2*(D*d) ≤
        twoBins d W l r (Itp d W K l) (Itp d W K r) q -
          twoBins d W l r (Itp d W K l) (Itp d W K r) t := by
  have hH := h.cell
  have hl := h.low
  have hh := h.high
  have hY : 0 ≤ Y := (abs_nonneg _).trans h.sl
  have hη : 0 ≤ η := le_trans (by positivity) h.fine
  obtain ⟨cv, kn⟩ := h.near hd hK hσ
  -- the ends of the interval
  obtain ⟨a, ha1, ha2⟩ : ∃ a, p + 2*H ≤ a*H + R ∧ a*H + R ≤ p + 4*H := by
    refine ⟨(p-R+3*H)/H, ?_⟩
    have h1 := Nat.div_add_mod (p-R+3*H) H
    have h2 := Nat.mod_lt (p-R+3*H) hH
    rw [mul_comm] at h1
    omega
  obtain ⟨b, hb1, hb2⟩ : ∃ b, b*H + 2*H ≤ p + R ∧ p + R ≤ b*H + 4*H := by
    refine ⟨(p+R-2*H)/H, ?_⟩
    have h1 := Nat.div_add_mod (p+R-2*H) H
    have h2 := Nat.mod_lt (p+R-2*H) hH
    rw [mul_comm] at h1
    omega
  -- the knots of K
  have hnear : ∀ k ∈ K, a*H ≤ k → k ≤ b*H → p < k + z ∧ k < p + z := fun k hk h1 h2 => by
    by_contra h3
    exact absurd (kn k hk (by omega) (by omega)) (not_le.2 (far k (by omega) (by omega) (by omega)))
  obtain ⟨q0, hq0, hq1, hq2⟩ := h.knot hd hK hσ
  have hne : (K.filter fun k => a*H ≤ k ∧ k ≤ b*H).Nonempty :=
    ⟨q0, mem_filter.2 ⟨hq0, by omega, by omega⟩⟩
  obtain ⟨q, hq, D, hD, hDk⟩ := farthest hne t
  obtain ⟨hqK, hqa, hqb⟩ := mem_filter.1 hq
  obtain ⟨n1, n2⟩ := hnear q hqK hqa hqb
  have hD2 : D ≤ 2*z := by
    have : (D:ℝ) ≤ (2*z:ℕ) := by
      have e1 : (p:ℝ) ≤ t + z := by exact_mod_cast ht1
      have e2 : (t:ℝ) ≤ p + z := by exact_mod_cast ht2
      have e3 : (p:ℝ) ≤ q + z := by exact_mod_cast n1.le
      have e4 : (q:ℝ) ≤ p + z := by exact_mod_cast n2.le
      rw [hD, abs_le]; push_cast; constructor <;> linarith
    exact_mod_cast this
  have cwid (y e : ℕ) (h1 : p ≤ e + R) (h2 : e < p + R) (h3 : p + D ≤ y + 2*R) (h3' : p ≤ y + R)
      (h4 : y < p + R) : |((y:ℝ)+1/2)*d - midp d K e| ≤ Λ + 2*(R*d) := by
    have k1 := midp_near hd hK (x := e) (by omega) (hw e h1 h2)
    have k2 : |((y:ℝ)+1/2)*d - e*d| ≤ 2*(R*d) := by
      have e1 : (p:ℝ) ≤ e + R := by exact_mod_cast h1
      have e2 : (e:ℝ) + 1 ≤ p + R := by exact_mod_cast h2
      have e3 : (p:ℝ) ≤ y + R := by exact_mod_cast h3'
      have e4 : (y:ℝ) + 1 ≤ p + R := by exact_mod_cast h4
      rw [← sub_mul, abs_mul, abs_of_pos hd, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hd.le
      rw [abs_le]; constructor <;> linarith
    have := abs_sub_le (((y:ℝ)+1/2)*d) (e*d) (midp d K e)
    linarith
  have hltt : a*H < t := by omega
  have httr : t < b*H := by omega
  refine ⟨a*H, b*H, q, D, by omega, by omega, ⟨by omega, by omega, by omega, hqK, by omega, by omega,
    fun k hk h1 h2 => hDk k (mem_filter.2 ⟨hk, h1, h2⟩),
    fun y h1 h2 => cwid y _ (by omega) (by omega) (by omega) (by omega) (by omega),
    fun y h1 h2 => cwid y _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
    n1, n2, hD, ?_⟩
  have g1 := twoBins_gain (W := W) hd (l := a*H) (t := t) (r := b*H) (q := q) hltt httr
    (by omega) (by omega) (A := Itp d W K (a*H)) (B := Itp d W K (b*H)) rfl rfl
  rw [← hD] at g1
  refine le_trans ?_ g1
  have t0 := abs_le.1 hosc
  have t1 : |((p:ℝ)-t)| ≤ z := by
    have e1 : (p:ℝ) ≤ t + z := by exact_mod_cast ht1
    have e2 : (t:ℝ) ≤ p + z := by exact_mod_cast ht2
    rw [abs_le]; constructor <;> linarith
  have t2 (y : ℝ) (hy : |y| ≤ Y) : |y*(((p:ℝ)-t)*d)| ≤ Y*(z*d) := by
    rw [abs_mul, abs_mul, abs_of_pos hd]; gcongr
  have quot (N L y : ℝ) (hL : R/2*d ≤ L) (hN : |N| ≤ 10*η + Y*(z*d)) (hR : 0 < R/2*d)
      (e : y = N/L) : |y| ≤ x/2 := by
    have hL0 := hR.trans_le hL
    rw [e, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    exact hN.trans (hsmall.trans (mul_le_mul_of_nonneg_left hL (by positivity)))
  have hR0 : (0:ℝ) < R/2*d := by
    have : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    positivity
  have c1 : (R:ℝ)/2 ≤ (t:ℝ) - (a*H:ℕ) := by
    have : (2*(a*H)+R:ℕ) ≤ 2*t := by omega
    have : ((2*(a*H)+R:ℕ):ℝ) ≤ (2*t:ℕ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have c2 : (R:ℝ)/2 ≤ ((b*H:ℕ):ℝ) - t := by
    have : (2*t+R:ℕ) ≤ 2*(b*H) := by omega
    have : ((2*t+R:ℕ):ℝ) ≤ (2*(b*H):ℕ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have v1 := abs_le.1 (cv a (by omega) (by omega))
  have v2 := abs_le.1 (cv b (by omega) (by omega))
  rw [h.left (a*H) (by omega) (by omega)] at v1
  rw [h.right (b*H) (by omega) (by omega)] at v2
  have u1 := abs_le.1 (t2 s h.sl)
  have u2 := abs_le.1 (t2 s' h.sr)
  refine gain_num (sub_nonneg.2 (htop q hqK n1 n2)) (by positivity) hx1 h.sl h.sr
    (quot (W t - Itp d W K (a*H) - s*(((t:ℝ)-(a*H:ℕ))*d)) (((t:ℝ)-(a*H:ℕ))*d) _
      (mul_le_mul_of_nonneg_right c1 hd.le) ?_ hR0 ?_)
    (quot (Itp d W K (b*H) - W t - s'*((((b*H:ℕ):ℝ)-t)*d)) ((((b*H:ℕ):ℝ)-t)*d) _
      (mul_le_mul_of_nonneg_right c2 hd.le) ?_ hR0 ?_) rfl
  · rw [abs_le]; constructor <;> nlinarith
  · have : (0:ℝ) < ((t:ℝ)-(a*H:ℕ))*d := hR0.trans_le (mul_le_mul_of_nonneg_right c1 hd.le)
    rw [sub_div (W t - _), mul_div_assoc, div_self this.ne', mul_one]
  · rw [abs_le]; constructor <;> nlinarith
  · have : (0:ℝ) < (((b*H:ℕ):ℝ)-t)*d := hR0.trans_le (mul_le_mul_of_nonneg_right c2 hd.le)
    rw [sub_div (_ - W t), mul_div_assoc, div_self this.ne', mul_one]

end OracleCount.MenuSharp
