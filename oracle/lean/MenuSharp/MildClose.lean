module

public import MenuSharp.GainAt
public import MenuSharp.FarWindow
public import PhiFinite.CellsKink
public import PhiFinite.WedgeKnot
import Mathlib.Tactic

/-! # The curve of the reference at a mild knot

The reference is the optimal chain P of the coarse walk, as a partition of the fine mesh d. Near a mild
knot its curve has two long lines. By `one_side` the path keeps away from these lines, except close
to the knot (`mild_far`). `mild_close` gives `Close` from three facts on the menu partition K. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite SharpCount.Mesh

variable {k i p j M a N : ℕ} {f : ℕ → ℝ} {d e ρ Y : ℝ} {P K : Finset ℕ}

theorem path_coarse (hk : 0 < k) (d : ℝ) (f : ℕ → ℝ) (c : ℕ) :
    path d f (k*c) = √(k*d) * MeshExcess.psum (groupSum k f) c := by
  have h1 : (0:ℝ) < k := by exact_mod_cast hk
  rw [psum_group, SharpCount.Mesh.path, Real.sqrt_mul h1.le, ← mul_assoc, mul_comm √(k:ℝ), mul_assoc √d,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', mul_one]; rfl

theorem path_fineX (hk : 0 < k) (d : ℝ) (f : ℕ → ℝ) (x : ℕ) : path d f x = √(k*d) * fineX k f x := by
  have h1 : (0:ℝ) < k := by exact_mod_cast hk
  rw [fineX, SharpCount.Mesh.path, Real.sqrt_mul h1.le, ← mul_assoc, mul_comm √(k:ℝ), mul_assoc √d,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', mul_one]; rfl

/-- The curve of the reference. -/
def refCurve (d : ℝ) (f : ℕ → ℝ) (k : ℕ) (P : Finset ℕ) : ℕ → ℝ := Itp d (path d f) (spread k P)

/-- The curve is a line on a bin. -/
theorem ref_line (hk : 0 < k) (hd : 0 < d) (hP : Part P M) (h : Next P i j) {x y : ℕ}
    (h1 : k*i ≤ x) (h2 : x ≤ y) (h3 : y ≤ k*j) : refCurve d f k P y = refCurve d f k P x +
      ((y:ℝ)-x)*(d*(MeshExcess.slope (groupSum k f) i j/√(k*d))) := by
  rcases h2.eq_or_lt with rfl | h2
  · simp
  have hn := (spread_next (P := P) hk).2 h
  have h5 : ∀ q ∈ spread k P, x < q → y ≤ q := fun q hq h' =>
    h3.trans ((hn.2.2.2 q hq).resolve_left (by omega))
  rw [refCurve, Itp_line hd (spread_part hk hP) h2.le
    (h3.trans ((spread_part hk hP).2.2 _ hn.2.1)) h5, hn.slope_at hd h1 (by omega), slope_group hk,
    div_div, ← Real.sqrt_mul (Nat.cast_nonneg k)]

theorem ref_knot (hk : 0 < k) (h : p ∈ P) : refCurve d f k P (k*p) = path d f (k*p) :=
  Itp_knot _ _ ((mem_spread hk).2 h)

/-- The path keeps away from the line of a long bin of the optimal chain. -/
theorem ref_far (hk : 0 < k) (hd : 0 < d) (he : 0 < e) (he1 : e ≤ 1) (hρ : 0 < ρ) (hM : 0 < M)
    (hP : P = chain (k*d) e ∅ M (groupSum k f)) (h : Next P i j) (hL : ρ ≤ k*d*((j:ℝ)-i)) {q : ℕ}
    (hq : Even q) (h1 : i < q) (h2 : q < j) {u : ℝ} (hu1 : u ≤ k*d*((q:ℝ)-i))
    (hu2 : u ≤ k*d*((j:ℝ)-q)) (hu : 32*√(e*(k*d)) ≤ ρ*u) :
    ρ*u/6 ≤ |path d f (k*q) - refCurve d f k P (k*q)| := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < k*d := mul_pos hk0 hd
  have hP' : Part P M := by rw [hP]; exact chain_part _ _ _ hM _
  have hu3 : u ≤ k*d*min ((q:ℝ)-i) ((j:ℝ)-q) := by
    rcases min_choice ((q:ℝ)-i) ((j:ℝ)-q) with h3 | h3 <;> rw [h3] <;> assumption
  have hb := wall_site (S := ∅) hδ he (fun k hk => absurd hk (notMem_empty k)) M (groupSum k f)
  have h4 := one_side hδ he he1 hρ hb (groupSum k f) (next_prev (by rw [hP] at h; exact h)) h1 h2 hq hL rfl
    (hu.trans (by gcongr))
  have h5 := ref_line (f := f) hk hd hP' h (le_refl (k*i)) (Nat.mul_le_mul_left k h1.le)
    (Nat.mul_le_mul_left k h2.le)
  have h6 : ρ*u/6 ≤ ρ*(k*d*min ((q:ℝ)-i) ((j:ℝ)-q))/6 := by gcongr
  refine h6.trans (h4.trans (le_of_eq ?_))
  rw [h5, ref_knot hk h.1, path_coarse hk, path_coarse hk]
  have h7 : ((k*q:ℕ):ℝ) - (k*i:ℕ) = k*((q:ℝ)-i) := by push_cast; ring
  have hs : 0 < √(k*d) := Real.sqrt_pos.2 hδ
  have h8 : k*((q:ℝ)-i)*(d*(MeshExcess.slope (groupSum k f) i j/√(k*d))) =
      √(k*d)*(((q:ℝ)-i)*MeshExcess.slope (groupSum k f) i j) := by
    have h9 : √(k*d)*√(k*d) = k*d := Real.mul_self_sqrt hδ.le
    field_simp
    rw [pow_two, h9]; ring
  rw [h7, h8, ← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
  congr 1; ring

/-- The sum of the cells between aH and bH. -/
theorem cells_sum (hd : 0 < d) {W : ℕ → ℝ} {π : Finset ℕ} {m H a b : ℕ} (h : Part π m) (hab : a ≤ b)
    (hb : b*H ≤ m) :
    Itp d W π (b*H) - Itp d W π (a*H) = ∑ c ∈ Finset.Ico a b, cellSlope d W π (c*H) H := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 : (b+1)*H = b*H+H := by ring
    rw [h1] at hb ⊢
    rw [Finset.sum_Ico_succ_top hab, ← ih (by omega), cellSlope,
      ← Itp_sub hd h.2.1 (by omega) hb]
    ring

/-- The cells within R of a place. -/
def nearCells (H R J x : ℕ) : Finset ℕ :=
  (Finset.range J).filter fun c => x ≤ c*H + R ∧ (c+1)*H ≤ x + R

/-- **The curve of the menu partition is close to the reference near a mild knot.** -/
theorem mild_close {R H : ℕ} {η η₁ : ℝ} (hk : 0 < k) (hd : 0 < d) (hP : Part P M) (hK : Part K (k*M))
    (hm : Mild (k*d) ρ Y P a N (groupSum k f) i p j) (hH : 0 < H) (hw : 6*H ≤ R)
    (hR : R*d ≤ ρ) (hf : 2*(Y*(H*d)) ≤ η) (hη : η₁ ≤ η)
    (osc : ∀ x y, k*p ≤ x + R → x ≤ y → y ≤ k*p + R → y ≤ x + 2*H →
      |path d f x - path d f y| ≤ η)
    (inc : ∑ c ∈ nearCells H R (k*M/H) (k*p), |cellSlope d (path d f) K (c*H) H -
      cellSlope d (path d f) (spread k P) (c*H) H| ≤ η₁) :
    Close d (path d f) (refCurve d f k P) K (k*M) (k*p) R H
      (MeshExcess.slope (groupSum k f) i p/√(k*d)) (MeshExcess.slope (groupSum k f) p j/√(k*d)) Y η η₁ ∧
      k*i + R ≤ k*p ∧ k*p + R ≤ k*j := by
  obtain ⟨n1, n2, -, -, l1, l2, -, s1, s2, -⟩ := hm
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < k*d := mul_pos hk0 hd
  have hs : 0 < √(k*d) := Real.sqrt_pos.2 hδ
  have len {x y : ℕ} (h : ρ ≤ k*d*((y:ℝ)-x)) : k*x + R ≤ k*y := by
    have h1 : R*d ≤ ((k:ℝ)*y - k*x)*d := by linarith
    have h2 := le_of_mul_le_mul_right h1 hd
    have : ((k*x+R:ℕ):ℝ) ≤ (k*y:ℕ) := by push_cast; linarith
    exact_mod_cast this
  have b1 := len l1
  have b2 := len l2
  have b3 : k*j ≤ k*M := Nat.mul_le_mul_left k (hP.2.2 j n2.2.1)
  refine ⟨⟨hH, by omega, by omega, hw, fun x h1 h2 => ?_, fun x h1 h2 => ?_, ?_, ?_, hf, osc,
    fun a b h1 h2 h3 => ?_, hη⟩, b1, b2⟩
  · have h3 := ref_line (f := f) hk hd hP n1 (by omega : k*i ≤ x) h2 le_rfl
    rw [ref_knot hk n1.2.1] at h3
    linarith
  · have h3 := ref_line (f := f) hk hd hP n2 (le_refl (k*p)) h1 (by omega)
    rw [ref_knot hk n1.2.1] at h3
    linarith
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact s1
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact s2
  · have h4 : b*H ≤ k*M := by omega
    have h5 := cells_sum (W := path d f) hd hK h1 h4
    have h6 := cells_sum (W := path d f) hd (spread_part hk hP) h1 h4
    rw [h5, refCurve, h6, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ inc)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => abs_nonneg _
    have hc' := Finset.mem_Ico.1 hc
    have h7 : (c+1)*H ≤ b*H := Nat.mul_le_mul_right H hc'.2
    have h8 : a*H ≤ c*H := Nat.mul_le_mul_right H hc'.1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, by omega, by omega⟩
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hH).2 (h7.trans h4))

/-- **The path is far from the reference curve** at all places of distance z to R from the knot. -/
theorem mild_far {R H z : ℕ} {η η₁ : ℝ} (hk : 0 < k) (hd : 0 < d) (he : 0 < e) (he1 : e ≤ 1)
    (hρ : 0 < ρ) (hM : 0 < M) (hP : P = chain (k*d) e ∅ M (groupSum k f))
    (hm : Mild (k*d) ρ Y P a N (groupSum k f) i p j)
    (hc : Close d (path d f) (refCurve d f k P) K (k*M) (k*p) R H
      (MeshExcess.slope (groupSum k f) i p/√(k*d)) (MeshExcess.slope (groupSum k f) p j/√(k*d)) Y η η₁)
    (hR : 4*(R*d) ≤ ρ) (hkH : k ≤ H) (hkz : 4*k ≤ z) (hzR : z + 2*k ≤ R)
    (hu : 32*√(e*(k*d)) ≤ ρ*(z*d/2)) (hη : 17*η < ρ*(z*d/2)/6) (y : ℕ)
    (h1 : k*p ≤ y + R) (h2 : y ≤ k*p + R) (h3 : k*p + z ≤ y ∨ y + z ≤ k*p) :
    15*η < |path d f y - refCurve d f k P y| := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hP' : Part P M := by rw [hP]; exact chain_part _ _ _ hM _
  obtain ⟨n1, n2, -, -, l1, l2, -, -, -, -⟩ := hm
  have hz0 : (0:ℝ) ≤ z*d := by positivity
  have zk : (4*k:ℝ) ≤ z := by exact_mod_cast hkz
  have zR : (z+2*k:ℝ) ≤ R := by exact_mod_cast hzR
  have hzRd : (z+2*k:ℝ)*d ≤ R*d := by gcongr
  have hzkd : (4*k:ℝ)*d ≤ z*d := by gcongr
  -- an even coarse point near y, on the side of p
  suffices h : ∃ q, |path d f y - path d f (k*q)| ≤ η ∧
      |refCurve d f k P y - refCurve d f k P (k*q)| ≤ η ∧
      ρ*(z*d/2)/6 ≤ |path d f (k*q) - refCurve d f k P (k*q)| by
    obtain ⟨q, a1, a2, a3⟩ := h
    have a4 : |path d f (k*q) - refCurve d f k P (k*q)| ≤ |path d f y - refCurve d f k P y| + 2*η := by
      have e1 : path d f (k*q) - refCurve d f k P (k*q) = (path d f y - refCurve d f k P y) +
        ((refCurve d f k P y - refCurve d f k P (k*q)) - (path d f y - path d f (k*q))) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      have := (abs_sub (refCurve d f k P y - refCurve d f k P (k*q)) (path d f y - path d f (k*q)))
      linarith
    linarith
  have fin1 : Y*(((2*k:ℕ):ℝ)*d) ≤ η := by
    have hY : 0 ≤ Y := (abs_nonneg _).trans hc.sl
    refine le_trans ?_ hc.fine
    have : (k:ℝ) ≤ H := by exact_mod_cast hkH
    push_cast
    calc Y*(2*k*d) = 2*(Y*(k*d)) := by ring
      _ ≤ _ := by gcongr
  have tw := Nat.div_add_mod y (2*k)
  have tm := Nat.mod_lt y (by omega : 0 < 2*k)
  set c := y/(2*k)
  have e2 : k*(2*c) = 2*k*c := by ring
  have e3 : k*(2*(c+1)) = 2*k*c + 2*k := by ring
  rcases h3 with h3 | h3
  · refine ⟨2*c, ?_, ?_, ?_⟩
    · rw [abs_sub_comm]; exact hc.osc _ _ (by omega) (by omega) h2 (by omega)
    · refine (hc.lip hd (by omega) (by omega : k*(2*c) ≤ y) h2).trans (le_trans ?_ fin1)
      have hY : 0 ≤ Y := (abs_nonneg _).trans hc.sl
      have : (y:ℝ) - (k*(2*c):ℕ) ≤ (2*k:ℕ) := by
        have : (y:ℝ) ≤ (k*(2*c):ℕ) + (2*k:ℕ) := by exact_mod_cast (by omega : y ≤ k*(2*c)+2*k)
        linarith
      gcongr
    · have q1 : ((k*p + z:ℕ):ℝ) ≤ (k*(2*c) + 2*k:ℕ) := by exact_mod_cast (by omega)
      have q2 : ((k*(2*c):ℕ):ℝ) ≤ (k*p + R:ℕ) := by exact_mod_cast (by omega)
      push_cast at q1 q2
      have u1 : z*d/2 ≤ k*d*(((2*c:ℕ):ℝ)-p) := by
        push_cast
        have : (z-2*k:ℝ)*d ≤ (k*(2*c)-k*p:ℝ)*d :=
          mul_le_mul_of_nonneg_right (by linarith) hd.le
        nlinarith
      have u2 : z*d/2 ≤ k*d*((j:ℝ)-((2*c:ℕ):ℝ)) := by
        push_cast
        have : (k*(2*c)-k*p:ℝ)*d ≤ R*d :=
          mul_le_mul_of_nonneg_right (by linarith) hd.le
        nlinarith
      have hkd : 0 < k*d := mul_pos hk0 hd
      have hzp : 0 < z*d/2 := by
        have : 0 < 4*k*d := by positivity
        linarith
      refine ref_far hk hd he he1 hρ hM hP n2 l2 (even_two_mul c) ?_ ?_ u1 u2 hu
      · have : 0 < ((2*c:ℕ):ℝ)-p := (mul_pos_iff_of_pos_left hkd).1 (hzp.trans_le u1)
        exact_mod_cast sub_pos.1 this
      · have : 0 < (j:ℝ)-((2*c:ℕ):ℝ) := (mul_pos_iff_of_pos_left hkd).1 (hzp.trans_le u2)
        exact_mod_cast sub_pos.1 this
  · refine ⟨2*(c+1), ?_, ?_, ?_⟩
    · exact hc.osc _ _ h1 (by omega) (by omega) (by omega)
    · rw [abs_sub_comm]
      refine (hc.lip hd h1 (by omega : y ≤ k*(2*(c+1))) (by omega)).trans (le_trans ?_ fin1)
      have hY : 0 ≤ Y := (abs_nonneg _).trans hc.sl
      have : ((k*(2*(c+1)):ℕ):ℝ) - y ≤ (2*k:ℕ) := by
        have : ((k*(2*(c+1)):ℕ):ℝ) ≤ y + (2*k:ℕ) := by exact_mod_cast (by omega)
        linarith
      gcongr
    · have q1 : ((k*(2*(c+1)) + z:ℕ):ℝ) ≤ (k*p + 2*k:ℕ) := by exact_mod_cast (by omega)
      have q2 : ((k*p:ℕ):ℝ) ≤ (k*(2*(c+1)) + R:ℕ) := by exact_mod_cast (by omega)
      push_cast at q1 q2
      have u2 : z*d/2 ≤ k*d*((p:ℝ)-((2*(c+1):ℕ):ℝ)) := by
        push_cast
        have : (z-2*k:ℝ)*d ≤ (k*p-k*(2*(c+1)):ℝ)*d :=
          mul_le_mul_of_nonneg_right (by linarith) hd.le
        nlinarith
      have u1 : z*d/2 ≤ k*d*(((2*(c+1):ℕ):ℝ)-i) := by
        push_cast
        have : (k*p-k*(2*(c+1)):ℝ)*d ≤ R*d :=
          mul_le_mul_of_nonneg_right (by linarith) hd.le
        nlinarith
      have hkd : 0 < k*d := mul_pos hk0 hd
      have hzp : 0 < z*d/2 := by
        have : 0 < 4*k*d := by positivity
        linarith
      refine ref_far hk hd he he1 hρ hM hP n1 l1 (even_two_mul (c+1)) ?_ ?_ u1 u2 hu
      · have : 0 < ((2*(c+1):ℕ):ℝ)-i := (mul_pos_iff_of_pos_left hkd).1 (hzp.trans_le u1)
        exact_mod_cast sub_pos.1 this
      · have : 0 < (p:ℝ)-((2*(c+1):ℕ):ℝ) := (mul_pos_iff_of_pos_left hkd).1 (hzp.trans_le u2)
        exact_mod_cast sub_pos.1 this

end OracleCount.MenuSharp
