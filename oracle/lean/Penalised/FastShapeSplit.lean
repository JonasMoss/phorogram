module
public import Penalised.FastShapeReplace
import Mathlib.Tactic

/-! Gain from replacing a single bin by four adjacent bins. Only
the middle pair needs a contrast. All comparisons are in the original
penalised criterion units, including the empirical mass correction. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeSplit
open Real Set Bias

variable {n : ℕ} {X : Fin n → ℝ} {l a b c r d k α p m U x : ℝ}

/-- Lower bound on half the second derivative of the doubled score
generator. This works for both sides of α = 1, including twice KL. -/
def curvature (α m U : ℝ) := min (m^(α-1)) (U^(α-1))

theorem curvature_pos (α : ℝ) (hm : 0 < m) (hU : m ≤ U) :
    0 < curvature α m U :=
  lt_min (rpow_pos_of_pos hm _) (rpow_pos_of_pos (hm.trans_le hU) _)

theorem curvature_le (α : ℝ) (hm : 0 < m) (hx : x ∈ Icc m U) :
    curvature α m U ≤ x^(α-1) := by
  rcases le_total 0 (α-1) with h|h
  · exact (min_le_left ..).trans (rpow_le_rpow hm.le hx.1 h)
  exact (min_le_right ..).trans (rpow_le_rpow_of_nonpos (hm.trans_le hx.1) hx.2 h)

def tangent (α x : ℝ) (X : Fin n → ℝ) (l r : ℝ) :=
  (n:ℝ)*((r-l)*phi α x + psi α x*(sampleMass X l r - (r-l)*x))

theorem tangent_split (α x : ℝ) (X : Fin n → ℝ) (hl : l ≤ a) (hr : a ≤ r) :
    tangent α x X l a + tangent α x X a r = tangent α x X l r := by
  unfold tangent
  rw [← sampleMass_split X hl hr]
  ring

theorem single_lower (hα : 0 ≤ α) (hp : 0 ≤ p) (hm : 0 < m)
    (hl : l < r) (hx : x ∈ Icc m U) (hh : sampleHeight X l r ∈ Icc m U) :
    tangent α x X l r + n*curvature α m U*((r-l)*(sampleHeight X l r-x)^2) - p*U^α ≤
      criterion α p X {(l,r)} := by
  have hw := sub_pos.mpr hl
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hm' := hm.trans_le hh.1
  have ht := Bias.curvature hα hm' (hm.trans_le hx.1)
    (fun z hz => curvature_le α hm (uIcc_subset_Icc hh hx hz))
  have hgain := mul_le_mul_of_nonneg_left ht (mul_nonneg hn hw.le)
  have hpen : sampleHeight X l r ^ α * (1-sampleMass X l r) ≤ U^α :=
    (mul_le_of_le_one_right (rpow_nonneg hm'.le _) (sub_le_self 1 (mass_bounds X l r).1)).trans
      (rpow_le_rpow hm'.le hh.2 hα)
  have he : sampleMass X l r = (r-l)*sampleHeight X l r := (mul_div_cancel₀ _ hw.ne').symm
  simp only [criterion,penalty,Finset.sum_singleton,tangent]
  unfold Bias.residual at hgain
  linarith only [hgain,mul_le_mul_of_nonneg_left hpen hp,
    congrArg (fun u => (n:ℝ)*psi α x*u) he]

theorem single_upper (hp : 0 ≤ p) (hl : l < r) (α : ℝ) (X : Fin n → ℝ) :
    criterion α p X {(l,r)} ≤ tangent α (sampleHeight X l r) X l r := by
  have hm := mass_bounds X l r
  have hw := sub_pos.mpr hl
  have ht : 0 ≤ sampleHeight X l r := div_nonneg hm.1 hw.le
  have he : sampleMass X l r = (r-l)*sampleHeight X l r := (mul_div_cancel₀ _ hw.ne').symm
  have hn := mul_nonneg hp (mul_nonneg (rpow_nonneg ht α) (sub_nonneg.mpr hm.2))
  simp only [criterion,penalty,Finset.sum_singleton,tangent]
  exact (sub_le_self _ hn).trans_eq (by rw [← he]; ring)

theorem contrast {u v w₁ w₂ : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k)
    (h₁ : d ≤ w₁) (h₂ : d ≤ w₂) (hu : k*d ≤ |u-v|) (x : ℝ) :
    k^2*d^3/2 ≤ w₁*(u-x)^2 + w₂*(v-x)^2 := by
  have hs := pow_le_pow_left₀ (mul_nonneg hk hd) hu 2
  rw [sq_abs] at hs
  have hv : (k*d)^2/2 ≤ (u-x)^2+(v-x)^2 := by
    linarith only [hs,sq_nonneg (u+v-2*x)]
  calc
    _ = d*((k*d)^2/2) := by ring
    _ ≤ d*((u-x)^2+(v-x)^2) := mul_le_mul_of_nonneg_left hv hd
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))

theorem four (hl : l < a) (ha : a < b) (hb : b < c) (α p : ℝ) (X : Fin n → ℝ) (r : ℝ) :
    criterion α p X {(l,a),(a,b),(b,c),(c,r)} =
      criterion α p X {(l,a)} + criterion α p X {(a,b)} +
        criterion α p X {(b,c)} + criterion α p X {(c,r)} := by
  have h₁ : (l,a) ∉ ({(a,b),(b,c),(c,r)} : Bins) := by
    simp [hl.ne,(hl.trans ha).ne,((hl.trans ha).trans hb).ne]
  have h₂ : (a,b) ∉ ({(b,c),(c,r)} : Bins) := by simp [ha.ne,(ha.trans hb).ne]
  have h₃ : (b,c) ∉ ({(c,r)} : Bins) := by simp [hb.ne]
  simp only [criterion,penalty,Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_insert h₃,
    Finset.sum_singleton]
  ring

/-- The two middle intervals may be wider than d. Other than
positivity, no restriction is needed on the two outer widths. -/
theorem gain (hα : 0 ≤ α) (hp : 0 ≤ p) (hm : 0 < m) (hk : 0 ≤ k) (hd : 0 < d)
    (hl : l < a) (ha : d ≤ b-a) (hb : d ≤ c-b) (hr : c < r)
    (h₀ : sampleHeight X l r ∈ Icc m U)
    (h₁ : sampleHeight X l a ∈ Icc m U)
    (h₂ : sampleHeight X a b ∈ Icc m U)
    (h₃ : sampleHeight X b c ∈ Icc m U)
    (h₄ : sampleHeight X c r ∈ Icc m U)
    (hgap : k*d ≤ |sampleHeight X a b - sampleHeight X b c|) :
    n*curvature α m U*k^2*d^3/2 - 4*p*U^α ≤
      criterion α p X {(l,a)} + criterion α p X {(a,b)} +
      criterion α p X {(b,c)} + criterion α p X {(c,r)} - criterion α p X {(l,r)} := by
  have ha' := sub_pos.mp (hd.trans_le ha)
  have hb' := sub_pos.mp (hd.trans_le hb)
  have h₁' := single_lower hα hp hm hl h₀ h₁
  have h₂' := single_lower hα hp hm ha' h₀ h₂
  have h₃' := single_lower hα hp hm hb' h₀ h₃
  have h₄' := single_lower hα hp hm hr h₀ h₄
  let x := sampleHeight X l r
  have hc : 0 ≤ (n:ℝ)*curvature α m U :=
    mul_nonneg (Nat.cast_nonneg n) (curvature_pos α hm (h₀.1.trans h₀.2)).le
  have hleft := mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hl.le)
    (sq_nonneg (sampleHeight X l a-x)))
  have hright := mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hr.le)
    (sq_nonneg (sampleHeight X c r-x)))
  have hmid := mul_le_mul_of_nonneg_left (contrast hd.le hk ha hb hgap x) hc
  have hu := single_upper hp (((hl.trans ha').trans hb').trans hr) α X
  have hs : tangent α x X l a + tangent α x X a b + tangent α x X b c +
      tangent α x X c r = tangent α x X l r := by
    rw [tangent_split α x X hl.le ha'.le,tangent_split α x X (hl.trans ha').le hb'.le,
      tangent_split α x X ((hl.trans ha').trans hb').le hr.le]
  linarith only [hs,hu,hleft,hright,hmid,h₁',h₂',h₃',h₄']

theorem gain_four (hα : 0 ≤ α) (hp : 0 ≤ p) (hm : 0 < m) (hk : 0 ≤ k) (hd : 0 < d)
    (hl : l < a) (ha : d ≤ b-a) (hb : d ≤ c-b) (hr : c < r)
    (h₀ : sampleHeight X l r ∈ Icc m U)
    (h₁ : sampleHeight X l a ∈ Icc m U)
    (h₂ : sampleHeight X a b ∈ Icc m U)
    (h₃ : sampleHeight X b c ∈ Icc m U)
    (h₄ : sampleHeight X c r ∈ Icc m U)
    (hgap : k*d ≤ |sampleHeight X a b - sampleHeight X b c|) :
    n*curvature α m U*k^2*d^3/2 - 4*p*U^α ≤
      criterion α p X {(l,a),(a,b),(b,c),(c,r)} - criterion α p X {(l,r)} := by
  rw [four hl (sub_pos.mp (hd.trans_le ha)) (sub_pos.mp (hd.trans_le hb))]
  exact gain hα hp hm hk hd hl ha hb hr h₀ h₁ h₂ h₃ h₄ hgap

/-- For a selected interval the middle contrast has to fit
within the price of the four new bins plus the selection slack. -/
theorem near {B : Bins} {w δ : ℝ}
    (hfit : NearMax w δ (criterion α p X) B) (he : (l,r) ∈ B)
    (hα : 0 ≤ α) (hp : 0 ≤ p) (hm : 0 < m) (hk : 0 ≤ k) (hw : 0 < w)
    (hd : w ≤ d) (hl : w ≤ a-l) (ha : d ≤ b-a) (hb : d ≤ c-b) (hr : w ≤ r-c)
    (h₀ : sampleHeight X l r ∈ Icc m U)
    (h₁ : sampleHeight X l a ∈ Icc m U)
    (h₂ : sampleHeight X a b ∈ Icc m U)
    (h₃ : sampleHeight X b c ∈ Icc m U)
    (h₄ : sampleHeight X c r ∈ Icc m U)
    (hgap : k*d ≤ |sampleHeight X a b - sampleHeight X b c|) :
    n*curvature α m U*k^2*d^3/2 ≤ 4*p*U^α + δ := by
  have hlocal := ShapeReplace.split_four hfit he hw hl (hd.trans ha) (hd.trans hb) hr
  have hgain := gain hα hp hm hk (hw.trans_le hd) (sub_pos.mp (hw.trans_le hl)) ha hb
    (sub_pos.mp (hw.trans_le hr)) h₀ h₁ h₂ h₃ h₄ hgap
  linarith only [hlocal,hgain]

end OracleCount.Penalised.Extreme.Fast.ShapeSplit
