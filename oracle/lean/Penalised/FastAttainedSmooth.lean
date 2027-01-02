module
public import Penalised.FastAttainedGeometry
public import Penalised.FastAttain
import Mathlib.Tactic

/-! Smooth comparison cells on each original slope and on flats of arbitrary length. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedSmooth
open Real MeasureTheory Set Filter Topology MarkedBase MarkedPieces LocateVariation Bias
open scoped Classical

variable {f : ℝ → ℝ} {D S : Bins} {b U α γ : ℝ}

private theorem velocity {R x y u v : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (h : R*x^(-1:ℝ) ≤ y^(-1:ℝ))
    (hs : R*u^2 ≤ v^2) :
    R*(u^2/x)^((1:ℝ)/3) ≤ (v^2/y)^((1:ℝ)/3) := by
  apply (Odd.strictMono_pow (show Odd 3 by decide)).le_iff_le.mp
  rw [mul_pow,← rpow_mul_natCast (by positivity : 0 ≤ u^2/x),
    ← rpow_mul_natCast (by positivity : 0 ≤ v^2/y)]
  norm_num
  simp only [rpow_neg_one] at h
  have h₁ : R^3 ≤ R^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hr'
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ u^2/x)).trans ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,show R^2*(u^2*x⁻¹) = R*u^2*(R*x⁻¹) by ring]
  exact mul_le_mul hs h (by positivity) (sq_nonneg _)

theorem smooth (hf : H1Density f) (P : Conditions f D S b U) (hs : S.Nonempty) (α : ℝ) :
    ∃ k : ℕ, ∀ᶠ l : ℝ in atTop, ∀ p ∈ D, ∀ e, Subcell e p →
      (p ∉ S ∨ e.2-e.1 ≤ 1/l^k) →
      SmoothCell (ext f) (LocateProfile.slope f) α (1-1/l) e := by
  obtain ⟨_,H⟩ := model hf P
  obtain ⟨_,_,hsteep⟩ := AttainedGeometry.steep P hs
  have hsq := (eventually_all_finset D).mpr (fun _ he => LocateVariation.square P he)
  obtain ⟨k,h₁,h₂,h₃,hk⟩ := ((power H α).and ((power H (α-1)).and
    ((power H (-1)).and hsq))).exists
  use k
  filter_upwards [h₁,h₂,h₃,(eventually_all_finset D).mpr hk,eventually_ge_atTop 1]
    with l hw hc hi hv hl p hp e he h
  have hp' := P.partition.proper p hp
  have sub := Icc_subset_Icc he.1 he.2.2
  have sub' := Ioo_subset_Ioo he.1 he.2.2
  have hunit := sub.trans (Icc_subset_Icc hp'.1 hp'.2.2)
  have hl' := zero_lt_one.trans_le hl
  have hr := sub_nonneg.mpr ((div_le_one hl').mpr hl)
  have hr' : 1-1/l ≤ 1 := sub_le_self _ (by positivity)
  by_cases hsp : p ∈ S
  · have hlen := h.resolve_left (not_not.mpr hsp)
    have hd (x) (hx : x ∈ Icc e.1 e.2) (y) (hy : y ∈ Icc e.1 e.2) : |x-y| ≤ 1/l^k :=
      (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩ : |x-y| ≤ e.2-e.1).trans hlen
    have hv' : Varies (1-1/l) (Ioo e.1 e.2) (fun x => LocateProfile.slope f x ^ 2) :=
      fun x hx y hy => hv p hp x (sub' hx) y (sub' hy)
        (hd x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))
    refine ⟨fun x hx => (hsteep _ hsp _ (sub' hx)).1,
      fun x hx y hy => hw x (hunit hx) y (hunit hy) (hd x hx y hy),
      fun x hx y hy => hc x (hunit hx) y (hunit hy) (hd x hx y hy),hv',?_⟩
    intro x hx y hy
    have hx' := Ioo_subset_Icc_self hx
    have hy' := Ioo_subset_Icc_self hy
    exact velocity hr hr' (H.positive _ (hunit hx')) (H.positive _ (hunit hy'))
      (hi x (hunit hx') y (hunit hy') (hd x hx' y hy')) (hv' x hx y hy)
  have hf' (a : ℝ) : Varies (1-1/l) (Icc e.1 e.2) (fun x => ext f x ^ a) := by
    intro x hx y hy
    dsimp only
    rw [P.flat p hp hsp x (sub hx) y (sub hy)]
    exact mul_le_of_le_one_left (rpow_nonneg (H.positive _ (hunit hy)).le _) hr'
  have hz (x) (hx : x ∈ Ioo e.1 e.2) := LocateProfile.on_flat P hp hsp (sub' hx)
  refine ⟨fun x hx => by rw [(hz _ hx).2]; exact (hz _ hx).1,hf' _,hf' _,?_,?_⟩
  · intro x hx y hy
    simp [(hz _ hx).2,(hz _ hy).2]
  intro x hx y hy
  simp [speed,(hz _ hx).2,(hz _ hy).2]

end OracleCount.Penalised.Extreme.Fast.AttainedSmooth
