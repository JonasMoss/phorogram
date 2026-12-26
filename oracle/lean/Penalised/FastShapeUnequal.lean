module
public import Penalised.FastShapePatch
public import Penalised.FastShapeLinear
import Mathlib.Tactic

/-! Upper bound on a fitted patch with an arbitrary collection of long
bins. The omitted short bins contribute at most their price and the
common error per bin. Their total length is controlled separately. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeUnequal

open ShapeReplace

variable {E S : Bins} {n m : ℕ} {X : Fin n → ℝ} {l r y h L a α z v R J : ℝ}

/-- Decompose the long-bin profiles into the integral of the common
squared trend and the sum of the cubic spacing costs. -/
theorem profile_sum (S : Bins) (y h : ℝ) :
    (∑ e ∈ S, ShapeLinear.profile ((e.1-y)/h) ((e.2-y)/h)) =
      (∑ e ∈ S, (((e.2-y)/h)^3/3 - ((e.1-y)/h)^3/3)) -
      (∑ e ∈ S, ((e.2-e.1)/h)^3)/12 := by
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by unfold ShapeLinear.profile; ring

/-- Cubing is increasing on the whole real line, so the reference
point y can lie on either side of the patch or inside it. -/
theorem profile_le (hE : Piece l r E) (hlr : l < r) (hS : S ⊆ E)
    (hh : 0 < h) (y : ℝ) :
    (∑ e ∈ S, ShapeLinear.profile ((e.1-y)/h) ((e.2-y)/h)) ≤
      ((r-y)/h)^3/3 - ((l-y)/h)^3/3 - (∑ e ∈ S, ((e.2-e.1)/h)^3)/12 := by
  rw [profile_sum,← ShapePatch.sum_sub hE hlr (fun x => ((x-y)/h)^3/3)]
  refine sub_le_sub (Finset.sum_le_sum_of_subset_of_nonneg hS ?_) le_rfl
  intro e he _
  refine sub_nonneg.mpr (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact (show Odd 3 by decide).strictMono_pow.monotone
    (div_le_div_of_nonneg_right (sub_le_sub (hE.proper e he).2.1.le le_rfl) hh.le)

/-- Sum the upper comparison before changing the number of long bins.
The price of every omitted short bin cancels exactly. -/
theorem upper (hE : Piece l r E) (hlr : l < r) (hS : S ⊆ E)
    (hh : 0 < h) (hL : 0 < L)
    (hLong : ∀ e ∈ S, |ShapeMerge.cost α z v X e.1 e.2 -
      a^2*L*ShapeLinear.profile ((e.1-y)/h) ((e.2-y)/h)| ≤ R)
    (hShort : ∀ e ∈ E \ S, ShapeMerge.cost α z v X e.1 e.2 ≤ z+R) :
    (∑ e ∈ E, ShapeMerge.cost α z v X e.1 e.2) - E.card*z ≤
      a^2*L*(((r-y)/h)^3/3 - ((l-y)/h)^3/3 - (∑ e ∈ S, ((e.2-e.1)/h)^3)/12) -
      S.card*z + E.card*R := by
  have hl := Finset.sum_le_sum (s := S) (fun e he =>
    sub_le_iff_le_add'.mp (abs_le.mp (hLong e he)).2)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hl
  have hs := Finset.sum_le_sum hShort
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hp := mul_le_mul_of_nonneg_left (profile_le hE hlr hS hh y)
    (show 0 ≤ a^2*L by positivity)
  have hc := congrArg (Nat.cast (R := ℝ)) (Finset.card_sdiff_add_card_eq_card hS)
  rw [Nat.cast_add] at hc
  rw [← Finset.sum_sdiff hS,← hc]
  linarith only [hl,hs,hp]


theorem length_bounds (hE : Piece l r E) (hlr : l < r) (hS : S ⊆ E)
    (hh : 0 < h) (hL : 0 < L) (hm : (E \ S).card ≤ m)
    (hShort : ∀ e ∈ E \ S, e.2-e.1 ≤ h/L^6) :
    let d := ∑ e ∈ S, (e.2-e.1)/h
    0 ≤ d ∧ d ≤ (r-l)/h ∧ (r-l)/h - d ≤ (m:ℝ)/L^6 := by
  intro d
  have htotal : (∑ e ∈ E \ S, (e.2-e.1)/h) + d = (r-l)/h := by
    unfold d
    rw [Finset.sum_sdiff hS,← Finset.sum_div,ShapePatch.sum_length hE hlr]
  have hp (e) (he : e ∈ E) : 0 ≤ (e.2-e.1)/h :=
    div_nonneg (sub_nonneg.mpr (hE.proper _ he).2.1.le) hh.le
  have hs (e) (he : e ∈ E \ S) : (e.2-e.1)/h ≤ 1/L^6 := by
    rw [div_le_iff₀ hh]
    exact (hShort e he).trans_eq (by ring)
  refine ⟨Finset.sum_nonneg fun _ he => hp _ (hS he),?_,?_⟩
  · rw [← htotal]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ he => hp _ (Finset.mem_sdiff.mp he).1)
  rw [← htotal,add_sub_cancel_right]
  refine (Finset.sum_le_sum hs).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

/-- An upper bound on the loss in cubed length, on a block of bounded
dimensionless span. -/
theorem cube_bound {d t δ : ℝ} (hd : 0 ≤ d) (hdt : d ≤ t) (ht : t ≤ J)
    (hdiff : t-d ≤ δ) : t^3 - d^3 ≤ 3*J^2*δ := by
  have ht' := hd.trans hdt
  have hJ := ht'.trans ht
  have hd' := hdt.trans ht
  have htop : t^2+t*d+d^2 ≤ 3*J^2 := by
    linarith only [pow_le_pow_left₀ ht' ht 2,pow_le_pow_left₀ hd hd' 2,
      mul_le_mul ht hd' hd hJ]
  rw [show t^3-d^3 = (t^2+t*d+d^2)*(t-d) by ring]
  exact mul_le_mul htop hdiff (sub_nonneg.mpr hdt) (by positivity)

theorem collapse (hE : Piece l r E) (hlr : l < r) (hS : S ⊆ E)
    (hh : 0 < h) (hL : 0 < L) (hJ : (r-l)/h ≤ J) (hm : (E \ S).card ≤ m)
    (hShort : ∀ e ∈ E \ S, e.2-e.1 ≤ h/L^6) :
    let d := ∑ e ∈ S, (e.2-e.1)/h
    d ≤ (r-l)/h ∧ (r-l)/h - d ≤ (m:ℝ)/L^6 ∧
    ((r-l)/h)^3 - d^3 ≤ 3*J^2*m/L^6 := by
  obtain ⟨hd,ht,hδ⟩ := length_bounds hE hlr hS hh hL hm hShort
  exact ⟨ht,hδ,(cube_bound hd ht hJ hδ).trans_eq (by ring)⟩

end OracleCount.Penalised.Extreme.Fast.ShapeUnequal
