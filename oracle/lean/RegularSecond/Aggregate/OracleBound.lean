module

public import RegularSecond.Aggregate.Comparison

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

private theorem aux_comparison (hf : UnitDensity f f') :
    Comparison f (fun d m => auxiliary d.n m d.X) (fun _ => 0) := by
  have hw : Admissible (fun _ => 0) (fun _ => exp (1/2)) := by
    exact ⟨fun _ => (exp_pos _).le, fun d _ => by simp [rate, emp]⟩
  have hu := feature_comparison hf zero_feature hw
  unfold component model at hu
  simp only [mul_zero, add_zero] at hu
  let center := fun w : ℕ => Finset.range (64 / max 1 (w/4) + 1)
  let hat := fun w j : ℕ => triangle w (j * max 1 (w/4))
  let Q := fun w j : ℕ => component (hat w j) (localWeight (hat w j) (center w).card)
  have each (w : ℕ) : Comparison f (fun d m => ∑ j ∈ center w, Q w j d m) (fun _ => 0) := by
    have hk : 1 ≤ (center w).card := by unfold center; rw [Finset.card_range]; exact Nat.le_add_left 1 _
    simpa using comparison_sum (center w) (Q w) (fun _ _ => 0) (fun j _ =>
      feature_comparison hf (hat_feature w (j * max 1 (w/4))) (screened _ hk))
  let s : Finset ℕ := {2,4,6,8,10}
  have hd := comparison_sum s (fun w d m => ∑ j ∈ center w, Q w j d m)
    (fun _ _ => 0) (fun i _ => each i)
  have hr := hu.add hd
  simp only [Finset.sum_const_zero, add_zero, Q, component, localWeight, ite_mul, zero_mul,
    emp, N, hat, center, s] at hr
  exact hr

theorem empirical_comparison (hf : UnitDensity f f') :
    Comparison f (fun d m => empiricalUnit d.n m d.X) W := by
  have hg := comparison_sum resolutions
    (fun c d m => globalWeight d.n d.X c * splineCrit (cells d.n c) m d.X)
    (fun c d => globalWeight d.n d.X c) (fun c hc => spline_comparison hf (resolution_pos hc))
  have h := hg.add (aux_comparison hf)
  simp only [add_zero] at h
  exact h

/-- No tie-breaking or measurability assumptions are needed for this pointwise bound. -/
def Wins {n : ℕ} (X : Fin n → ℝ) (m : ℕ) : Prop :=
  m ∈ menu n ∧ ∀ k ∈ menu n, empiricalUnit n m X ≤ empiricalUnit n k X

private theorem absorb {x y t e : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (ht' : t ≤ 1/2)
    (he : 0 ≤ e) (h : t*((1-t)*x - (1+t)*y) ≤ 2*e) :
    x ≤ (1+4*t)*y + 4/t*e := by
  apply le_of_mul_le_mul_left _ (mul_pos ht (by linarith : 0 < 1-t))
  have eq : t*(1-t)*(4/t*e) = 4*(1-t)*e := by field_simp
  rw [mul_add, eq]
  linarith only [h, mul_nonneg (mul_nonneg (sq_nonneg t)
    (by linarith : 0 ≤ 2-4*t)) hy, mul_nonneg (by linarith : 0 ≤ 2-4*t) he]

/-- One random remainder works simultaneously for every winner, comparison count
and tolerance. In particular the tolerance can tend to zero. -/
theorem oracle_bound (hf : UnitDensity f f') :
    ∃ Y, Budget f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X →
      ∀ m, Wins X m → ∀ k ∈ menu n, ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      lossAt f m X ≤ (1+4*t)*lossAt f k X + 4/t*Y ⟨n,X⟩ := by
  obtain ⟨Y, hy, h⟩ := empirical_comparison hf
  refine ⟨Y, hy, ?_⟩
  filter_upwards [h, menu_pos] with n hn hp X hx m hm k hk t ht ht'
  obtain ⟨a, _, ha, hb⟩ := hn X hx
  have h1 := hb m k (hp m hm.1) (hp k hk) t
  have h2 := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hm.2 k hk))
  have h3 := mul_le_mul_of_nonneg_right ha (hy.1 ⟨n,X⟩)
  apply absorb (show 0 ≤ lossAt f k X from loss_nonneg _ _ _ _) ht ht' (hy.1 ⟨n,X⟩)
  apply le_of_mul_le_mul_left _ ((wpos _).trans_le ha)
  dsimp only [excess] at h1
  linarith only [h1, h2, h3]

end OracleCount.RegularSecond.Aggregate
