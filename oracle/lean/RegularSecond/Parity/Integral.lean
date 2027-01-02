module
public import RegularSecond.Parity.Kernel
public import RegularSecond.LineSpline.Diag

/-! # Integrating the diagonal over one stage

Split the density into an earlier part, a cloud near half-integers and
a remainder. The earlier part is controlled by the L¹ approximation
error on the grid. The remainder needs only an L¹ bound. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {k : ℝ → ℝ → ℝ} {h δ : ℝ}

variable {f g b r : ℝ → ℝ}

/-- The diagonal bound for arbitrary integrable inputs. -/
theorem weighted (D : IsDom U) (H : Ker U δ k) (hd : 0 < δ) (hh : 0 < h)
    (hg : Integrable g) :
    |∫ x, g x * dq k h x x| ≤ (∫ x, |g x|) * (6 * h ^ 2 / δ ^ 3) +
      7 * h / δ ^ 2 * spread g h := by
  set B := 7 * h / δ ^ 2
  have hqm : Measurable fun x => dq k h x x := (dq_meas H D hd).comp (measurable_id.prodMk measurable_id)
  have hqb : ∀ x, |dq k h x x| ≤ B := fun x => dq_sup H D hd hh x x
  have hav := integrable_avg (a := 0) hh hg
  have hdv : Integrable (dev g h) := hg.sub hav
  have i1 : Integrable fun x => avg g h 0 x * dq k h x x :=
    hav.mul_bdd (c := B) hqm.aestronglyMeasurable (.of_forall hqb)
  have i2 : Integrable fun x => dev g h x * dq k h x x :=
    hdv.mul_bdd (c := B) hqm.aestronglyMeasurable (.of_forall hqb)
  have e : ∫ x, g x * dq k h x x = (∫ x, avg g h 0 x * dq k h x x) +
      ∫ x, dev g h x * dq k h x x := by
    rw [← integral_add i1 i2]; congr 1; ext x; rw [dev]; ring
  have h1 : |∫ x, avg g h 0 x * dq k h x x| ≤ (∫ x, |g x|) * (6 * h ^ 2 / δ ^ 3) := by
    have s1 := hasSum_cells (a := 0) hh i1
    have s2 := (hasSum_mass (a := 0) hh hg.abs).mul_right (6 * h ^ 2 / δ ^ 3)
    have key (j : ℤ) : |∫ x in cell h 0 j, avg g h 0 x * dq k h x x| ≤
        mass (fun x => |g x|) h 0 j * (6 * h ^ 2 / δ ^ 3) := by
      have h0 : |mass g h 0 j| ≤ mass (fun x => |g x|) h 0 j := by
        simpa [mass] using norm_integral_le_integral_norm g (μ := volume.restrict (cell h 0 j))
      simp only [avg]
      rw [setIntegral_step hh (fun j x => mass g h 0 j / h * dq k h x x), integral_const_mul,
        abs_mul, abs_div, abs_of_pos hh]
      calc _ ≤ |mass g h 0 j| / h * (h * (6 * h ^ 2 / δ ^ 3)) :=
            mul_le_mul_of_nonneg_left (diag_cell H hd hh D j) (by positivity)
        _ = |mass g h 0 j| * (6 * h ^ 2 / δ ^ 3) := by field_simp
        _ ≤ _ := by gcongr
    rw [abs_le]
    exact ⟨hasSum_le (fun j => (abs_le.mp (key j)).1) s2.neg s1,
      hasSum_le (fun j => (abs_le.mp (key j)).2) s1 s2⟩
  have h2 : |∫ x, dev g h x * dq k h x x| ≤ B * spread g h := by
    rw [spread, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hdv.abs.const_mul B) (.of_forall fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hqb x) (norm_nonneg _)
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The cloud separates even and odd resolutions despite the old part and the tail. -/
theorem stage {K m : ℕ} {w : ℝ} (P : Pair Ω U) (H : SplineKernel Ω δ k)
    (hK : 4 ≤ K) (hd : δ = 1/(2*(K:ℝ))) (hm : 0 < m) (hh : h = 1/(m:ℝ)) (hs : h ≤ δ/1000)
    (ht : h/δ ≤ w/1000) (hw : 0 < w) (he : ∀ x, f x = g x + b x + r x)
    (hg : Integrable g) (hb : Integrable b) (hr : Integrable r) (hp : ∀ x, 0 ≤ b x)
    (hbm : (∫ x, b x) = w)
    (hsupp : ∀ x, b x ≠ 0 → ∃ i : ℕ, 1 ≤ i ∧ |x - ((i:ℝ)+1/2)| ≤ h/1000)
    (hrm : (∫ x, |r x|) ≤ w/10000) (hgs : spread g h ≤ w/10000) (hg1 : (∫ x, |g x|) ≤ 2) :
    (Even m → 87/100*w*h/δ^2 ≤ ∫ x, f x * dq (cut U k) h x x) ∧
    (Odd m → (∫ x, f x * dq (cut U k) h x x) ≤ 73/100*w*h/δ^2) := by
  have hh0 : 0 < h := by rw [hh]; positivity
  have hK0 : 0 < K := by omega
  have hd0 : 0 < δ := by rw [hd]; positivity
  let d := fun x => dq (cut U k) h x x
  have hc := ker_cut P hd0 H
  have hme : Measurable d := (dq_meas hc P.dom hd0).comp (measurable_id.prodMk measurable_id)
  have hbd (x : ℝ) : |d x| ≤ 7*h/δ^2 := dq_sup hc P.dom hd0 hh0 x x
  have int {u : ℝ → ℝ} (hu : Integrable u) : Integrable (fun x => u x * d x) :=
    hu.mul_bdd (c := 7*h/δ^2) hme.aestronglyMeasurable (.of_forall hbd)
  have et : (∫ x, f x * d x) =
      (∫ x, g x * d x) + (∫ x, b x * d x) + ∫ x, r x * d x := by
    have ig : Integrable (fun x => g x * d x + b x * d x) := (int hg).add (int hb)
    rw [← integral_add (int hg) (int hb), ← integral_add ig (int hr)]
    congr 1; ext x; rw [he]; ring
  let R := w*h/δ^2
  have hR : 0 ≤ R := by unfold R; positivity
  have eg : |∫ x, g x * d x| ≤ 13/1000 * R := by
    refine (weighted P.dom hc hd0 hh0 hg).trans ?_
    calc _ ≤ 2 * (6*h^2/δ^3) + 7*h/δ^2 * (w/10000) := by gcongr
         _ = 12*h/δ^2 * (h/δ) + 7*h/δ^2 * (w/10000) := by ring
         _ ≤ 12*h/δ^2 * (w/1000) + 7*h/δ^2 * (w/10000) := by gcongr
         _ = 127/10000 * R := by unfold R; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hR
  have er : |∫ x, r x * d x| ≤ 7/10000 * R := by
    calc _ ≤ (∫ x, |r x|) * (7*h/δ^2) := by
          rw [← integral_mul_const, ← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hr.abs.mul_const _) (.of_forall fun x => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)
         _ ≤ (w/10000) * (7*h/δ^2) := by gcongr
         _ = _ := by unfold R; ring
  have aux (x : ℝ) (hx : b x ≠ 0) :
      (Even m → 9/10*h/δ^2 ≤ d x) ∧ (Odd m → d x ≤ 7/10*h/δ^2) := by
    obtain ⟨i, hi, hxi⟩ := hsupp x hx
    exact diagonal P H hK hd hi hm hh hs hxi
  change (Even m → 87/100*w*h/δ^2 ≤ ∫ x, f x * d x) ∧
    (Odd m → (∫ x, f x * d x) ≤ 73/100*w*h/δ^2)
  rw [et, show 87/100*w*h/δ^2 = 87/100*R by unfold R; ring,
    show 73/100*w*h/δ^2 = 73/100*R by unfold R; ring]
  constructor
  · intro hev
    have h1 : 9/10*R ≤ ∫ x, b x * d x := by
      calc _ = ∫ x, b x * (9/10*h/δ^2) := by rw [integral_mul_const, hbm]; unfold R; ring
           _ ≤ _ := by
             refine integral_mono (hb.mul_const _) (int hb) fun x => ?_
             by_cases hx : b x = 0
             · simp [hx]
             · exact mul_le_mul_of_nonneg_left ((aux x hx).1 hev) (hp x)
    linarith only [(abs_le.mp eg).1,(abs_le.mp er).1, h1, hR]
  · intro ho
    have h2 : (∫ x, b x * d x) ≤ 7/10*R := by
      calc _ ≤ ∫ x, b x * (7/10*h/δ^2) := by
              refine integral_mono (int hb) (hb.mul_const _) fun x => ?_
              by_cases hx : b x = 0
              · simp [hx]
              · exact mul_le_mul_of_nonneg_left ((aux x hx).2 ho) (hp x)
           _ = _ := by rw [integral_mul_const, hbm]; unfold R; ring
    linarith only [(abs_le.mp eg).2,(abs_le.mp er).2, h2, hR]

end OracleCount.RegularSecond.Parity
