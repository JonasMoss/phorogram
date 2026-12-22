module

public import LineUpper.Replace

/-! A piece of a density on the line, rescaled to a density on [0,1], with the observations in it.
Losses in the two scales are compared bin by bin. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f φ γ : ℝ → ℝ} {n N : ℕ} {X : Fin n → ℝ} {Y : Fin N → ℝ} {B C D : Bins}
  {a b l r u w q τ x : ℝ} {allowed : ℝ → Prop}

/-- On [u,u+w] the density f has mass q, and f/q becomes φ after rescaling to [0,1]. The function
γ is the derivative of φ. -/
structure Piece (f : ℝ → ℝ) (u w q : ℝ) (φ γ : ℝ → ℝ) : Prop where
  hw : 0 < w
  hq : 0 < q
  dens : Dens φ γ
  eq : ∀ x ∈ Icc (0:ℝ) 1, f (u+w*x) = q/w*φ x

/-- Y has the observations of X in [u,u+w), rescaled. -/
def SubSample (X : Fin n → ℝ) (Y : Fin N → ℝ) (u w : ℝ) : Prop :=
  ∀ l r, 0 ≤ l → r ≤ 1 → (N:ℝ)*sampleMass Y l r = n*sampleMass X (u+w*l) (u+w*r)

/-- The same error in both scales. -/
theorem Piece.bin (hP : Piece f u w q φ γ) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    w*binLossOf f X (u+w*l) (u+w*r) = ∫ x in l..r, (q*φ x - (N/n:ℝ)*sampleHeight Y l r)^2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hN' : (N:ℝ) ≠ 0 := by positivity
  have hw := hP.hw
  have h1 := intervalIntegral.smul_integral_comp_add_mul (a := l) (b := r)
    (fun x => (f x - sampleHeight X (u+w*l) (u+w*r))^2) w u
  rw [smul_eq_mul] at h1
  rw [binLossOf, ← h1, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hlr.le] at hx
  have h2 : sampleHeight X (u+w*l) (u+w*r) = (N/n:ℝ)*sampleHeight Y l r/w := by
    have h3 : sampleMass X (u+w*l) (u+w*r) = (N/n:ℝ)*sampleMass Y l r := by
      have := hS l r hl hr
      field_simp; linarith
    have := (sub_pos.mpr hlr).ne'
    rw [sampleHeight, sampleHeight, h3, show u+w*r-(u+w*l) = w*(r-l) by ring]
    field_simp
  rw [hP.eq x ⟨hl.trans hx.1, hx.2.trans hr⟩, h2]
  field_simp

theorem Piece.bin_unit (hP : Piece f u w q φ γ) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    (N/n:ℝ)^2*binLossOf φ Y l r ≤ 2*(w*binLossOf f X (u+w*l) (u+w*r)) +
      2*(q-N/n)^2*∫ x in l..r, φ x ^ 2 := by
  have hc := hP.dens.cont
  rw [hP.bin hS hn hN hl hlr hr, binLossOf, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_mono_on hlr.le ?_ ?_ fun x _ => ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · nlinarith [sq_nonneg ((q*φ x - (N/n:ℝ)*sampleHeight Y l r) + (q-N/n)*φ x)]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem Piece.bin_line (hP : Piece f u w q φ γ) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    w*binLossOf f X (u+w*l) (u+w*r) ≤ 2*(N/n:ℝ)^2*binLossOf φ Y l r +
      2*(q-N/n)^2*∫ x in l..r, φ x ^ 2 := by
  have hc := hP.dens.cont
  rw [hP.bin hS hn hN hl hlr hr, binLossOf, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_mono_on hlr.le ?_ ?_ fun x _ => ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · nlinarith [sq_nonneg ((N/n:ℝ)*(φ x - sampleHeight Y l r) - (q-N/n)*φ x)]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Local optimality in the unit scale. -/
theorem Piece.replace (hP : Piece f u w q φ γ) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) (h : LineNear f X τ B)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (ha : IsKnot B (u+w*a)) (hb : IsKnot B (u+w*b))
    (hD : Patch allowed a b D) :
    ∃ C, Patch (fun _ => True) a b C ∧
      (∀ e ∈ insideBins B (u+w*a) (u+w*b), ((e.1-u)/w, (e.2-u)/w) ∈ C) ∧
      (N/n:ℝ)^2*lossOf φ Y C ≤ 4*(N/n:ℝ)^2*lossOf φ Y D +
        6*(q-N/n)^2*(∫ x in a..b, φ x ^ 2) + 2*w*τ := by
  have hw := hP.hw
  have hφ2 : IntervalIntegrable (fun x => φ x ^ 2) volume a b :=
    (hP.dens.cont.pow 2).intervalIntegrable _ _
  obtain ⟨C', hC', hsub, hle⟩ := h.replace hf hf2 (show u+w*a < u+w*b by gcongr) ha hb
    (hD.affine u hw)
  have hC := hC'.affine (-u/w) (inv_pos.mpr hw)
  have e1 (x : ℝ) : -u/w + w⁻¹*x = (x-u)/w := by field_simp; ring
  have e2 (x : ℝ) : (u+w*x-u)/w = x := by field_simp; ring
  have e3 (x : ℝ) : u+w*((x-u)/w) = x := by field_simp; ring
  simp only [e1, e2] at hC
  set C := C'.image fun e => ((e.1-u)/w, (e.2-u)/w)
  have hinj : Function.Injective fun e : ℝ × ℝ => ((e.1-u)/w, (e.2-u)/w) := by
    have := affine_inj (-u/w) (inv_pos.mpr hw)
    simpa only [e1] using this
  refine ⟨C, hC, fun e he => Finset.mem_image_of_mem _ (hsub he), ?_⟩
  have h1 : (N/n:ℝ)^2*lossOf φ Y C ≤ 2*(w*lossOf f X C') +
      2*(q-N/n)^2*∫ x in a..b, φ x ^ 2 := by
    rw [← hC.sum_integral hab.le hφ2]
    unfold lossOf
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have h2 : ∑ e ∈ C', 2*(w*binLossOf f X e.1 e.2) =
        ∑ e ∈ C, 2*(w*binLossOf f X (u+w*e.1) (u+w*e.2)) := by
      rw [Finset.sum_image hinj.injOn]
      exact Finset.sum_congr rfl fun e _ => by rw [e3, e3]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨p1, p2, p3⟩ := hC.proper e he
    exact hP.bin_unit hS hn hN (ha0.trans p1) p2 (p3.trans hb1)
  have h2 : w*lossOf f X (D.image fun e => (u+w*e.1, u+w*e.2)) ≤ 2*(N/n:ℝ)^2*lossOf φ Y D +
      2*(q-N/n)^2*∫ x in a..b, φ x ^ 2 := by
    rw [← hD.sum_integral hab.le hφ2]
    unfold lossOf
    rw [Finset.sum_image (affine_inj u hw).injOn, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨p1, p2, p3⟩ := hD.proper e he
    exact hP.bin_line hS hn hN (ha0.trans p1) p2 (p3.trans hb1)
  have h3 := mul_le_mul_of_nonneg_left hle hw.le
  linarith

end OracleCount
