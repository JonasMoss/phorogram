module

public import RegularSecond.Counter.LineDipEdge

/-! # A nearly constant background slope on the support of the wave

The difference between the masses of neighbouring cells is close to Ah²,
where −A is the reference slope. Thus the interaction with the oscillation
is controlled by one trigonometric sum against the bump. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter.LineDip
open LineValues

variable {g g' ψ : ℝ → ℝ} {A L h a x b : ℝ} {N : ℕ}

private theorem affine (hg : Smooth g g') (hA : 0 < A) (hh : 0 < h)
    (hl : ∀ y z, |g' y - g' z| ≤ L * |y-z|) (hl₀ : 0 ≤ L) (hlh : L * h ≤ A/16)
    (hx : |g' x + A| ≤ A/16) {j : ℤ}
    (hey : ∀ y ∈ cell h a j, |y-x| ≤ h) :
    |mass g h a j - h * (g x - A * ((a + (j + 1/2) * h) - x))| ≤ A/8 * h^2 := by
  let r (y : ℝ) := g y - (g x - A * (y - x))
  have hc : Continuous r := hg.cont.sub (continuous_const.sub (continuous_const.mul
    (continuous_id.sub continuous_const)))
  have hr (y : ℝ) : HasDerivAt r (g' y + A) y := by
    refine ((hg.deriv y).sub ((((hasDerivAt_id' y).sub_const x).const_mul A).const_sub (g x))).congr_deriv ?_
    ring
  have hb (y : ℝ) (hy : y ∈ cell h a j) : |r y| ≤ A/8 * h := by
    have hyy := hey y hy
    have eq : r x = 0 := by simp [r]
    have hp : ∀ z ∈ Icc (x-h) (x+h), ‖g' z + A‖ ≤ A/8 := by
      intro z hz
      have hzx : |z-x| ≤ h := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h1 := (hl z x).trans ((mul_le_mul_of_nonneg_left hzx hl₀).trans hlh)
      rw [Real.norm_eq_abs]
      have := abs_add_le (g' z - g' x) (g' x + A)
      rw [← add_assoc, sub_add_cancel] at this
      linarith
    have hi : x ∈ Icc (x-h) (x+h) := ⟨by linarith, by linarith⟩
    have hj : y ∈ Icc (x-h) (x+h) := ⟨by linarith [(abs_le.mp hyy).1], by linarith [(abs_le.mp hyy).2]⟩
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := A/8)
      (fun z _ => (hr z).hasDerivWithinAt) hp (convex_Icc _ _) hi hj
    rw [eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this.trans (by gcongr)
  have hi := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := a) j).lt_top
    (f := r) (fun y hy => (Real.norm_eq_abs _).le.trans (hb y hy))
  rw [volume_cell hh, Real.norm_eq_abs] at hi
  let z := a + ((j:ℝ) + 1/2) * h
  have he : (∫ y in cell h a j, r y) = mass g h a j - h * (g x - A * (z - x)) := by
    rw [← integral_lin hh z (-A) (g x - A * (z - x)), show Ioc (z - h / 2) (z + h / 2) = cell h a j from
      (cell_eq _ _ _).symm, mass, ← integral_sub (cont_cell hg.cont _) (cont_cell (by fun_prop) _)]
    congr 1; ext y; unfold r; ring
  rw [he] at hi
  exact hi.trans_eq (by ring)

private theorem adjacent (hg : Smooth g g') (hA : 0 < A) (hh : 0 < h)
    (hl : ∀ y z, |g' y - g' z| ≤ L * |y-z|) (hl₀ : 0 ≤ L) (hlh : L * h ≤ A/16)
    (j : ℤ) (hx : |g' (a + j * h) + A| ≤ A/16) :
    |mass g h a (j-1) - mass g h a j - A * h^2| ≤ A/4 * h^2 := by
  have h1 := affine (a := a) (j := j-1) hg hA hh hl hl₀ hlh hx (by
    intro y hy; rw [cell, mem_Ioc] at hy; push_cast at hy
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
  have h2 := affine (a := a) (j := j) hg hA hh hl hl₀ hlh hx (by
    intro y hy; rw [cell, mem_Ioc] at hy
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
  rw [abs_le] at h1 h2 ⊢
  push_cast at h1
  constructor <;> linarith

def trig (ψ : ℝ → ℝ) (N : ℕ) (h a : ℝ) : ℝ :=
  h * ∑' j : ℤ, ψ (a + j*h) * cos (π * ((2*N:ℕ):ℝ) * (a + j*h))

theorem compare (hg : Smooth g g') (hA : 0 < A) (hh : 0 < h)
    (hl : ∀ y z, |g' y - g' z| ≤ L * |y-z|) (hl₀ : 0 ≤ L) (hlh : L * h ≤ A/16)
    (ha : ∀ x ∈ Icc (1/4:ℝ) (1/2), |g' x + A| ≤ A/16)
    (H : Bump ψ) (B : Bdd ψ (deriv ψ) (1/2)) (hb : 0 < b) (N : ℕ) (a : ℝ) :
    |projEdge g (wave b ψ (2*N)) h a - b * A * trig ψ N h a| ≤
      b * A / 4 * (h * ∑' j : ℤ, ψ (a + j*h)) := by
  let X (j : ℤ) := a + j*h
  let Y (j : ℤ) := cos (π * ((2*N:ℕ):ℝ) * X j)
  let M (j : ℤ) := mass g h a (j-1) - mass g h a j
  have sf := edges_finite hh a B.z
  have s1 : Summable fun j => M j * wave b ψ (2*N) (X j) :=
    summable_of_hasFiniteSupport (sf.subset fun j hj h => hj (by change ψ (X j) = 0 at h; simp [wave, h]))
  have s2 : Summable fun j => ψ (X j) * Y j :=
    summable_of_hasFiniteSupport (sf.subset fun _ he => left_ne_zero_of_mul he)
  have st := (s1.hasSum.div_const h).sub ((s2.hasSum.mul_left h).mul_left (b * A))
  have su := ((B.sum hh a).hasSum.mul_left h).mul_left (b * A / 4)
  have pt (j : ℤ) : |M j * wave b ψ (2*N) (X j) / h - b * A * (h * (ψ (X j) * Y j))| ≤
      b * A / 4 * (h * ψ (X j)) := by
    by_cases hx : X j ∈ Icc (1/4:ℝ) (1/2)
    · have he : |M j - A * h^2| ≤ A/4 * h^2 := adjacent hg hA hh hl hl₀ hlh j (ha _ hx)
      have hp := H.nonneg (X j)
      have hy : |Y j| ≤ 1 := abs_cos_le_one _
      calc
        _ = |(M j - A*h^2) * b * ψ (X j) * Y j / h| := by
          congr 1; unfold wave Y; field_simp
        _ ≤ A/4 * h^2 * b * ψ (X j) * 1 / h := by
          rw [abs_div, abs_of_pos hh, abs_mul, abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg hp]
          gcongr
        _ = _ := by field_simp
    · rw [wave, H.supp _ hx]; simp
  exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (pt j)).1) su.neg st,
    hasSum_le (fun j => (abs_le.mp (pt j)).2) st su⟩

end OracleCount.RegularSecond.Counter.LineDip
