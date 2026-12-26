module

public import RegularSecond.LineValues.Edges
public import RegularSecond.LineValues.Rough

/-! # Sums over the edges of a grid

For F with bounded support: Σ F(a+kh) is ∫F/h up to ∫|F'|, uniformly in the origin, and sums against
$\cos(α+tk)$ are at most ∫|F'| / |2 sin(t/2)|, by summation by parts. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues

variable {F F' ψ ψ' : ℝ → ℝ} {h a R : ℝ}

/-- F' is the continuous derivative of F, and both vanish outside [-R,R]. -/
structure Bdd (F F' : ℝ → ℝ) (R : ℝ) : Prop where
  deriv : ∀ x, HasDerivAt F (F' x) x
  cont : Continuous F'
  z : ∀ x, R < |x| → F x = 0
  z1 : ∀ x, R < |x| → F' x = 0

theorem integrable_of_supp {u : ℝ → ℝ} (hu : Continuous u) (h0 : ∀ x, R < |x| → u x = 0) :
    Integrable u :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R)) fun x hx => by
      by_contra hc
      exact hx (h0 x (by by_contra h2; exact hc (abs_le.mp (not_lt.mp h2)))))

theorem Bdd.contF (H : Bdd F F' R) : Continuous F :=
  continuous_iff_continuousAt.mpr fun x => (H.deriv x).continuousAt

theorem Bdd.i (H : Bdd F F' R) : Integrable F := integrable_of_supp H.contF H.z
theorem Bdd.i1 (H : Bdd F F' R) : Integrable fun x => |F' x| := (integrable_of_supp H.cont H.z1).abs

/-- The variation over a part of a bin. -/
theorem Bdd.step (H : Bdd F F' R) (j : ℤ) {x : ℝ} (h1 : a + j * h ≤ x)
    (h2 : x ≤ a + (j + 1) * h) : |F x - F (a + j * h)| ≤ ∫ x in cell h a j, |F' x| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => H.deriv y)
    (H.cont.intervalIntegrable _ _), intervalIntegral.integral_of_le h1]
  refine abs_integral_le_integral_abs.trans ?_
  exact setIntegral_mono_set H.i1.integrableOn (.of_forall fun _ => abs_nonneg _)
    (Ioc_subset_Ioc_right h2).eventuallySubset

theorem Bdd.sum (H : Bdd F F' R) (hh : 0 < h) (a : ℝ) : Summable fun k : ℤ => F (a + k * h) :=
  summable_edges hh a H.z

/-- **Riemann sums.** -/
theorem Bdd.riemann (H : Bdd F F' R) (hh : 0 < h) (a : ℝ) :
    |h * ∑' k : ℤ, F (a + k * h) - ∫ x, F x| ≤ h * ∫ x, |F' x| := by
  have s1 := ((H.sum hh a).hasSum.mul_left h).sub (hasSum_cells (a := a) hh H.i)
  have s2 := (hasSum_cells (a := a) hh H.i1).mul_left h
  have key (j : ℤ) : |h * F (a + j * h) - ∫ x in cell h a j, F x| ≤ h * ∫ x in cell h a j, |F' x| := by
    have e : h * F (a + j * h) - ∫ x in cell h a j, F x = -∫ x in cell h a j, (F x - F (a + j * h)) := by
      rw [integral_sub H.i.integrableOn (integrableOn_const (volume_cell_ne_top j)),
        setIntegral_const_cell hh]; ring
    rw [e, abs_neg]
    have := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := a) j).lt_top
      fun x hx => (Real.norm_eq_abs (F x - F (a + j * h))).le.trans (H.step j hx.1.le hx.2)
    rw [volume_cell hh, Real.norm_eq_abs] at this; linarith
  exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (key j)).1) s2.neg s1,
    hasSum_le (fun j => (abs_le.mp (key j)).2) s1 s2⟩

/-- **Summation by parts.** -/
theorem Bdd.osc (H : Bdd F F' R) (hh : 0 < h) (a α t : ℝ) :
    |2 * sin (t / 2)| * |∑' k : ℤ, F (a + k * h) * cos (α + t * k)| ≤ ∫ x, |F' x| := by
  let s : ℤ → ℝ := fun k => sin (α + t * (k - 1 / 2))
  have hs (k : ℤ) : |s k| ≤ 1 := abs_sin_le_one _
  have hsum := H.sum hh a
  have m1 (u : ℤ → ℝ) : Summable fun k : ℤ => F (a + k * h) * u k :=
    summable_of_hasFiniteSupport ((edges_finite hh a H.z).subset fun k hk => left_ne_zero_of_mul hk)
  have e1 : 2 * sin (t / 2) * ∑' k : ℤ, F (a + k * h) * cos (α + t * k) =
      ∑' k : ℤ, (F (a + k * h) * s (k + 1) - F (a + k * h) * s k) := by
    rw [← tsum_mul_left]; congr 1; ext k
    simp only [s]; push_cast
    rw [← mul_sub, sin_sub_sin, show (α + t * (k + 1 - 1 / 2) + (α + t * (k - 1 / 2))) / 2 = α + t * k by ring,
      show (α + t * (k + 1 - 1 / 2) - (α + t * (k - 1 / 2))) / 2 = t / 2 by ring]
    ring
  have e2 : ∑' k : ℤ, F (a + k * h) * s k = ∑' k : ℤ, F (a + (k + 1 : ℤ) * h) * s (k + 1) :=
    ((Equiv.addRight (1:ℤ)).tsum_eq fun k : ℤ => F (a + k * h) * s k).symm
  have m2 : Summable fun k : ℤ => F (a + (k + 1 : ℤ) * h) * s (k + 1) :=
    (Equiv.addRight (1:ℤ)).summable_iff.mpr (m1 s)
  rw [← abs_mul, e1, (m1 fun k => s (k + 1)).tsum_sub (m1 s), e2, ← (m1 _).tsum_sub m2]
  have s2 := hasSum_cells (a := a) hh H.i1
  have key (k : ℤ) : |F (a + k * h) * s (k + 1) - F (a + (k + 1 : ℤ) * h) * s (k + 1)| ≤
      ∫ x in cell h a k, |F' x| := by
    rw [← sub_mul, abs_mul, abs_sub_comm]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hs _)).trans ?_
    refine H.step k ?_ (by push_cast; exact le_rfl)
    push_cast; nlinarith
  have s1 := ((m1 fun k => s (k + 1)).sub m2).hasSum
  exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (key j)).1) s2.neg s1,
    hasSum_le (fun j => (abs_le.mp (key j)).2) s1 s2⟩

/-- The squared increments are negligible. -/
theorem Bdd.incr (H : Bdd F F' R) (hh : 0 < h) (a : ℝ) :
    Summable (fun k : ℤ => (F (a + (k + 1 : ℤ) * h) - F (a + k * h)) ^ 2) ∧
    ∑' k : ℤ, (F (a + (k + 1 : ℤ) * h) - F (a + k * h)) ^ 2 ≤ h * ∫ x, F' x ^ 2 := by
  have hm := memLp_of_supp H.cont H.z1
  have s2 := (hasSum_cells (a := a) hh hm.integrable_sq).mul_left h
  have key (k : ℤ) : (F (a + (k + 1 : ℤ) * h) - F (a + k * h)) ^ 2 ≤
      h * ∫ x in cell h a k, F' x ^ 2 := by
    refine le_trans (le_of_eq ?_) (mass_sq_le hh hm k)
    rw [mass, cell, ← intervalIntegral.integral_of_le (by nlinarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => H.deriv y)
        (H.cont.intervalIntegrable _ _)]
    push_cast; rfl
  have s1 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) key s2.summable
  exact ⟨s1, hasSum_le key s1.hasSum s2⟩

/-- F² for F = ψ. -/
theorem Bdd.square (H : Bdd ψ ψ' R) : Bdd (fun x => ψ x ^ 2) (fun x => 2 * ψ x * ψ' x) R := by
  refine ⟨fun x => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((H.deriv x).pow 2).congr_deriv (by norm_num)
  · have := H.contF; have := H.cont; fun_prop
  · simp only [H.z x hx]; norm_num
  · simp only [H.z x hx]; ring

variable {β : ℝ} {N : ℕ}

/-- The primitive of the wave. -/
def wave (β : ℝ) (ψ : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := β * ψ x * cos (π * N * x)

/-- **Upper bound for every grid.** -/
theorem Bdd.wave_le (H : Bdd ψ ψ' R) (hh : 0 < h) (a : ℝ) (hs : sin (π * (N * h)) ≠ 0) :
    ∑' k : ℤ, (wave β ψ N (a + (k + 1 : ℤ) * h) - wave β ψ N (a + k * h)) ^ 2 ≤
      2 * β ^ 2 * ((∫ x, ψ x ^ 2) / h + (∫ x, |2 * ψ x * ψ' x|) +
        (∫ x, |2 * ψ x * ψ' x|) / (2 * |sin (π * (N * h))|)) := by
  have Q := H.square
  let t : ℤ → ℝ := fun k => wave β ψ N (a + k * h)
  have m0 : Summable fun k => t k ^ 2 := summable_edges hh a (F := fun x => wave β ψ N x ^ 2)
    (R := R) fun x hx => by rw [wave, H.z x hx]; ring
  have m1 : Summable fun k => t (k + 1) ^ 2 := (Equiv.addRight (1:ℤ)).summable_iff.mpr m0
  have m2 : ∑' k, t (k + 1) ^ 2 = ∑' k, t k ^ 2 := (Equiv.addRight (1:ℤ)).tsum_eq fun k => t k ^ 2
  have m3 : ∑' k, (t (k + 1) - t k) ^ 2 ≤ 4 * ∑' k, t k ^ 2 := by
    have b (k : ℤ) : (t (k + 1) - t k) ^ 2 ≤ 2 * t (k + 1) ^ 2 + 2 * t k ^ 2 := by
      nlinarith [sq_nonneg (t (k + 1) + t k)]
    have m4 := (m1.mul_left 2).add (m0.mul_left 2)
    refine ((Summable.of_nonneg_of_le (fun _ => sq_nonneg _) b m4).tsum_le_tsum b m4).trans ?_
    rw [(m1.mul_left 2).tsum_add (m0.mul_left 2), tsum_mul_left, tsum_mul_left, m2]
    linarith
  have m5 : Summable fun k : ℤ => ψ (a + k * h) ^ 2 * cos (2 * (π * N) * a + 2 * (π * (N * h)) * k) :=
    summable_of_hasFiniteSupport ((edges_finite hh a Q.z).subset fun k hk => left_ne_zero_of_mul hk)
  have e : ∑' k, t k ^ 2 = β ^ 2 / 2 * (∑' k : ℤ, ψ (a + k * h) ^ 2 + ∑' k : ℤ, ψ (a + k * h) ^ 2 *
      cos (2 * (π * N) * a + 2 * (π * (N * h)) * k)) := by
    rw [← (Q.sum hh a).tsum_add m5, ← tsum_mul_left]
    congr 1; ext k
    simp only [t, wave]
    rw [show 2 * (π * N) * a + 2 * (π * (N * h)) * k = 2 * (π * N * (a + k * h)) by ring, cos_two_mul]
    ring
  have b1 := (abs_le.mp (Q.riemann hh a)).2
  have b2 := Q.osc hh a (2 * (π * N) * a) (2 * (π * (N * h)))
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), abs_mul, abs_two] at b2
  set V := ∫ x, |2 * ψ x * ψ' x|
  have hs' : 0 < 2 * |sin (π * (N * h))| := by positivity
  have b3 := (le_abs_self _).trans ((le_div_iff₀' hs').mpr b2)
  have b4 : ∑' k : ℤ, ψ (a + k * h) ^ 2 ≤ (∫ x, ψ x ^ 2) / h + V := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hh]; linarith
  refine m3.trans ?_
  rw [e]
  have : 0 ≤ β ^ 2 := sq_nonneg _
  nlinarith

/-- **Lower bound for the grid (1/N, 0).** -/
theorem Bdd.wave_ge (H : Bdd ψ ψ' R) (hN : 0 < N) :
    β ^ 2 * (4 * (N * (∫ x, ψ x ^ 2) - ∫ x, |2 * ψ x * ψ' x|) - (∫ x, ψ' x ^ 2) / N) ≤
      ∑' k : ℤ, (wave β ψ N (0 + (k + 1 : ℤ) * (1 / N)) - wave β ψ N (0 + k * (1 / N))) ^ 2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hh : 0 < 1 / (N:ℝ) := by positivity
  have Q := H.square
  let t : ℤ → ℝ := fun k => ψ (0 + k * (1 / N))
  have m0 : Summable fun k => t k ^ 2 := Q.sum hh 0
  have m1 : Summable fun k => t (k + 1) ^ 2 := (Equiv.addRight (1:ℤ)).summable_iff.mpr m0
  have m2 : ∑' k, t (k + 1) ^ 2 = ∑' k, t k ^ 2 := (Equiv.addRight (1:ℤ)).tsum_eq fun k => t k ^ 2
  obtain ⟨n1, n2⟩ := H.incr hh 0
  have ew (k : ℤ) : wave β ψ N (0 + k * (1 / N)) = β * t k * (-1) ^ k := by
    rw [wave, show π * N * (0 + k * (1 / N)) = k * π by field_simp; ring, cos_int_mul_pi]
  have e (k : ℤ) : (wave β ψ N (0 + (k + 1 : ℤ) * (1 / N)) - wave β ψ N (0 + k * (1 / N))) ^ 2 =
      β ^ 2 * ((2 * t (k + 1) ^ 2 + 2 * t k ^ 2) - (t (k + 1) - t k) ^ 2) := by
    rw [ew, ew, zpow_add_one₀ (by norm_num)]
    have : ((-1:ℝ) ^ k) ^ 2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    linear_combination (β ^ 2 * (t (k + 1) + t k) ^ 2) * this
  simp_rw [e]
  rw [tsum_mul_left, ((m1.mul_left 2).add (m0.mul_left 2)).tsum_sub n1,
    (m1.mul_left 2).tsum_add (m0.mul_left 2), tsum_mul_left, tsum_mul_left, m2]
  have b1 := (abs_le.mp (Q.riemann hh 0)).1
  have b2 : N * (∫ x, ψ x ^ 2) - ∫ x, |2 * ψ x * ψ' x| ≤ ∑' k, t k ^ 2 := by
    have := mul_le_mul_of_nonneg_left b1 hN'.le
    have e1 : (N:ℝ) * (1 / N * ∑' k, t k ^ 2 - ∫ x, ψ x ^ 2) = ∑' k, t k ^ 2 - N * ∫ x, ψ x ^ 2 := by
      field_simp
    have e2 : (N:ℝ) * -(1 / N * ∫ x, |2 * ψ x * ψ' x|) = -∫ x, |2 * ψ x * ψ' x| := by field_simp
    have := (e2.symm.le.trans this).trans e1.le
    linarith
  have b3 : ∑' k, (t (k + 1) - t k) ^ 2 ≤ (∫ x, ψ' x ^ 2) / N := n2.trans (le_of_eq (by ring))
  gcongr
  linarith

end OracleCount.RegularSecond.LineValues
