module

public import GridH1.Counts
public import GridCounts.Coarse

/-! # No merger of two adjacent bins lowers the loss

Let l < x < r be consecutive knots of an exact minimizer, z the height of the chord of the counts
over x minus the count at x, and D the same quantity for F. Then 0 ≤ z (2 D - z). In integers this
is `Mergeable`, a condition on three consecutive points of a chain. D is at most the product of the
two lengths over their sum times √(l ∫ f'²), l the length of both bins together. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {l x r : ℝ} {k : ℕ → ℕ}

theorem osc_sq (h : Dens f g) {x y : ℝ} (hl : l ≤ x) (hxy : x ≤ y) (hr : y ≤ r) :
    (f y - f x)^2 ≤ (r-l) * ∫ z in l..r, g z ^ 2 := by
  have h0 : 0 ≤ ∫ z in l..r, g z ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  rcases hxy.eq_or_lt with rfl | hlt
  · rw [sub_self, zero_pow two_ne_zero]; exact mul_nonneg (by linarith) h0
  rw [h.ftc]
  refine (integral_cauchy hlt (h.int _ _) (h.sq _ _)).trans ?_
  refine mul_le_mul (by linarith) (intervalIntegral.integral_mono_interval hl hxy hr
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (h.sq _ _))
    (intervalIntegral.integral_nonneg_of_forall hxy fun _ => sq_nonneg _) (by linarith)

/-- The deviation of F from its chord. -/
theorem chordDev_le (h : Dens f g) (hlx : l < x) (hxr : x < r) :
    |chordDev f l x r| ≤ (x-l)*(r-x)/(r-l) * √((r-l) * ∫ z in l..r, g z ^ 2) := by
  have h1 := sub_pos.mpr hlx
  have h2 := sub_pos.mpr hxr
  have h3 := sub_pos.mpr (hlx.trans hxr)
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (prim f) f hlx
    (prim_cont h.cont).continuousOn fun z _ => prim_deriv h.cont z
  obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_eq_slope (prim f) f hxr
    (prim_cont h.cont).continuousOn fun z _ => prim_deriv h.cont z
  have e : chordDev f l x r = (x-l)*(r-x)/(r-l) * (f v - f u) := by
    rw [hu', hv', chordDev]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.abs_le_sqrt (osc_sq h hu.1.le (hu.2.trans hv.1).le hv.2.le)

theorem join_lossOf {allowed : ℝ → Prop} (h : PartitionOn allowed B) (he : (l,x) ∈ B)
    (hf : (x,r) ∈ B) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    lossOf f X (joinBin B l x r) - lossOf f X B =
      binLossOf f X l r - binLossOf f X l x - binLossOf f X x r := by
  have hne : (x,r) ∈ B.erase (l,x) := by
    refine Finset.mem_erase.mpr ⟨?_, hf⟩
    intro e
    have := (h.proper _ he).2.1
    simp only [Prod.mk.injEq] at e
    simp only at this
    linarith [e.1]
  unfold lossOf joinBin
  rw [Finset.sum_insert (h.not_mem_join he hf), ← Finset.add_sum_erase B _ he,
    ← Finset.add_sum_erase _ _ hne]
  ring

/-- z (2D - z) ≥ 0 for adjacent bins of a minimizer. -/
theorem fit_merge (h : GridFit f X G B) (hc : Continuous f) (he : (l,x) ∈ B) (hf : (x,r) ∈ B) :
    0 ≤ (fittedCDF X l r x - leftCDF X x) *
      (2*chordDev f l x r - (fittedCDF X l r x - leftCDF X x)) := by
  have h1 : l < x := (h.1.proper _ he).2.1
  have h2 : x < r := (h.1.proper _ hf).2.1
  have h3 := join_lossOf h.1 he hf f X
  rw [bin_gain hc h1 h2] at h3
  have h4 := gridFit_lossOf hc h (h.1.join he hf)
  have h5 : 0 < (x-l)*(r-x) := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  have h6 : 0 < r-l := sub_pos.mpr (h1.trans h2)
  by_contra! h7
  have : (r-l) * ((fittedCDF X l r x - leftCDF X x) *
      (2*chordDev f l x r - (fittedCDF X l r x - leftCDF X x))) / ((x-l)*(r-x)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h6 h7) h5
  linarith

/-- Lattice form of the height of the chord of the counts. -/
theorem fitted_grid (X : Fin n → ℝ) (hn : 0 < n) (hG : 0 < G) {a b c : ℕ} (hab : a < b)
    (hbc : b < c) : fittedCDF X ((a:ℝ)/G) ((c:ℝ)/G) ((b:ℝ)/G) - leftCDF X ((b:ℝ)/G) =
      (((gridCum X G c:ℝ)-gridCum X G b)*((b:ℝ)-a) -
        ((gridCum X G b:ℝ)-gridCum X G a)*((c:ℝ)-b))/(n*((c:ℝ)-a)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hs : (0:ℝ) < (c:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab.trans hbc)
  rw [fittedCDF, sampleHeight, grid_mass X (hab.trans hbc).le, leftCDF_gridCum, leftCDF_gridCum,
    ← sub_div, ← sub_div]
  field_simp
  ring

/-- The merging condition for three consecutive points of a chain. A point is a grid index together
with the number of observations to its left. -/
def Mergeable (f : ℝ → ℝ) (n G : ℕ) (P Q R : ℕ × ℕ) : Prop :=
  0 ≤ (((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1)) *
    (2*(n*((R.1:ℝ)-P.1))*chordDev f ((P.1:ℝ)/G) ((Q.1:ℝ)/G) ((R.1:ℝ)/G) -
      (((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1)))

theorem fit_mergeable (s : GridSeq B G m k) (h : GridFit f X G B) (hc : Continuous f) (hn : 0 < n)
    (hG : 0 < G) {i : ℕ} (hi : i+2 ≤ m) :
    Mergeable f n G (k i, gridCum X G (k i)) (k (i+1), gridCum X G (k (i+1)))
      (k (i+2), gridCum X G (k (i+2))) := by
  have h1 := s.lt i (by omega)
  have h2 := s.lt (i+1) (by omega)
  have h3 := fit_merge h hc (s.mem i (by omega)) (s.mem (i+1) (by omega))
  rw [fitted_grid X hn hG h1 h2] at h3
  have hs : (0:ℝ) < n*((k (i+2):ℝ)-k i) := mul_pos (by exact_mod_cast hn)
    (sub_pos.mpr (by exact_mod_cast h1.trans h2))
  unfold Mergeable
  dsimp only
  set z := ((gridCum X G (k (i+2)):ℝ)-gridCum X G (k (i+1)))*((k (i+1):ℝ)-k i) -
        ((gridCum X G (k (i+1)):ℝ)-gridCum X G (k i))*((k (i+2):ℝ)-k (i+1))
  set D := chordDev f ((k i:ℝ)/G) ((k (i+1):ℝ)/G) ((k (i+2):ℝ)/G)
  set w := (n:ℝ)*((k (i+2):ℝ)-k i)
  have e : z*(2*w*D - z) = w^2*(z/w*(2*D-z/w)) := by field_simp
  rw [e]; positivity

end OracleCount.GridH1
