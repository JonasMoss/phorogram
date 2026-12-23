module

public import SharpCount.Basic
public import SharpRisk.Compare

/-! # Tube mass of one inner step

A step of the mesh chain replaces the part of a histogram between two of its knots by one bin with
rounded ends. The two tube masses are close. The histogram may have further knots within distance
ρ after the first knot, since the chain of `block_compare` merges such knots. The case ρ = 0 is
`inner_step`. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

theorem tri_pos' {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ tri a x := div_nonneg (le_max_left _ _) ha.le

theorem tri_top {a : ℝ} (ha : 0 < a) (x : ℝ) : tri a x ≤ 1/a :=
  div_le_div_of_nonneg_right (max_le zero_le_one (sub_le_self _ (by positivity))) ha.le

theorem tri_cts (a : ℝ) : Continuous (tri a) := by unfold tri; fun_prop

/-- The kernel is Lipschitz. -/
theorem tri_dist {a : ℝ} (ha : 0 < a) (x y : ℝ) : |tri a x - tri a y| ≤ |x - y| / a^2 := by
  have h1 := abs_max_sub_max_le_abs (1 - |x|/a) (1 - |y|/a) 0
  have h2 : (1 - |x|/a) - (1 - |y|/a) = (|y| - |x|)/a := by ring
  rw [h2, abs_div, abs_of_pos ha] at h1
  have h3 := abs_abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h3
  unfold tri
  rw [max_comm 0, max_comm 0, ← sub_div, abs_div, abs_of_pos ha]
  calc _ ≤ |x-y|/a/a := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by rw [div_div, sq]

/-- A scaled integral is bounded by the scaled energy. -/
theorem scaled_move {h : ℝ → ℝ} {t x y r E : ℝ} (ht : 0 ≤ t) (hxy : x ≤ y)
    (h1 : IntervalIntegrable h volume x y) (h2 : IntervalIntegrable (fun z => h z ^ 2) volume x y)
    (hE : t^3 * (∫ z in x..y, h z ^ 2) ≤ E) (hr : t*(y-x) ≤ r) :
    t^2 * |∫ z in x..y, h z| ≤ √(r*E) := by
  have h0 : 0 ≤ ∫ z in x..y, h z ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hxy fun _ => sq_nonneg _
  have hc : (∫ z in x..y, h z)^2 ≤ (y-x) * ∫ z in x..y, h z ^ 2 := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · exact integral_cauchy hlt h1 h2
  refine Real.le_sqrt_of_sq_le ?_
  have hyx := sub_nonneg.mpr hxy
  calc (t^2 * |∫ z in x..y, h z|)^2 = t^4 * (∫ z in x..y, h z)^2 := by
        rw [mul_pow, sq_abs]; ring
    _ ≤ t^4 * ((y-x) * ∫ z in x..y, h z ^ 2) := by gcongr
    _ = (t*(y-x)) * (t^3 * ∫ z in x..y, h z ^ 2) := by ring
    _ ≤ r*E := mul_le_mul hr hE (by positivity) (le_trans (by positivity) hr)

/-- An affine function is bounded by its values at the ends. -/
theorem affine_bound {α β p x q K : ℝ} (hp : p ≤ x) (hx : x ≤ q) (h0 : |α| ≤ K)
    (h1 : |α + (q-p)*β| ≤ K) : |α + (x-p)*β| ≤ K := by
  rw [abs_le] at *
  rcases le_total 0 β with h | h
  · have := mul_le_mul_of_nonneg_right (sub_le_sub_right hx p) h
    have := mul_nonneg (sub_nonneg.mpr hp) h
    constructor <;> linarith
  · have := mul_le_mul_of_nonpos_right (sub_le_sub_right hx p) h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) h
    constructor <;> linarith

/-- **One point.** The scaled distances of the empirical distribution to the bin [p₀,p₁) and to
the histogram are close. Here s and e are the knots that are rounded to p₀ and p₁. -/
theorem point_close (hD : Dens f g) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B)
    {t p₀ p₁ q x s e D ρ r E μ : ℝ} (ht : 0 < t) (hn : (n:ℝ) = t^3) (h0 : 0 ≤ p₀)
    (hq : p₀ ≤ q) (hqx : q ≤ x) (hx : x ≤ p₁) (hxq : x-q ≤ D) (hp : p₀ < p₁)
    (hs0 : p₀ ≤ s) (hsD : s-p₀ ≤ D) (hs1 : s ≤ p₁) (he : p₁ ≤ e) (heD : e-p₁ ≤ D) (he1 : e ≤ 1)
    (ks : SharpRisk.IsKnot B s) (ke : SharpRisk.IsKnot B e) (hρ : 0 ≤ ρ)
    (hno : ∀ y ∈ Ioo (s+ρ) e, ¬ SharpRisk.IsKnot B y) (hE1 : n*sqErr f X B p₀ e ≤ E)
    (hE2 : n*binLossOf f X p₀ p₁ ≤ E) (hr : t*(ρ+D) ≤ r) (m1 : t^2*|massErr f X p₀ s| ≤ μ)
    (m2 : t^2*|massErr f X p₁ e| ≤ μ) (m3 : t^2*|massErr f X q x| ≤ μ) :
    |t^2*(sampleMass X p₀ q - (q-p₀)*sampleHeight X p₀ p₁) - gap X B x/t| ≤
      2*μ + 3*√(r*E) := by
  have hf := hD.cont
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  let c := sampleHeight X p₀ p₁
  let u (y : ℝ) : ℝ := (∫ z in (0:ℝ)..y, histogram X B z) - prim f y
  let w (y : ℝ) : ℝ := leftCDF X p₀ + (y-p₀)*c - prim f y
  have hw : 0 < p₁-p₀ := sub_pos.mpr hp
  have hu (y z : ℝ) (h1 : p₀ ≤ y) (h2 : y ≤ z) (h3 : z ≤ e) (h4 : z-y ≤ ρ+D) :
      t^2*|u z - u y| ≤ √(r*E) := by
    have h5 := hist_int X hB (h0.trans h1) h2 (h3.trans he1)
    have h6 : u z - u y = ∫ v in y..z, (histogram X B v - f v) := by
      rw [intervalIntegral.integral_sub h5 (hf.intervalIntegrable _ _), ← prim_sub hf,
        ← intervalIntegral.integral_interval_sub_left
          (hist_int X hB le_rfl (h0.trans (h1.trans h2)) (h3.trans he1))
          (hist_int X hB le_rfl (h0.trans h1) (h2.trans (h3.trans he1)))]
      unfold u; ring
    rw [h6]
    refine scaled_move ht.le h2 (h5.sub (hf.intervalIntegrable _ _))
      (hist_err_int hf X hB (h0.trans h1) h2 (h3.trans he1)) ?_
      ((mul_le_mul_of_nonneg_left h4 ht.le).trans hr)
    rw [← hn]
    exact (mul_le_mul_of_nonneg_left (sqErr_mono hf hB h0 h1 h2 h3 he1) hn0).trans hE1
  have hwm (y z : ℝ) (h1 : p₀ ≤ y) (h2 : y ≤ z) (h3 : z ≤ p₁) (h4 : z-y ≤ ρ+D) :
      t^2*|w z - w y| ≤ √(r*E) := by
    have h6 : w z - w y = ∫ v in y..z, (c - f v) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        ← prim_sub hf, intervalIntegral.integral_const, smul_eq_mul]
      unfold w; ring
    have h7 (a b : ℝ) : IntervalIntegrable (fun v => (c - f v)^2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [h6]
    refine scaled_move ht.le h2 (Continuous.intervalIntegrable (by fun_prop) _ _) (h7 _ _) ?_
      ((mul_le_mul_of_nonneg_left h4 ht.le).trans hr)
    rw [← hn]
    refine (mul_le_mul_of_nonneg_left ?_ hn0).trans hE2
    unfold binLossOf
    simp only [fun v => sub_sq_comm c (f v)] at h7 ⊢
    exact intervalIntegral.integral_mono_interval h1 h2 h3
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (h7 _ _)
  have hm (y z : ℝ) (h : y ≤ z) : massErr f X y z =
      (leftCDF X z - prim f z) - (leftCDF X y - prim f y) := by
    rw [massErr, sampleMass_eq X h]; ring
  have us : u s = leftCDF X s - prim f s := by
    have := hB.at_knot hX (ks.mem hB) (ks.sep hB)
    simp only [u, this]
  have ue : u e = leftCDF X e - prim f e := by
    have := hB.at_knot hX (ke.mem hB) (ke.sep hB)
    simp only [u, this]
  have w0 : w p₀ = leftCDF X p₀ - prim f p₀ := by unfold w; ring
  have hc : (p₁-p₀)*c = leftCDF X p₁ - leftCDF X p₀ := by
    unfold c sampleHeight
    rw [sampleMass_eq X hp.le]; field_simp
  have w1 : w p₁ = leftCDF X p₁ - prim f p₁ := by unfold w; rw [hc]; ring
  have t2 : 0 ≤ t^2 := sq_nonneg t
  have tri3 (α β γ : ℝ) : t^2*|α+β+γ| ≤ t^2*|α| + t^2*|β| + t^2*|γ| := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_three _ _ _) t2
  -- near the first knot
  have near (y : ℝ) (h1 : p₀ ≤ y) (h2 : y ≤ s+ρ) (h3 : y ≤ p₁) :
      t^2*|u y - w y| ≤ μ + 2*√(r*E) := by
    have e1 : u y - w y = (u y - u s) + massErr f X p₀ s + (w p₀ - w y) := by
      rw [hm _ _ hs0, us, w0]; ring
    have e2 : t^2*|u y - u s| ≤ √(r*E) := by
      rcases le_total s y with h | h
      · exact hu s y hs0 h (h3.trans he) (by linarith)
      · rw [abs_sub_comm]; exact hu y s h1 h (hs1.trans he) (by linarith)
    have e3 : t^2*|w p₀ - w y| ≤ √(r*E) := by
      rw [abs_sub_comm]; exact hwm p₀ y le_rfl h1 h3 (by linarith)
    rw [e1]
    linarith [tri3 (u y - u s) (massErr f X p₀ s) (w p₀ - w y)]
  have hmain : t^2*|u x - w x| ≤ μ + 2*√(r*E) := by
    rcases le_total x (s+ρ) with h | h
    · exact near x (hq.trans hqx) h hx
    obtain ⟨c', hc'⟩ := const_of_no_knot X hB (h0.trans (by linarith) : 0 ≤ s+ρ) he1 hno
    have aff (y : ℝ) (h1 : s+ρ ≤ y) (h2 : y ≤ p₁) :
        u y - w y = (u (s+ρ) - w (s+ρ)) + (y-(s+ρ))*(c'-c) := by
      have h3 : (∫ z in (s+ρ)..y, histogram X B z) = (y-(s+ρ))*c' := by
        rw [intervalIntegral.integral_of_le h1, ← integral_Ico_eq_integral_Ioc,
          setIntegral_congr_fun (g := fun _ => c') measurableSet_Ico
            fun z hz => hc' z ⟨hz.1, hz.2.trans_le (h2.trans he)⟩,
          integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
          intervalIntegral.integral_const, smul_eq_mul]
      rw [← intervalIntegral.integral_interval_sub_left
        (hist_int X hB le_rfl (by linarith) (h2.trans (he.trans he1)))
        (hist_int X hB le_rfl (by linarith) (h1.trans (h2.trans (he.trans he1))))] at h3
      unfold u w
      linear_combination h3
    have b0 := near (s+ρ) (by linarith) le_rfl (h.trans hx)
    have b1 : t^2*|u p₁ - w p₁| ≤ μ + 2*√(r*E) := by
      have e1 : u p₁ - w p₁ = (u p₁ - u e) + massErr f X p₁ e + 0 := by
        rw [hm _ _ he, ue, w1]; ring
      have e2 : t^2*|u p₁ - u e| ≤ √(r*E) := by
        rw [abs_sub_comm]; exact hu p₁ e hp.le he le_rfl (by linarith)
      rw [e1]
      have := tri3 (u p₁ - u e) (massErr f X p₁ e) 0
      rw [abs_zero, mul_zero] at this
      linarith [Real.sqrt_nonneg (r*E)]
    have ht2 : 0 < t^2 := by positivity
    rw [mul_comm, ← le_div_iff₀ ht2] at b0 b1 ⊢
    rw [aff p₁ (h.trans hx) le_rfl] at b1
    rw [aff x h hx]
    exact affine_bound h hx b0 b1
  have e0 : t^2*(sampleMass X p₀ q - (q-p₀)*sampleHeight X p₀ p₁) - gap X B x/t =
      t^2*(-massErr f X q x + (w x - w q) + (u x - w x)) := by
    rw [hm _ _ hqx, gap, hn, sampleMass_eq X hq]
    have : t^3*(leftCDF X x - ∫ z in (0:ℝ)..x, histogram X B z)/t =
        t^2*(leftCDF X x - ∫ z in (0:ℝ)..x, histogram X B z) := by field_simp
    rw [this]
    unfold u w c
    ring
  rw [e0, abs_mul, abs_of_nonneg t2]
  refine (tri3 _ _ _).trans ?_
  rw [abs_neg]
  linarith [hwm q x hq hqx hx (by linarith)]

/-! ### Integration over the step -/

/-- Tube mass of the mesh step i → j in local coordinates. -/
def cellTube (a : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (z D : ℝ) (i j : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico i j, (n:ℝ)^(1/3:ℝ) * (prim f (pt z D (l+1)) - prim f (pt z D l)) *
    tri a ((n:ℝ)^(2/3:ℝ) * (sampleMass X (pt z D i) (pt z D l) -
      (pt z D l - pt z D i) * sampleHeight X (pt z D i) (pt z D j)))

theorem gap_measurable (X : Fin n → ℝ) (B : Bins) : Measurable (gap X B) := by
  have h1 : Integrable (histogram X B) := by
    unfold histogram
    exact integrable_finsetSum _ fun e _ =>
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
  exact ((leftCDF_mono X).measurable.sub (intervalIntegral.continuous_primitive
    (fun a b => h1.intervalIntegrable) 0).measurable).const_mul _

theorem histTube_int {a : ℝ} (ha : 0 < a) (hf : Continuous f) (X : Fin n → ℝ) (B : Bins)
    (l r : ℝ) : IntervalIntegrable
      (fun x => tri a (gap X B x / (n:ℝ)^(1/3:ℝ)) * ((n:ℝ)^(1/3:ℝ) * f x)) volume l r := by
  have h1 : IntervalIntegrable (fun x => (n:ℝ)^(1/3:ℝ) * f x) volume l r :=
    (hf.const_mul _).intervalIntegrable _ _
  refine (h1.norm.const_mul (1/a)).mono_fun
    ((((tri_cts a).measurable.comp ((gap_measurable X B).div_const _)).mul
      (hf.measurable.const_mul _)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_mul (tri a _), norm_mul (1/a), norm_norm, Real.norm_of_nonneg (tri_pos' ha _),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/a)]
  exact mul_le_mul_of_nonneg_right (tri_top ha _) (norm_nonneg _)

theorem histTube_add {a : ℝ} (ha : 0 < a) (hf : Continuous f) (X : Fin n → ℝ) (B : Bins)
    (p q r : ℝ) : histTube a f X B p q + histTube a f X B q r = histTube a f X B p r :=
  intervalIntegral.integral_add_adjacent_intervals (histTube_int ha hf X B p q)
    (histTube_int ha hf X B q r)

/-- Tube mass is nonnegative and at most the scaled mass divided by a. -/
theorem histTube_bound {a : ℝ} (ha : 0 < a) (hD : Dens f g) (X : Fin n → ℝ) (B : Bins) {l r : ℝ}
    (hlr : l ≤ r) : 0 ≤ histTube a f X B l r ∧
      histTube a f X B l r ≤ (n:ℝ)^(1/3:ℝ) * (prim f r - prim f l) / a := by
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have h1 (x) : 0 ≤ (n:ℝ)^(1/3:ℝ) * f x := mul_nonneg hT (hD.nonneg x)
  refine ⟨intervalIntegral.integral_nonneg_of_forall hlr fun x =>
    mul_nonneg (tri_pos' ha _) (h1 x), ?_⟩
  have h2 := intervalIntegral.integral_mono hlr (histTube_int ha hD.cont X B l r)
    (((hD.cont.const_mul ((n:ℝ)^(1/3:ℝ))).const_mul (1/a)).intervalIntegrable _ _)
    fun x => mul_le_mul_of_nonneg_right (tri_top ha _) (h1 x)
  refine h2.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, prim_sub hD.cont]
  ring

theorem cellTube_bound {a z D : ℝ} (ha : 0 < a) (hD : Dens f g) (X : Fin n → ℝ) (hDp : 0 ≤ D)
    {i j : ℕ} (hij : i ≤ j) : 0 ≤ cellTube a f X z D i j ∧
      cellTube a f X z D i j ≤ (n:ℝ)^(1/3:ℝ) * (prim f (pt z D j) - prim f (pt z D i)) / a := by
  have h1 (l : ℕ) : 0 ≤ (n:ℝ)^(1/3:ℝ) * (prim f (pt z D (l+1)) - prim f (pt z D l)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hD.mono (by rw [pt_succ]; linarith)))
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (h1 l) (tri_pos' ha _), ?_⟩
  refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (tri_top ha _) (h1 l)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_Ico_sub (fun l => prim f (pt z D l)) hij]
  ring

/-- **One step.** The tube mass of a mesh step and of the histogram on the same interval. The
error is relative to the scaled mass of the step. -/
theorem step_tube (hD : Dens f g) (hn0 : 0 < n) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B)
    {a z D s e ρ r E μ : ℝ} {i j : ℕ} (ha : 0 < a) (hz : 0 ≤ z) (hDp : 0 < D) (hij : i < j)
    (hsi : s ∈ Ico (pt z D i) (pt z D (i+1))) (hej : e ∈ Ico (pt z D j) (pt z D (j+1)))
    (he1 : e ≤ 1) (ks : SharpRisk.IsKnot B s) (ke : SharpRisk.IsKnot B e) (hρ : 0 ≤ ρ)
    (hno : ∀ y ∈ Ioo (s+ρ) e, ¬ SharpRisk.IsKnot B y)
    (hE1 : n*sqErr f X B (pt z D i) e ≤ E) (hE2 : cellCost f X z D i j ≤ E)
    (hr : (n:ℝ)^(1/3:ℝ)*(ρ+D) ≤ r)
    (hμ : ∀ l ≤ j, ∀ y ∈ Icc (pt z D l) (pt z D (l+1)), y ≤ e →
      (n:ℝ)^(2/3:ℝ)*|massErr f X (pt z D l) y| ≤ μ) :
    |cellTube a f X z D i j - histTube a f X B (pt z D i) (pt z D j)| ≤
      (2*μ + 3*√(r*E))/a^2 * ((n:ℝ)^(1/3:ℝ) * (prim f (pt z D j) - prim f (pt z D i))) := by
  obtain ⟨-, hn, h23⟩ := cube_scale n
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  set t := (n:ℝ)^(1/3:ℝ)
  have hpm {k l : ℕ} (h : k ≤ l) : pt z D k ≤ pt z D l := by
    have : (k:ℝ) ≤ l := by exact_mod_cast h
    unfold pt; gcongr
  have hp0 (l : ℕ) : 0 ≤ pt z D l := by unfold pt; positivity
  set K := (2*μ + 3*√(r*E))/a^2
  let G (x : ℝ) : ℝ := tri a (gap X B x / t) * (t * f x)
  have hG (l r : ℝ) : IntervalIntegrable G volume l r := histTube_int ha hD.cont X B l r
  have hF (l r : ℝ) : IntervalIntegrable (fun x => t * f x) volume l r :=
    (hD.cont.const_mul _).intervalIntegrable _ _
  have hs := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) (f := G)
    (a := pt z D) hij.le fun k _ => hG _ _
  let ψ (l : ℕ) : ℝ := tri a (t^2 * (sampleMass X (pt z D i) (pt z D l) -
      (pt z D l - pt z D i) * sampleHeight X (pt z D i) (pt z D j)))
  have cell (l : ℕ) (hl : l ∈ Finset.Ico i j) :
      |t*(prim f (pt z D (l+1)) - prim f (pt z D l)) * ψ l -
        ∫ x in pt z D l..pt z D (l+1), G x| ≤
        K*(t*(prim f (pt z D (l+1)) - prim f (pt z D l))) := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hl
    have h3 : t*(prim f (pt z D (l+1)) - prim f (pt z D l)) =
        ∫ x in pt z D l..pt z D (l+1), t * f x := by
      rw [intervalIntegral.integral_const_mul, prim_sub hD.cont]
    rw [h3, mul_comm _ (ψ l), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hF _ _).const_mul _) (hG _ _),
      ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (hpm (Nat.le_succ l))
      (Filter.Eventually.of_forall fun x hx => ?_) ((hF _ _).const_mul _)
    have hxl : x ∈ Icc (pt z D l) (pt z D (l+1)) := Ioc_subset_Icc_self hx
    have hxj : x ≤ pt z D j := hxl.2.trans (hpm h2)
    have hsi2 := hsi.2
    have hej2 := hej.2
    have hx2 := hxl.2
    rw [pt_succ] at hsi2 hej2 hx2
    have h4 := point_close (μ := μ) hD hX hB ht hn (hp0 i) (hpm h1) hxl.1 hxj (by linarith)
      (by have : (i:ℝ) < j := by exact_mod_cast hij
          unfold pt; gcongr) hsi.1 (by linarith)
      (hsi.2.le.trans (hpm hij)) hej.1 (by linarith) he1 ks ke hρ hno hE1 hE2 hr
      (by rw [h23]; exact hμ i hij.le s ⟨hsi.1, hsi.2.le⟩
            (hsi.2.le.trans ((hpm hij).trans hej.1)))
      (by rw [h23]; exact hμ j le_rfl e ⟨hej.1, hej.2.le⟩ le_rfl)
      (by rw [h23]; exact hμ l h2.le x hxl (hxj.trans hej.1))
    have h5 := (tri_dist ha _ _).trans (div_le_div_of_nonneg_right h4 (sq_nonneg a))
    have h6 : 0 ≤ t * f x := mul_nonneg ht.le (hD.nonneg x)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h6]
    exact mul_le_mul_of_nonneg_right h5 h6
  have e1 : cellTube a f X z D i j - histTube a f X B (pt z D i) (pt z D j) =
      ∑ l ∈ Finset.Ico i j, (t*(prim f (pt z D (l+1)) - prim f (pt z D l)) * ψ l -
        ∫ x in pt z D l..pt z D (l+1), G x) := by
    rw [Finset.sum_sub_distrib, hs]
    unfold cellTube ψ
    rw [h23]
    rfl
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum cell).trans_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_Ico_sub (fun l => prim f (pt z D l)) hij.le]

theorem node_pt (N m J i : ℕ) : node N m J i = pt ((J:ℝ)/N) (1/((N:ℝ)*m)) i := by
  rw [node, pt]; ring

theorem blockTube_pt (a : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J i j : ℕ) :
    blockTube a f X N m J i j = cellTube a f X ((J:ℝ)/N) (1/((N:ℝ)*m)) i j := by
  simp only [blockTube, cellTube, node_pt]

theorem blockCost_pt (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J i j : ℕ) :
    blockCost f X N m J i j = cellCost f X ((J:ℝ)/N) (1/((N:ℝ)*m)) i j := by
  simp only [blockCost, cellCost, node_pt]

/-- **Inner step.** Two hypotheses are added to the statement in the note. The observations are
not negative, since `gap` counts all observations before x. The knot s' is in the block, since E
and μ say nothing about the next block. -/
theorem inner_step : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ a hi μ E s s' : ℝ,
    0 < a → (∀ x, f x ≤ hi) → ∀ {n : ℕ} (_ : 0 < n) (X : Fin n → ℝ) (B : Bins),
      (∀ i, 0 ≤ X i) → FreePartition B →
      ∀ N M k J i j : ℕ, 0 < N → 0 < M → 0 < k → J < N → i < j → j ≤ M*k →
      (n:ℝ)^(1/3:ℝ) ≤ N*M → (N:ℝ)*M ≤ 2*(n:ℝ)^(1/3:ℝ) → (s,s') ∈ B →
      s ∈ Ico (node N (M*k) J i) (node N (M*k) J (i+1)) →
      s' ∈ Ico (node N (M*k) J j) (node N (M*k) J (j+1)) → 0 ≤ E →
      (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2) ≤ E →
      blockCost f X N (M*k) J i j ≤ E → (n:ℝ)^(-(1/3):ℝ) ≤ μ →
      (∀ x ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), x ≤ y →
        y - x ≤ 1/((N:ℝ)*(M*k:ℕ)) → (n:ℝ)^(2/3:ℝ) * |massErr f X x y| ≤ μ) → s' ≤ ((J:ℝ)+1)/N →
      |blockTube a f X N (M*k) J i j -
        histTube a f X B (node N (M*k) J i) (node N (M*k) J j)| ≤
          C * hi / a^2 * (μ + √(E/k)) * (((j:ℝ)-i)/k) := by
  refine ⟨3, by norm_num, ?_⟩
  intro f g hD a hi μ E s s' ha hhi n hn X B hX hB N M k J i j hN hM hk hJ hij hjm hNM _ hsB hsi hsj
    hE hE1 hE2 _ hμ hs'
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm : 0 < M*k := Nat.mul_pos hM hk
  have hm' : (0:ℝ) < (M*k:ℕ) := by exact_mod_cast hm
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hhi0 : 0 ≤ hi := (hD.nonneg 0).trans (hhi 0)
  have hend := block_end_le hJ
  have ks : SharpRisk.IsKnot B s := ⟨_, hsB, Or.inl rfl⟩
  have ks' : SharpRisk.IsKnot B s' := ⟨_, hsB, Or.inr rfl⟩
  have hi1 := node_ge_first N (M*k) J i
  have hμ0 : 0 ≤ μ := le_trans (by positivity) (hμ s ⟨hi1.trans hsi.1, hsi.2.le.trans
    (node_le_last hm (by omega) N J)⟩ s ⟨hi1.trans hsi.1, hsi.2.le.trans
    (node_le_last hm (by omega) N J)⟩ le_rfl (by rw [sub_self]; positivity))
  have hr : (n:ℝ)^(1/3:ℝ)*(0+1/((N:ℝ)*(M*k:ℕ))) ≤ 1/k := by
    rw [zero_add, mul_one_div, div_le_div_iff₀ (by positivity) hk']
    push_cast
    calc _ ≤ (N*M:ℝ)*k := by gcongr
      _ = _ := by ring
  rw [blockTube_pt, node_pt, node_pt]
  rw [blockCost_pt] at hE2
  rw [node_pt, node_pt] at hsi hsj
  have h1 := step_tube (a := a) (ρ := 0) (r := 1/k) (E := E) (μ := μ) hD hn hX hB ha
    (by positivity) (by positivity) hij hsi hsj (hs'.trans hend) ks ks' le_rfl
    (fun y hy hyk => by
      rw [add_zero] at hy
      exact hy.2.not_ge (hyk.sep hB _ hsB hy.1))
    ((mul_le_mul_of_nonneg_left (sqErr_mono hD.cont hB (by positivity)
      (by rw [← node_pt]; exact hi1) (hsi.1.trans (hB.proper _ hsB).2.1.le) hs' hend)
      (Nat.cast_nonneg n)).trans hE1) hE2 hr
    (fun l hl y hy hys => by
      have h2 := hy.2
      rw [pt_succ] at h2
      have h3 : (J:ℝ)/N ≤ pt ((J:ℝ)/N) (1/((N:ℝ)*(M*k:ℕ))) l := by
        rw [← node_pt]; exact node_ge_first N (M*k) J l
      exact hμ _ ⟨h3, hy.1.trans (hys.trans hs')⟩ _ ⟨h3.trans hy.1, hys.trans hs'⟩ hy.1
        (by linarith))
  refine h1.trans ?_
  have hpp : pt ((J:ℝ)/N) (1/((N:ℝ)*(M*k:ℕ))) j - pt ((J:ℝ)/N) (1/((N:ℝ)*(M*k:ℕ))) i =
      ((j:ℝ)-i)*(1/((N:ℝ)*(M*k:ℕ))) := by unfold pt; ring
  have h2 : (n:ℝ)^(1/3:ℝ) * (prim f (pt ((J:ℝ)/N) (1/((N:ℝ)*(M*k:ℕ))) j) -
      prim f (pt ((J:ℝ)/N) (1/((N:ℝ)*(M*k:ℕ))) i)) ≤ hi*(((j:ℝ)-i)/k) := by
    have h3 : (0:ℝ) ≤ ((j:ℝ)-i)*(1/((N:ℝ)*(M*k:ℕ))) :=
      mul_nonneg (by linarith) (by positivity)
    have h4 := intervalIntegral.integral_mono_on (μ := volume)
      (sub_nonneg.mp (hpp ▸ h3)) (hD.cont.intervalIntegrable _ _)
      intervalIntegrable_const fun x _ => hhi x
    rw [← prim_sub hD.cont, intervalIntegral.integral_const, smul_eq_mul, hpp] at h4
    rw [zero_add] at hr
    calc _ ≤ (n:ℝ)^(1/3:ℝ) * (((j:ℝ)-i)*(1/((N:ℝ)*(M*k:ℕ)))*hi) := by gcongr
      _ = hi*(((j:ℝ)-i)*((n:ℝ)^(1/3:ℝ)*(1/((N:ℝ)*(M*k:ℕ))))) := by ring
      _ ≤ hi*(((j:ℝ)-i)*(1/k)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by linarith)) hhi0
      _ = _ := by ring
  have e1 : 1/(k:ℝ)*E = E/k := by ring
  rw [e1]
  have h5 : 0 ≤ √(E/k) := Real.sqrt_nonneg _
  calc (2*μ + 3*√(E/k))/a^2 * _ ≤ (3*(μ + √(E/k)))/a^2 * (hi*(((j:ℝ)-i)/k)) :=
        mul_le_mul (by gcongr; linarith) h2
          (mul_nonneg ht.le (sub_nonneg.mpr (hD.mono (sub_nonneg.mp (hpp ▸
            mul_nonneg (by linarith) (by positivity)))))) (by positivity)
    _ = _ := by ring

end OracleCount.SharpCount
