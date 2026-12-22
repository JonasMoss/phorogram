module

public import GridCounts.CellAtom

/-! Cells next to a grid point, to the right or to the left, and bounds from
both sides on the probability of a count in such a cell. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem poisson_atom_lower (K : ℝ) (hK : 0 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ≥0, 1 ≤ (r:ℝ) → ∀ k : ℕ,
    |(k:ℝ)-r| ≤ K*√(r:ℝ) → c/√(r:ℝ) ≤ (poissonMeasure r).real {k} := by
  obtain ⟨C,hC,h⟩ := poisson_atom_bounds
  have hC0 : 0 < C := by linarith
  have hs1 : 1 ≤ √(1+K) := one_le_sqrt.mpr (by linarith)
  refine ⟨exp (-K^2)/(C*√(1+K)),by positivity,fun r hr k hk => ?_⟩
  have hr0 : (0:ℝ) < r := by linarith
  have hsr : 1 ≤ √(r:ℝ) := one_le_sqrt.mpr hr
  have hsq := sq_sqrt hr0.le
  have hdev : ((k:ℝ)-r)^2 ≤ K^2*r := by
    have := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rwa [sq_abs,mul_pow,hsq] at this
  rcases Nat.eq_zero_or_pos k with rfl|hk0
  · rw [poissonMeasure_real_singleton]
    simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    have h1 : (r:ℝ) ≤ K^2 := by
      rw [Nat.cast_zero,zero_sub,neg_sq] at hdev
      nlinarith
    calc _ ≤ exp (-K^2) := by
          rw [div_div]
          exact div_le_self (exp_pos _).le (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hC hs1) hsr)
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  · have hk' : (0:ℝ) < k := by exact_mod_cast hk0
    have h1 := (h k hk0).1
    have hexp : exp (-K^2)*(exp (-(k:ℝ))*(k:ℝ)^k) ≤ exp (-(r:ℝ))*(r:ℝ)^k := by
      have h2 : log ((k:ℝ)/r) ≤ (k:ℝ)/r-1 := log_le_sub_one_of_pos (by positivity)
      rw [log_div hk'.ne' hr0.ne'] at h2
      have h3 : (k:ℝ)*(log k - log r) ≤ k*(k/r-1) := mul_le_mul_of_nonneg_left h2 hk'.le
      have h4 : (k:ℝ)*(k/r-1)-k+r ≤ K^2 := by
        have : (k:ℝ)*(k/r-1)-k+r = ((k:ℝ)-r)^2/r := by field_simp; ring
        rw [this,div_le_iff₀ hr0]; exact hdev
      have e1 : (k:ℝ)^k = exp (k*log k) := by rw [mul_comm,exp_mul,exp_log hk',rpow_natCast]
      have e2 : (r:ℝ)^k = exp (k*log r) := by rw [mul_comm,exp_mul,exp_log hr0,rpow_natCast]
      rw [e1,e2,← exp_add,← exp_add,← exp_add]
      apply exp_le_exp.mpr
      linarith
    have h5 : exp (-K^2)*(poissonMeasure (k:ℝ≥0)).real {k} ≤ (poissonMeasure r).real {k} := by
      rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,NNReal.coe_natCast,← mul_div_assoc]
      exact div_le_div_of_nonneg_right hexp (by positivity)
    refine le_trans ?_ h5
    rw [div_div,div_le_iff₀ (by positivity)]
    have h6 : √(k:ℝ) ≤ √(1+K)*√(r:ℝ) := by
      rw [← sqrt_mul (by linarith)]
      apply sqrt_le_sqrt
      have h7 : √(r:ℝ) ≤ r := by nlinarith
      have h8 := (abs_le.mp hk).2
      nlinarith
    have h9 := measureReal_nonneg (μ := poissonMeasure (k:ℝ≥0)) (s := {k})
    have h10 : 1 ≤ C*(√(1+K)*√(r:ℝ))*(poissonMeasure (k:ℝ≥0)).real {k} := by
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hC0.le) h9)
    calc exp (-K^2) = exp (-K^2)*1 := (mul_one _).symm
      _ ≤ exp (-K^2)*(C*(√(1+K)*√(r:ℝ))*(poissonMeasure (k:ℝ≥0)).real {k}) :=
        mul_le_mul_of_nonneg_left h10 (exp_pos _).le
      _ = _ := by ring

/-- The expected count between two grid points. -/
def gridRate (n G a b : ℕ) : ℝ := (n:ℝ)*(cdf ((b:ℝ)/G) - cdf ((a:ℝ)/G))

theorem gridRate_add (n G a b c : ℕ) : gridRate n G a b + gridRate n G b c = gridRate n G a c := by
  unfold gridRate; ring

theorem gridRate_bounds {n G a b : ℕ} (hG : 0 < G) (hab : a ≤ b) (hb : b ≤ G) :
    (n:ℝ)/G*((b:ℝ)-a)/2 ≤ gridRate n G a b ∧ gridRate n G a b ≤ 3/2*((n:ℝ)/G*((b:ℝ)-a)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  constructor
  · have h := mul_le_mul_of_nonneg_left (gridCell_intensity hG hab) (Nat.cast_nonneg (α := ℝ) n)
    refine le_trans (le_of_eq ?_) h
    field_simp
  · have h1 : (b:ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hb)
    have h2 : (a:ℝ)/G ≤ (b:ℝ)/G := div_le_div_of_nonneg_right (by exact_mod_cast hab) hG'.le
    have h3 : cdf ((b:ℝ)/G) - cdf ((a:ℝ)/G) ≤ 3/2*((b:ℝ)/G-(a:ℝ)/G) := by
      unfold cdf; nlinarith [show 0 ≤ (a:ℝ)/G by positivity]
    have h := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
    refine h.trans (le_of_eq ?_)
    ring

theorem gridRate_quadratic {n G a b c : ℕ} (hG : 0 < G) :
    ((b:ℝ)-a)*gridRate n G b c - ((c:ℝ)-b)*gridRate n G a b =
      (n:ℝ)/G^2*((b:ℝ)-a)*((c:ℝ)-b)*((c:ℝ)-a)/2 := by
  have hG' : (G:ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  unfold gridRate cdf
  field_simp
  ring

theorem gridCell_law {n G a b : ℕ} (hG : 0 < G) (hab : a ≤ b) (hb : b ≤ G) :
    ∃ r : ℝ≥0, (r:ℝ) = gridRate n G a b ∧ ∀ k : ℕ,
      (poissonSample uniformTime n).real {w | countIn (gridCell G a b) w = k} =
        (poissonMeasure r).real {k} := by
  have hd0 : 0 ≤ cdf ((b:ℝ)/G) - cdf ((a:ℝ)/G) := sub_nonneg.mpr (cdf_grid_mono G hab)
  refine ⟨(n:ℝ≥0)*(ENNReal.ofReal (cdf ((b:ℝ)/G) - cdf ((a:ℝ)/G))).toNNReal,?_,fun k => ?_⟩
  · rw [NNReal.coe_mul,NNReal.coe_natCast]
    unfold gridRate
    congr 1
    exact Real.coe_toNNReal _ hd0
  · have e : {w | countIn (gridCell G a b) w = k} = countIn (gridCell G a b) ⁻¹' {k} := rfl
    rw [measureReal_def,e,← Measure.map_apply (measurable_countIn (measurableSet_gridCell G a b))
      (measurableSet_singleton k),countIn_law uniformTime n (measurableSet_gridCell G a b),
      gridCell_mass hG hb]
    rfl

/-- The cells y,…,y'-1 counted from the grid point o, to the right or to the left. -/
def stepCell (G : ℕ) (dir : Bool) (o y y' : ℕ) : Set ℝ :=
  if dir then gridCell G (o+y) (o+y') else gridCell G (o-y') (o-y)

def stepRate (n G : ℕ) (dir : Bool) (o y y' : ℕ) : ℝ :=
  if dir then gridRate n G (o+y) (o+y') else gridRate n G (o-y') (o-y)

/-- The first z cells from o in direction dir stay inside the grid. -/
def Fits (G : ℕ) (dir : Bool) (o z : ℕ) : Prop := if dir then o+z ≤ G else z ≤ o ∧ o ≤ G

variable {n G o y y' y'' z : ℕ} {dir : Bool}

theorem measurableSet_stepCell (G : ℕ) (dir : Bool) (o y y' : ℕ) : MeasurableSet (stepCell G dir o y y') := by
  unfold stepCell; split <;> exact measurableSet_gridCell _ _ _

theorem gridCell_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (w : Batch) :
    countIn (gridCell G a c) w = countIn (gridCell G a b) w + countIn (gridCell G b c) w := by
  have h1 := cdf_grid_mono G hab
  have h2 := cdf_grid_mono G hbc
  unfold countIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold gridCell
  simp only [mem_Ico]
  split_ifs <;> grind

theorem gridCell_subset {a b c d : ℕ} (hac : a ≤ c) (hdb : d ≤ b) : gridCell G c d ⊆ gridCell G a b :=
  Ico_subset_Ico (cdf_grid_mono G hac) (cdf_grid_mono G hdb)

theorem gridCell_disjoint {a b c d : ℕ} (hbc : b ≤ c) : Disjoint (gridCell G a b) (gridCell G c d) :=
  disjoint_left.mpr fun _ hx hx' => (hx.2.trans_le (cdf_grid_mono G hbc)).not_ge hx'.1

theorem stepCell_split (h1 : y ≤ y') (h2 : y' ≤ y'') (w : Batch) :
    countIn (stepCell G dir o y y'') w = countIn (stepCell G dir o y y') w + countIn (stepCell G dir o y' y'') w := by
  cases dir
  · change countIn (gridCell G (o-y'') (o-y)) w = countIn (gridCell G (o-y') (o-y)) w +
      countIn (gridCell G (o-y'') (o-y')) w
    rw [gridCell_split (b := o-y') (by omega) (by omega),add_comm]
  · exact gridCell_split (by omega) (by omega) w

theorem stepCell_subset {t t' : ℕ} (h1 : y ≤ t) (h2 : t' ≤ y') : stepCell G dir o t t' ⊆ stepCell G dir o y y' := by
  cases dir
  · exact gridCell_subset (by omega) (by omega)
  · exact gridCell_subset (by omega) (by omega)

theorem stepCell_disjoint (h : y' ≤ y'') : Disjoint (stepCell G dir o y y') (stepCell G dir o y'' z) := by
  cases dir
  · exact (gridCell_disjoint (by omega)).symm
  · exact gridCell_disjoint (by omega)

theorem stepRate_add (n G : ℕ) (dir : Bool) (o y y' y'' : ℕ) :
    stepRate n G dir o y y' + stepRate n G dir o y' y'' = stepRate n G dir o y y'' := by
  cases dir
  · change gridRate _ _ _ _ + gridRate _ _ _ _ = gridRate _ _ _ _
    rw [add_comm,gridRate_add]
  · exact gridRate_add _ _ _ _ _

theorem stepRate_bounds (hG : 0 < G) (h1 : y ≤ y') (h2 : y' ≤ z) (hf : Fits G dir o z) :
    (n:ℝ)/G*((y':ℝ)-y)/2 ≤ stepRate n G dir o y y' ∧
      stepRate n G dir o y y' ≤ 3/2*((n:ℝ)/G*((y':ℝ)-y)) := by
  cases dir
  · obtain ⟨h3,h4⟩ := hf
    have h := gridRate_bounds (n := n) hG (show o-y' ≤ o-y by omega) (by omega)
    rw [Nat.cast_sub (by omega : y ≤ o),Nat.cast_sub (by omega : y' ≤ o)] at h
    rwa [show (o:ℝ)-y-(o-y') = y'-y by ring] at h
  · have h3 : o+z ≤ G := hf
    have h := gridRate_bounds (n := n) hG (show o+y ≤ o+y' by omega) (by omega)
    push_cast at h
    rwa [show (o:ℝ)+y'-(o+y) = y'-y by ring] at h

theorem stepCell_law (hG : 0 < G) (h1 : y ≤ y') (h2 : y' ≤ z) (hf : Fits G dir o z) :
    ∃ r : ℝ≥0, (r:ℝ) = stepRate n G dir o y y' ∧ ∀ k : ℕ,
      (poissonSample uniformTime n).real {w | countIn (stepCell G dir o y y') w = k} =
        (poissonMeasure r).real {k} := by
  cases dir
  · obtain ⟨h3,h4⟩ := hf
    exact gridCell_law hG (by omega) (by omega)
  · have h3 : o+z ≤ G := hf
    exact gridCell_law hG (by omega) (by omega)

theorem stepCell_atom : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n G : ℕ) (dir : Bool) (o y y' z : ℕ), 0 < n → 0 < G → y < y' →
    y' ≤ z → Fits G dir o z → ∀ k : ℕ,
    (poissonSample uniformTime n).real {w | countIn (stepCell G dir o y y') w = k} ≤
      C/(√((n:ℝ)/G)*√((y':ℝ)-y)) := by
  obtain ⟨C,hC,h⟩ := gridCell_atom
  refine ⟨C,hC,fun n G dir o y y' z hn hG h1 h2 hf k => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hy : (0:ℝ) < (y':ℝ)-y := sub_pos.mpr (by exact_mod_cast h1)
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  cases dir
  · obtain ⟨h3,h4⟩ := hf
    have h := h n G (o-y') (o-y) hn hG (by omega) (by omega) k
    rwa [Nat.cast_sub (by omega : y ≤ o),Nat.cast_sub (by omega : y' ≤ o),
      show (o:ℝ)-y-(o-y') = y'-y by ring] at h
  · have h3 : o+z ≤ G := hf
    have h := h n G (o+y) (o+y') hn hG (by omega) (by omega) k
    push_cast at h
    rwa [show (o:ℝ)+y'-(o+y) = y'-y by ring] at h

end OracleCount
