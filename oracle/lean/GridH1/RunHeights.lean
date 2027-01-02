module

public import GridH1.Merge
public import GridFine.BlockHeights
public import GridMiddle.Band
public import H1Counts.Split

/-! Height control across arbitrary runs of an exact Sobolev grid fit. -/
open Set MeasureTheory Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle
variable {f g : ℝ → ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins}
  {l x r : ℝ} {s : ℕ → ℕ}

/-- Subtracting the true bin averages contracts the adjacent jump. -/
theorem merge_contraction (fit : GridFit f X G B) (hf : Continuous f)
    (he : (l,x) ∈ B) (hd : (x,r) ∈ B) :
    let d := (prim f r - prim f x)/(r-x) - (prim f x - prim f l)/(x-l)
    |sampleHeight X x r - sampleHeight X l x - d| ≤ |d| := by
  have h₁ : l < x := (fit.1.proper _ he).2.1
  have h₂ : x < r := (fit.1.proper _ hd).2.1
  have h₃ := h₁.trans h₂
  let c := (x-l)*(r-x)/(r-l)
  have hc : 0 < c := div_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (sub_pos.mpr h₃)
  have eq (F : ℝ → ℝ) :
      F l + (x-l)*((F r - F l)/(r-l)) - F x =
        c*((F r-F x)/(r-x) - (F x-F l)/(x-l)) := by
    unfold c
    field_simp
    ring
  have h := fit_merge fit hf he hd
  rw [fittedCDF,sampleHeight,sampleMass_eq _ h₃.le,chordDev,eq,eq] at h
  dsimp only
  rw [sampleHeight,sampleHeight,sampleMass_eq _ h₁.le,sampleMass_eq _ h₂.le]
  generalize (leftCDF X r-leftCDF X x)/(r-x) - (leftCDF X x-leftCDF X l)/(x-l) = z at *
  generalize (prim f r-prim f x)/(r-x) - (prim f x-prim f l)/(x-l) = d at *
  have hp : 0 ≤ c^2*(z*(2*d-z)) := by linarith only [h]
  have hz := nonneg_of_mul_nonneg_right hp (by positivity : 0 < c^2)
  rw [← sq_le_sq]
  linarith

/-- A witness for the average of f on each bin. -/
def RunPoints (f : ℝ → ℝ) (G m : ℕ) (s : ℕ → ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ i < m, u i ∈ Ioo ((s i:ℝ)/G) ((s (i+1):ℝ)/G) ∧
    f (u i) = (prim f ((s (i+1):ℝ)/G)-prim f ((s i:ℝ)/G)) /
      ((s (i+1):ℝ)/G-(s i:ℝ)/G)

theorem run_points (fit : GridFit f X G B) (hf : Continuous f) (seq : GridSeq B G m s) :
    ∃ u, RunPoints f G m s u := by
  have ex (i) (hi : i < m) := exists_hasDerivAt_eq_slope (prim f) f
    (show (s i:ℝ)/G < (s (i+1):ℝ)/G from (fit.1.proper _ (seq.mem i hi)).2.1)
    (prim_cont hf).continuousOn (fun z _ => prim_deriv hf z)
  choose! u hu using ex
  exact ⟨u,hu⟩

variable {u : ℕ → ℝ} {i j k t : ℕ}

theorem RunPoints.ordered (p : RunPoints f G m s u) (seq : GridSeq B G m s)
    (hij : i ≤ j) (hj : j < m) : u i ≤ u j := by
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  exact (p i (by omega)).1.2.le.trans ((div_le_div_of_nonneg_right
    (by exact_mod_cast seq.le_of_le (show i+1 ≤ j from h) hj.le) (Nat.cast_nonneg G)).trans
    (p j hj).1.1.le)

/-- The residual height has variation at most that of the target. -/
theorem RunPoints.residual (p : RunPoints f G m s u) (seq : GridSeq B G m s)
    (fit : GridFit f X G B) (hf : Dens f g) (hij : i ≤ j) (hj : j < m) :
    |seqHeight X G s j - seqHeight X G s i - (f (u j) - f (u i))| ≤
      ∫ z in u i..u j, |g z| := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h := merge_contraction fit hf.cont (seq.mem j (by omega)) (seq.mem (j+1) hj)
    dsimp only at h
    rw [← (p _ hj).2,← (p j (by omega)).2] at h
    have step : |seqHeight X G s (j+1) - seqHeight X G s j - (f (u (j+1)) - f (u j))| ≤
        ∫ z in u j..u (j+1), |g z| := by
      refine h.trans ?_
      rw [hf.ftc]
      exact intervalIntegral.abs_integral_le_integral_abs (p.ordered seq (by omega) hj)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.int (u i) (u j)).abs (hf.int (u j) (u (j+1))).abs]
    exact le_trans (le_of_eq (congrArg abs (by ring)))
      ((abs_add_le _ _).trans (add_le_add (ih (by omega)) step))

private theorem variation_part (hf : Dens f g) {a b : ℝ} (hab : a ≤ b) :
    |f b - f a| ≤ ∫ z in a..b, |g z| := by
  rw [hf.ftc]
  exact intervalIntegral.abs_integral_le_integral_abs hab

/-- The excess over the endpoint jump is bounded by the variation lost
to reversals of the target between the two outer mean-value points. -/
theorem RunPoints.oscillation (p : RunPoints f G m s u) (seq : GridSeq B G m s)
    (fit : GridFit f X G B) (hf : Dens f g)
    (hik : i ≤ k) (hkt : k ≤ t) (htj : t ≤ j) (hj : j < m) :
    |seqHeight X G s t - seqHeight X G s k| ≤
      |seqHeight X G s j - seqHeight X G s i| +
        ((∫ z in u i..u j, |g z|) - |f (u j) - f (u i)|) := by
  have hk := (hkt.trans htj).trans_lt hj
  have ht := htj.trans_lt hj
  have a := abs_le.mp (p.residual seq fit hf hik hk)
  have b := abs_le.mp (p.residual seq fit hf hkt ht)
  have c := abs_le.mp (p.residual seq fit hf htj hj)
  have d := abs_le.mp (variation_part hf (p.ordered seq hik hk))
  have e := abs_le.mp (variation_part hf (p.ordered seq hkt ht))
  have h := abs_le.mp (variation_part hf (p.ordered seq htj hj))
  have w := abs_le.mp (le_refl |seqHeight X G s j - seqHeight X G s i|)
  have q := abs_nonneg (seqHeight X G s j - seqHeight X G s i)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.int (u i) (u k)).abs (hf.int (u k) (u j)).abs,
    ← intervalIntegral.integral_add_adjacent_intervals
    (hf.int (u k) (u t)).abs (hf.int (u t) (u j)).abs]
  rcases le_total (f (u i)) (f (u j)) with h₁|h₁
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    apply abs_le.mpr
    constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    apply abs_le.mpr
    constructor <;> linarith

/-- Any two fitted heights differ by at most twice the target variation. -/
theorem RunPoints.span (p : RunPoints f G m s u) (seq : GridSeq B G m s)
    (fit : GridFit f X G B) (hf : Dens f g) (hij : i ≤ j) (hj : j < m) :
    |seqHeight X G s j - seqHeight X G s i| ≤ 2*(∫ z in u i..u j, |g z|) := by
  have a := abs_le.mp (p.residual seq fit hf hij hj)
  have b := abs_le.mp (variation_part hf (p.ordered seq hij hj))
  apply abs_le.mpr
  constructor <;> linarith

/-- Rational bands at the two ends control every intervening height,
even when the derivative changes sign in the run. -/
theorem RunPoints.band_run (p : RunPoints f G m s u) (seq : GridSeq B G m s)
    (fit : GridFit f X G B) (hf : Dens f g) (hn : 0 < n) (hg : 0 < G)
    (hij : i ≤ j) (hj : j < m) {R v : ℝ}
    (bi : band ((n:ℝ)/G) R v (binHeight X G s i))
    (bj : band ((n:ℝ)/G) R v (binHeight X G s j))
    (gap : 2*(∫ z in u i..u j, |g z|)+v < 1/(((n:ℝ)/G)*R^2)/4) :
    |seqHeight X G s j - seqHeight X G s i| ≤ v ∧
    ∀ k t, i ≤ k → k ≤ t → t ≤ j →
      |seqHeight X G s t - seqHeight X G s k| ≤
        v + ((∫ z in u i..u j, |g z|) - |f (u j) - f (u i)|) := by
  let ν := (n:ℝ)/G
  have hv : 0 < ν := by unfold ν; positivity
  obtain ⟨r,a,hr,_,hr',ha⟩ := bi
  obtain ⟨d,b,hd,_,hd',hb⟩ := bj
  rw [bin_density hn hg seq X i (by omega)] at ha
  rw [bin_density hn hg seq X j hj] at hb
  have h := p.span seq fit hf hij hj
  have eq : (a:ℝ)/(ν*r) = (b:ℝ)/(ν*d) := by
    by_cases hh : a*d = b*r
    · rw [div_eq_div_iff (by positivity) (by positivity)]
      have e : (a:ℝ)*d = b*r := by exact_mod_cast hh
      linarith only [congrArg (fun x : ℝ => ν*x) e]
    have hgap := center_gap hv (by norm_num : (0:ℝ) < 1) hr hd hr' hd' hh
    rw [mul_one] at hgap
    apply False.elim
    apply (gap.trans_le hgap).not_ge
    unfold ν
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
      (abs_le.mp hb).2,(abs_le.mp h).1,(abs_le.mp h).2]
  unfold ν at eq
  have endgap : |seqHeight X G s j - seqHeight X G s i| ≤ v := by
    apply abs_le.mpr
    constructor <;> linarith only [eq,(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hb).1,(abs_le.mp hb).2]
  exact ⟨endgap,fun _ _ h₁ h₂ h₃ => (p.oscillation seq fit hf h₁ h₂ h₃ hj).trans
    (by gcongr)⟩

end OracleCount.GridH1
