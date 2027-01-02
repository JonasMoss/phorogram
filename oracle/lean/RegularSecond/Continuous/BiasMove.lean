module
public import RegularSecond.Continuous.BiasFar

/-! # Moving the endpoints of central cells

The cell mean minimizes integrated squared error. Keeping the old mean
as a competitor bounds the change by the integrals on two short strips. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Bias
open LineFormula

variable {f v g : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {h a η b R : ℝ} {j : ℤ}

variable {M : ℕ} {δ D k F : ℝ}

/-- Compare two intervals by their two endpoints. -/
theorem slide (hi : ∀ l r, IntervalIntegrable g volume l r)
    (hc : ∀ l r, |l-r| ≤ δ → |∫ t in l..r, g t| ≤ D)
    {x y x' y' : ℝ} (hx : |x-x'| ≤ δ) (hy : |y-y'| ≤ δ)
    (h : x ≤ y) (h' : x' ≤ y') :
    |(∫ t in Ioc x y, g t) - ∫ t in Ioc x' y', g t| ≤ 2*D := by
  rw [← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le h']
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi x x') (hi x' y')
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi x y') (hi y' y)
  rw [abs_le]
  have u := abs_le.mp (hc _ _ hx)
  have v := abs_le.mp (hc y' y (by rwa [abs_sub_comm]))
  constructor <;> linarith

/-- Both endpoints of each central cell are within δ. -/
def aligned (h a k b : ℝ) (M : ℕ) (δ : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ M → |(a + x*h) - (b + x*k)| ≤ δ

theorem keep_mean (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hh : 0 < h) (hk : 0 < k)
    (h1 : |(a + j*h) - (b + j*k)| ≤ δ) (h2 : |(a + (j+1)*h) - (b + (j+1)*k)| ≤ δ) :
    err f h a j - err f k b j ≤ 2*(F^2*δ) := by
  let c := mass f k b j / k
  have hc0 : 0 ≤ c := div_nonneg (mass_nonneg hf.nonneg _) hk.le
  have hc : c ≤ F := by
    unfold c
    rw [div_le_iff₀ hk,mul_comm,← setIntegral_const_cell (a := b) (j := j) hk]
    exact setIntegral_mono_on hf.integrable.integrableOn (integrableOn_const (volume_cell_ne_top j))
      (measurableSet_cell k b j) (fun x _ => hF x)
  let g (x) := (f x - c)^2
  have hi (x y) : IntervalIntegrable g volume x y := by
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc x y)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact ((hf.sq.restrict _).sub (memLp_const c)).integrable_sq
  have hb (l r : ℝ) (hlr : |l-r| ≤ δ) : |∫ x in l..r, g x| ≤ F^2*δ := by
    have hnorm (x : ℝ) (_ : x ∈ Set.uIoc l r) : ‖g x‖ ≤ F^2 := by
      unfold g
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hf.nonneg x],by linarith [hF x]⟩) _
    rw [abs_sub_comm] at hlr
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hnorm).trans (by gcongr)
  have he := slide hi hb h1 h2 (by linarith) (by linarith)
  have h0 : err f h a j ≤ ∫ x in cell h a j, g x := by
    unfold err avg
    rw [setIntegral_step hh (fun i x => (f x - mass f h a i / h)^2)]
    exact cell_var_le hh (hf.sq.restrict _) c
  have h3 : err f k b j = ∫ x in cell k b j, g x :=
    setIntegral_step hk (fun i x => (f x - mass f k b i / k)^2) _
  rw [h3]
  exact (sub_le_sub h0 le_rfl).trans (abs_le.mp he).2

theorem local_move (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hh : 0 < h) (hk : 0 < k)
    (he : aligned h a k b M δ) :
    |localErr f h a M - localErr f k b M| ≤ 4*M*(F^2*δ) := by
  unfold localErr
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i ∈ mid M, 2*(F^2*δ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
        have h1 := he i (by exact_mod_cast abs_le.mpr ⟨hl,hu.le⟩)
        have h2 := he (i+1) (by exact_mod_cast
          (show |i+1| ≤ (M:ℤ) from abs_le.mpr ⟨by omega,by omega⟩))
        have u := keep_mean hf hF hh hk h1 h2
        rw [abs_sub_comm] at h1 h2
        exact abs_le.mpr ⟨by linarith [keep_mean hf hF hk hh h1 h2],u⟩
    _ = _ := by
      have hM : (mid M).card = M+M := by rw [mid,Int.card_Ico]; omega
      rw [Finset.sum_const,nsmul_eq_mul,hM]
      push_cast; ring


/-- A short interval contains little slope energy. The projected part
is bounded by the global energy divided by the projection width. -/
theorem energy_strip (hv : MemLp v 2 volume) (hh : 0 < h) {x y : ℝ} (hxy : x ≤ y)
    (hd : y-x ≤ δ) :
    (∫ t in Ioc x y, v t^2) ≤ 2*bias v h 0 + 2*δ*((∫ t, v t^2)/h) := by
  let p := avg v h 0
  have hi : Integrable (fun t => (v t - p t)^2) :=
    (hv.sub (memLp_avg hh hv)).integrable_sq
  have hu : 0 ≤ ∫ t, v t^2 := integral_nonneg fun _ => sq_nonneg _
  let A := (∫ t, v t^2)/h
  have hA : 0 ≤ A := by unfold A; positivity
  have hb (t : ℝ) : p t ^ 2 ≤ A := by
    let i := bin h 0 t
    have h1 := mass_sq_le (a := 0) hh hv i
    have h2 : ∫ t in cell h 0 i, v t^2 ≤ ∫ t, v t^2 :=
      setIntegral_le_integral hv.integrable_sq (.of_forall fun _ => sq_nonneg _)
    change (mass v h 0 i/h)^2 ≤ _
    rw [div_pow]
    calc _ ≤ (h*(∫ t, v t^2))/h^2 := by gcongr; exact h1.trans (by gcongr)
      _ = A := by unfold A; field_simp
  have hc := integrableOn_const (C := (2:ℝ)*A) (μ := volume)
    (s := Ioc x y) measure_Ioc_lt_top.ne
  have h1 : (∫ t in Ioc x y, v t^2) ≤ ∫ t in Ioc x y, 2*(v t-p t)^2 + 2*A :=
    integral_mono hv.integrable_sq.integrableOn ((hi.integrableOn.const_mul _).add hc)
      (fun t => by nlinarith [hb t,sq_nonneg (v t - 2*p t)])
  refine h1.trans ?_
  rw [integral_add (hi.integrableOn.const_mul _) hc,integral_const_mul,setIntegral_const,
    Real.volume_real_Ioc_of_le hxy,smul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
    (.of_forall fun _ => sq_nonneg _)) zero_le_two) ?_
  exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2*A)).trans_eq (by unfold A; ring)

theorem remainder_move (hv : MemLp v 2 volume) (hℓ : 0 < η) (hh : 0 < h) (hk : 0 < k)
    (he : aligned h a k b M δ) :
    |remainder v h a M - remainder v k b M| ≤
      2*(2*bias v η 0 + 2*δ*((∫ t, v t^2)/η)) := by
  have hp (l r : ℝ) (hlr : l ≤ r) (hd : r-l ≤ δ) :
      |∫ t in l..r, v t^2| ≤ 2*bias v η 0 + 2*δ*((∫ t, v t^2)/η) := by
    rw [intervalIntegral.integral_of_le hlr,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact energy_strip hv hℓ hlr hd
  have hs (l r : ℝ) (hd : |l-r| ≤ δ) :
      |∫ t in l..r, v t^2| ≤ 2*bias v η 0 + 2*δ*((∫ t, v t^2)/η) := by
    rcases le_total l r with h|h
    · exact hp l r h (by linarith [abs_le.mp hd])
    rw [intervalIntegral.integral_symm,abs_neg]
    exact hp r l h (abs_le.mp hd).2
  have h1 := he (-M) (by simp)
  rw [neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg] at h1
  have h2 := he M (by simp)
  have h3 := slide (fun _ _ => hv.integrable_sq.intervalIntegrable) hs h1 h2
    (by have : 0 ≤ M*h := by positivity
        linarith)
    (by have : 0 ≤ M*k := by positivity
        linarith)
  have h4 := integral_add_compl (show MeasurableSet (central h a M) from measurableSet_Ioc)
    hv.integrable_sq
  have h5 := integral_add_compl (show MeasurableSet (central k b M) from measurableSet_Ioc)
    hv.integrable_sq
  unfold remainder
  unfold central at h4 h5 ⊢
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

end OracleCount.RegularSecond.Continuous.Bias
