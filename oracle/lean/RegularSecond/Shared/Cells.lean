module

public import RegularSecond.Goals

/-! # Step functions on a grid

Integrals over ℝ split into bins. Bin averages are orthogonal projections. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {h a : ℝ} {f g : ℝ → ℝ} {G : ℤ → ℝ} {j : ℤ}

theorem measurableSet_cell (h a : ℝ) (j : ℤ) : MeasurableSet (cell h a j) := measurableSet_Ioc

theorem volume_cell (hh : 0 < h) (j : ℤ) : volume.real (cell h a j) = h := by
  rw [cell, Real.volume_real_Ioc_of_le (by nlinarith)]
  ring

theorem volume_cell_ne_top (j : ℤ) : volume (cell h a j) ≠ ⊤ := measure_Ioc_lt_top.ne

theorem cell_disjoint (hh : 0 < h) : Pairwise (Function.onFun Disjoint (cell h a)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => hij ?_
  rw [← (bin_eq_iff hh).mpr hi, ← (bin_eq_iff hh).mpr hj]

theorem iUnion_cell (hh : 0 < h) : ⋃ j, cell h a j = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨bin h a x, (bin_eq_iff hh).mp rfl⟩

theorem hasSum_cells (hh : 0 < h) (hg : Integrable g) :
    HasSum (fun j => ∫ x in cell h a j, g x) (∫ x, g x) := by
  have := hasSum_integral_iUnion (measurableSet_cell h a) (cell_disjoint hh) (f := g)
    (μ := volume) hg.integrableOn
  rwa [iUnion_cell hh, setIntegral_univ] at this

theorem integrable_of_cells (hh : 0 < h) (h1 : ∀ j, IntegrableOn g (cell h a j))
    (h2 : Summable fun j => ∫ x in cell h a j, ‖g x‖) : Integrable g := by
  rw [← integrableOn_univ, ← iUnion_cell (h := h) (a := a) hh]
  exact integrableOn_iUnion_of_summable_integral_norm h1 h2

theorem setIntegral_step (hh : 0 < h) (u : ℤ → ℝ → ℝ) (j : ℤ) :
    ∫ x in cell h a j, u (bin h a x) x = ∫ x in cell h a j, u j x :=
  setIntegral_congr_fun (measurableSet_cell h a j) fun x hx => by
    simp only [(bin_eq_iff hh).mpr hx]

theorem integrableOn_step (hh : 0 < h) {u : ℤ → ℝ → ℝ} (hu : IntegrableOn (u j) (cell h a j)) :
    IntegrableOn (fun x => u (bin h a x) x) (cell h a j) :=
  hu.congr_fun (fun x hx => by simp only [(bin_eq_iff hh).mpr hx]) (measurableSet_cell h a j)

theorem measurable_step (h a : ℝ) (G : ℤ → ℝ) : Measurable fun x => G (bin h a x) :=
  (measurable_of_countable G).comp (measurable_bin h a)

theorem setIntegral_const_cell (hh : 0 < h) (c : ℝ) (j : ℤ) : ∫ _ in cell h a j, c = h * c := by
  rw [setIntegral_const, volume_cell hh, smul_eq_mul]

/-- A step function is integrable when its values are summable. -/
theorem integrable_step (hh : 0 < h) (hG : Summable fun j => |G j|) :
    Integrable fun x => G (bin h a x) := by
  refine integrable_of_cells hh (fun j => integrableOn_step hh (u := fun j _ => G j)
    (integrableOn_const (volume_cell_ne_top j))) ?_
  simp_rw [setIntegral_step hh (fun j _ => ‖G j‖), setIntegral_const_cell hh, Real.norm_eq_abs]
  exact hG.mul_left h

theorem hasSum_step (hh : 0 < h) (hG : Integrable fun x => G (bin h a x)) :
    HasSum (fun j => h * G j) (∫ x, G (bin h a x)) := by
  have := hasSum_cells (a := a) hh hG
  simpa only [setIntegral_step hh (fun j _ => G j), setIntegral_const_cell hh] using this

theorem hasSum_mass (hh : 0 < h) (hf : Integrable f) : HasSum (mass f h a) (∫ x, f x) :=
  hasSum_cells hh hf

theorem mass_nonneg (hf : ∀ x, 0 ≤ f x) (j : ℤ) : 0 ≤ mass f h a j :=
  setIntegral_nonneg (measurableSet_cell h a j) fun x _ => hf x

theorem mass_sq_le (hh : 0 < h) (hf : MemLp f 2 volume) (j : ℤ) :
    mass f h a j ^ 2 ≤ h * ∫ x in cell h a j, f x ^ 2 := by
  have hc := hf.restrict (cell h a j)
  have : IsFiniteMeasure (volume.restrict (cell h a j)) :=
    ⟨by simpa using (volume_cell_ne_top j).lt_top⟩
  have i1 : Integrable f (volume.restrict (cell h a j)) := hc.integrable one_le_two
  set c := mass f h a j / h
  have h0 : 0 ≤ ∫ x in cell h a j, (f x - c) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ x in cell h a j, (f x - c) ^ 2 =
      (∫ x in cell h a j, f x ^ 2) - 2 * c * mass f h a j + h * c ^ 2 := by
    calc _ = ∫ x in cell h a j, (f x ^ 2 - 2 * c * f x + c ^ 2) := by congr 1; ext; ring
      _ = _ := by
        have i2 : Integrable (fun x => f x ^ 2 - 2 * c * f x) (volume.restrict (cell h a j)) :=
          hc.integrable_sq.sub (i1.const_mul _)
        rw [integral_add i2 (integrable_const _), integral_sub hc.integrable_sq (i1.const_mul _),
          integral_const_mul, setIntegral_const_cell hh]
        rfl
  rw [e] at h0
  have h1 : (∫ x in cell h a j, f x ^ 2) - 2 * c * mass f h a j + h * c ^ 2 =
      (∫ x in cell h a j, f x ^ 2) - mass f h a j ^ 2 / h := by simp only [c]; field_simp; ring
  rw [h1, sub_nonneg, div_le_iff₀ hh] at h0
  linarith

theorem summable_mass_sq (hh : 0 < h) (hf : MemLp f 2 volume) :
    Summable fun j => mass f h a j ^ 2 :=
  .of_nonneg_of_le (fun _ => sq_nonneg _) (mass_sq_le hh hf)
    ((hasSum_cells hh hf.integrable_sq).summable.mul_left h)

theorem memLp_step (hh : 0 < h) (hG : Summable fun j => G j ^ 2) :
    MemLp (fun x => G (bin h a x)) 2 volume := by
  rw [memLp_two_iff_integrable_sq (measurable_step h a G).aestronglyMeasurable]
  exact integrable_step hh (G := fun j => G j ^ 2) (by simpa [abs_of_nonneg, sq_nonneg] using hG)

theorem memLp_avg (hh : 0 < h) (hf : MemLp f 2 volume) : MemLp (avg f h a) 2 volume :=
  memLp_step hh (G := fun j => mass f h a j / h) (by
    simpa only [div_pow] using (summable_mass_sq hh hf).div_const (h ^ 2))

theorem integral_avg_sq (hh : 0 < h) (hf : MemLp f 2 volume) :
    h * ∫ x, avg f h a x ^ 2 = ∑' j, mass f h a j ^ 2 := by
  have := hasSum_step (a := a) hh (G := fun j => (mass f h a j / h) ^ 2)
    (memLp_avg (a := a) hh hf).integrable_sq
  have h2 : ∫ x, avg f h a x ^ 2 = ∑' j, h * (mass f h a j / h) ^ 2 := this.tsum_eq.symm
  rw [h2, ← tsum_mul_left]
  congr 1; ext j; field_simp

theorem integrable_avg (hh : 0 < h) (hf : Integrable f) : Integrable (avg f h a) := by
  refine integrable_step hh (G := fun j => mass f h a j / h) ?_
  refine .of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
    ((hasSum_cells (a := a) hh hf.norm).summable.div_const h)
  rw [abs_div, abs_of_pos hh]
  gcongr
  exact abs_integral_le_integral_abs

theorem integral_avg (hh : 0 < h) (hf : Integrable f) : ∫ x, avg f h a x = ∫ x, f x := by
  have h1 := hasSum_step (a := a) hh (G := fun j => mass f h a j / h) (integrable_avg hh hf)
  have h2 := hasSum_mass (a := a) hh hf
  refine h1.unique ?_
  convert h2 using 1
  ext j; field_simp

/-- Step functions are orthogonal to the error of the bin averages. -/
theorem step_orth (hh : 0 < h) (hG : MemLp (fun x => G (bin h a x)) 2 volume)
    (hf : MemLp f 2 volume) : ∫ x, G (bin h a x) * (f x - avg f h a x) = 0 := by
  have hi : Integrable fun x => G (bin h a x) * (f x - avg f h a x) :=
    hG.integrable_mul (hf.sub (memLp_avg (a := a) hh hf))
  refine (hasSum_cells (a := a) hh hi).unique ?_
  convert hasSum_zero using 1
  ext j
  have hc := (hf.restrict (cell h a j))
  have : IsFiniteMeasure (volume.restrict (cell h a j)) :=
    ⟨by simpa using (volume_cell_ne_top j).lt_top⟩
  have i1 : Integrable f (volume.restrict (cell h a j)) := hc.integrable one_le_two
  simp only [avg]
  rw [setIntegral_step hh (fun j x => G j * (f x - mass f h a j / h)), integral_const_mul,
    integral_sub i1 (integrable_const _), setIntegral_const_cell hh]
  change G j * (mass f h a j - _) = 0
  field_simp
  ring

/-- **Pythagoras** for a step function. -/
theorem step_pythagoras (hh : 0 < h) (hG : MemLp (fun x => G (bin h a x)) 2 volume)
    (hf : MemLp f 2 volume) : ∫ x, (G (bin h a x) - f x) ^ 2 =
      (∫ x, (f x - avg f h a x) ^ 2) + ∫ x, (G (bin h a x) - avg f h a x) ^ 2 := by
  have ha := memLp_avg (a := a) hh hf
  have h0 := step_orth (a := a) hh (G := fun j => G j - mass f h a j / h) (hG.sub ha) hf
  have i1 : Integrable fun x => (f x - avg f h a x) ^ 2 := (hf.sub ha).integrable_sq
  have i2 : Integrable fun x => (G (bin h a x) - avg f h a x) ^ 2 := (hG.sub ha).integrable_sq
  have i3 : Integrable fun x =>
      (G (bin h a x) - mass f h a (bin h a x) / h) * (f x - avg f h a x) :=
    (hG.sub ha).integrable_mul (hf.sub ha)
  have i4 := i1.add i2
  simp only [Pi.add_def] at i4
  calc _ = ∫ x, ((f x - avg f h a x) ^ 2 + (G (bin h a x) - avg f h a x) ^ 2 -
        2 * ((G (bin h a x) - mass f h a (bin h a x) / h) * (f x - avg f h a x))) := by
        congr 1; ext x; simp only [avg]; ring
    _ = _ := by
        rw [integral_sub i4 (i3.const_mul 2), integral_const_mul, h0, integral_add i1 i2]
        ring

theorem integral_avg_sq_le (hh : 0 < h) (hf : MemLp f 2 volume) :
    ∫ x, avg f h a x ^ 2 ≤ ∫ x, f x ^ 2 := by
  have := step_pythagoras (a := a) hh (G := fun _ => 0) MemLp.zero hf
  simp only [zero_sub, neg_sq] at this
  have h2 : 0 ≤ ∫ x, (f x - avg f h a x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith

end OracleCount.RegularSecond
