module

public import RegularSecond.Shared.Reduce
public import RegularSecond.Select.Shift

/-! # The bias of a grid on the line, uniformly in the origin

With A = ∫f'² the bias is Ah²/12 up to a small multiple of h², whatever the origin. The error is
controlled by the bias of f' for the same grid. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

variable {f f' u v : ℝ → ℝ} {h a : ℝ} {j : ℤ}

theorem two_mul_abs_le {η : ℝ} (hη : 0 < η) (p q : ℝ) :
    2 * |p * q| ≤ η * p ^ 2 + 1 / η * q ^ 2 := by
  rw [abs_mul, ← sq_abs p, ← sq_abs q]
  generalize |p| = p, |q| = q
  have h2 : 0 ≤ (η * p - q) ^ 2 / η := by positivity
  have h3 : (η * p - q) ^ 2 / η = η * p ^ 2 - 2 * (p * q) + 1 / η * q ^ 2 := by
    field_simp; ring
  linarith

/-- f is a primitive of f' on every bin. -/
def CellFtc (f f' : ℝ → ℝ) (h a : ℝ) : Prop :=
  ∀ j, ∀ x ∈ cell h a j, ∀ y ∈ cell h a j, f y - f x = ∫ t in x..y, f' t

theorem finite_cell (h a : ℝ) (j : ℤ) : IsFiniteMeasure (volume.restrict (cell h a j)) :=
  ⟨by simpa using (volume_cell_ne_top j).lt_top⟩

/-- The mean of a cell is the best constant. -/
theorem cell_var_le (hh : 0 < h) (hu : MemLp u 2 (volume.restrict (cell h a j))) (c : ℝ) :
    ∫ x in cell h a j, (u x - (∫ y in cell h a j, u y) / h) ^ 2 ≤
      ∫ x in cell h a j, (u x - c) ^ 2 := by
  have := finite_cell h a j
  have i1 := hu.integrable one_le_two
  have i2 := hu.integrable_sq
  set m := ∫ y in cell h a j, u y
  have key (t : ℝ) : ∫ x in cell h a j, (u x - t) ^ 2 =
      (∫ x in cell h a j, u x ^ 2) - 2 * t * m + h * t ^ 2 := by
    calc _ = ∫ x in cell h a j, (u x ^ 2 - 2 * t * u x + t ^ 2) := by congr 1; ext; ring
      _ = _ := by
        have i3 := i2.sub (i1.const_mul (2 * t))
        simp only [Pi.sub_def] at i3
        rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
          integral_const_mul, setIntegral_const_cell hh]
  rw [key, key]
  have : (h * c - m) ^ 2 / h = h * c ^ 2 - 2 * c * m + m ^ 2 / h := by field_simp; ring
  have h0 : 0 ≤ (h * c - m) ^ 2 / h := by positivity
  have e : 2 * (m / h) * m - h * (m / h) ^ 2 = m ^ 2 / h := by field_simp; ring
  linarith

/-- Poincaré on one bin. -/
theorem cell_poincare (hh : 0 < h) (hu : MemLp u 2 (volume.restrict (cell h a j)))
    (hv : MemLp v 2 (volume.restrict (cell h a j)))
    (hd : ∀ x ∈ cell h a j, ∀ y ∈ cell h a j, u y - u x = ∫ t in x..y, v t) :
    ∫ x in cell h a j, (u x - (∫ y in cell h a j, u y) / h) ^ 2 ≤
      h ^ 2 * ∫ x in cell h a j, v x ^ 2 := by
  have := finite_cell h a j
  set r := a + (j + 1) * h with hr
  have hrm : r ∈ cell h a j := ⟨by rw [hr]; nlinarith, le_rfl⟩
  set B := ∫ x in cell h a j, v x ^ 2
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  refine (cell_var_le hh hu (u r)).trans ?_
  have h1 : ∀ x ∈ cell h a j, (u x - u r) ^ 2 ≤ h * B := by
    intro x hx
    have hs : Ioc x r ⊆ cell h a j := Ioc_subset_Ioc hx.1.le le_rfl
    have e : u r - u x = ∫ t in Ioc x r, v t := by
      rw [hd x hx r hrm, intervalIntegral.integral_of_le hx.2]
    have h2 := sq_setIntegral_le (S := Ioc x r) (μ := volume) measure_Ioc_lt_top.ne
      (hv.mono_measure (Measure.restrict_mono hs le_rfl))
    rw [← e, Real.volume_real_Ioc_of_le hx.2] at h2
    have h3 : ∫ t in Ioc x r, v t ^ 2 ≤ B :=
      setIntegral_mono_set hv.integrable_sq (.of_forall fun _ => sq_nonneg _) hs.eventuallySubset
    have h4 : r - x ≤ h := by have := hx.1; rw [hr]; linarith
    have h5 : 0 ≤ r - x := sub_nonneg.mpr hx.2
    calc (u x - u r) ^ 2 = (u r - u x) ^ 2 := by ring
      _ ≤ _ := h2
      _ ≤ h * B := by gcongr
  calc _ ≤ ∫ _ in cell h a j, h * B := by
        refine setIntegral_mono_on ((hu.sub (memLp_const _)).integrable_sq)
          (integrable_const _) (measurableSet_cell h a j) h1
    _ = _ := by rw [setIntegral_const_cell hh]; ring

/-- The second moment of a bin about its midpoint. -/
theorem cell_center (hh : 0 < h) (s : ℝ) :
    ∫ x in cell h a j, (s * (x - (a + (j + 1 / 2) * h))) ^ 2 = s ^ 2 * h ^ 3 / 12 := by
  have h1 : (a + j * h) ≤ a + (j + 1) * h := by nlinarith
  rw [cell, ← intervalIntegral.integral_of_le h1]
  have h2 : ∀ x ∈ uIcc (a + j * h) (a + (j + 1) * h), HasDerivAt
      (fun x => s ^ 2 * (x - (a + (j + 1 / 2) * h)) ^ 3 / 3)
      ((s * (x - (a + (j + 1 / 2) * h))) ^ 2) x := fun x _ => by
    have := ((((hasDerivAt_id' x).sub_const (a + (j + 1 / 2) * h)).pow 3).const_mul (s ^ 2)).div_const 3
    convert this using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem cell_center_mean (hh : 0 < h) (s : ℝ) :
    ∫ x in cell h a j, s * (x - (a + (j + 1 / 2) * h)) = 0 := by
  have h1 : (a + j * h) ≤ a + (j + 1) * h := by nlinarith
  rw [cell, ← intervalIntegral.integral_of_le h1]
  have h2 : ∀ x ∈ uIcc (a + j * h) (a + (j + 1) * h), HasDerivAt
      (fun x => s * (x - (a + (j + 1 / 2) * h)) ^ 2 / 2)
      (s * (x - (a + (j + 1 / 2) * h))) x := fun x _ => by
    have := ((((hasDerivAt_id' x).sub_const (a + (j + 1 / 2) * h)).pow 2).const_mul s).div_const 2
    convert this using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **One bin.** -/
theorem cell_bias (hh : 0 < h) (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hd : CellFtc f f' h a) {η : ℝ} (hη : 0 < η) (j : ℤ) :
    |(∫ x in cell h a j, (f x - avg f h a x) ^ 2) -
      h ^ 2 / 12 * ∫ x in cell h a j, avg f' h a x ^ 2| ≤
      η * (h ^ 2 / 12 * ∫ x in cell h a j, avg f' h a x ^ 2) +
      (1 + 1 / η) * (h ^ 2 * ∫ x in cell h a j, (f' x - avg f' h a x) ^ 2) := by
  have := finite_cell h a j
  set S := cell h a j
  have hS : MeasurableSet S := measurableSet_cell h a j
  set s := mass f' h a j / h with hs
  set c := a + (j + 1 / 2) * h with hc
  let l (x : ℝ) : ℝ := s * (x - c)
  let g (x : ℝ) : ℝ := f x - l x
  have hl : MemLp l 2 (volume.restrict S) := by
    refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (|s| * h) ?_
    refine (ae_restrict_iff' hS).mpr (.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    rw [hc, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hfS := hf.restrict S
  have hgS : MemLp g 2 (volume.restrict S) := hfS.sub hl
  have hwS : MemLp (fun x => f' x - s) 2 (volume.restrict S) :=
    (hf'.restrict S).sub (memLp_const s)
  have e1 : ∫ x in S, g x = mass f h a j := by
    simp only [g]
    rw [integral_sub (hfS.integrable one_le_two) (hl.integrable one_le_two)]
    simp only [l, S, hc]
    rw [cell_center_mean hh, sub_zero]; rfl
  set m := mass f h a j / h with hm
  have hP : ∫ x in S, (g x - m) ^ 2 ≤ h ^ 2 * ∫ x in S, (f' x - s) ^ 2 := by
    have := cell_poincare hh hgS hwS fun x hx y hy => by
      have i1 : IntervalIntegrable f' volume x y :=
        ((hf'.locallyIntegrable one_le_two).integrableOn_isCompact
          isCompact_uIcc).intervalIntegrable
      rw [intervalIntegral.integral_sub i1 intervalIntegrable_const, ← hd j x hx y hy]
      simp only [g, l, intervalIntegral.integral_const, smul_eq_mul]; ring
    rwa [e1] at this
  set U := ∫ x in S, l x ^ 2 with hU
  set V := ∫ x in S, (g x - m) ^ 2
  have eU : h ^ 2 / 12 * ∫ x in S, avg f' h a x ^ 2 = U := by
    rw [hU]
    simp only [l, S, hc]
    rw [cell_center hh]
    simp only [avg]
    rw [setIntegral_step hh (fun j _ => (mass f' h a j / h) ^ 2), setIntegral_const_cell hh, ← hs]
    ring
  have eV : ∫ x in S, (f' x - avg f' h a x) ^ 2 = ∫ x in S, (f' x - s) ^ 2 := by
    simp only [avg]
    exact setIntegral_step hh (fun j x => (f' x - mass f' h a j / h) ^ 2) j
  have eF : ∫ x in S, (f x - avg f h a x) ^ 2 = ∫ x in S, (l x + (g x - m)) ^ 2 := by
    simp only [avg]
    rw [setIntegral_step hh (fun j x => (f x - mass f h a j / h) ^ 2)]
    refine setIntegral_congr_fun hS fun x _ => ?_
    simp only [g]; ring
  rw [eU, eV, eF]
  have hgm : MemLp (fun x => g x - m) 2 (volume.restrict S) := hgS.sub (memLp_const m)
  have i1 := hl.integrable_sq
  have i2 := hgm.integrable_sq
  have i3 : Integrable (fun x => (l x + (g x - m)) ^ 2) (volume.restrict S) :=
    (hl.add hgm).integrable_sq
  have i4 : Integrable (fun x => (η * l x ^ 2 + (1 + 1 / η) * (g x - m) ^ 2))
      (volume.restrict S) := (i1.const_mul _).add (i2.const_mul _)
  have key : |∫ x in S, ((l x + (g x - m)) ^ 2 - l x ^ 2)| ≤ η * U + (1 + 1 / η) * V := by
    have e : η * U + (1 + 1 / η) * V = ∫ x in S, (η * l x ^ 2 + (1 + 1 / η) * (g x - m) ^ 2) := by
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    rw [e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le i4 (.of_forall fun x => ?_)
    set p := l x
    set q := g x - m
    have h1 := two_mul_abs_le hη p q
    rw [Real.norm_eq_abs, show (p + q) ^ 2 - p ^ 2 = 2 * (p * q) + q ^ 2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg q)]; linarith
  rw [integral_sub i3 i1] at key
  refine key.trans ?_
  gcongr

theorem bias_add_avg (hh : 0 < h) (hu : MemLp u 2 volume) :
    ∫ x, avg u h a x ^ 2 = (∫ x, u x ^ 2) - bias u h a := by
  rw [bias_eq hh hu, ← integral_avg_sq hh hu]; field_simp; ring

/-- **The bias**, for any η. -/
theorem bias_expand (hh : 0 < h) (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hd : CellFtc f f' h a) {η : ℝ} (hη : 0 < η) :
    |bias f h a - h ^ 2 / 12 * ∫ x, f' x ^ 2| ≤
      η * h ^ 2 * (∫ x, f' x ^ 2) + (2 + 1 / η) * (h ^ 2 * bias f' h a) := by
  have s1 := hasSum_cells (a := a) hh (hf.sub (memLp_avg (a := a) hh hf)).integrable_sq
  have s2 := (hasSum_cells (a := a) hh (memLp_avg (a := a) hh hf').integrable_sq).mul_left
    (h ^ 2 / 12)
  have s3 := ((hasSum_cells (a := a) hh
    (hf'.sub (memLp_avg (a := a) hh hf')).integrable_sq).mul_left (h ^ 2)).mul_left (1 + 1 / η)
  have s4 := (s2.mul_left η).add s3
  have u1 := hasSum_le (fun j => (abs_le.mp (cell_bias hh hf hf' hd hη j)).2) (s1.sub s2) s4
  have u2 := hasSum_le (fun j => (abs_le.mp (cell_bias hh hf hf' hd hη j)).1) s4.neg (s1.sub s2)
  have hb := bias_nonneg f' h a
  have hA := bias_add_avg (a := a) hh hf'
  have hA0 : 0 ≤ ∫ x, avg f' h a x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  change (bias f h a - _ ≤ η * _ + (1 + 1 / η) * (h ^ 2 * bias f' h a)) at u1
  change (-(η * _ + (1 + 1 / η) * (h ^ 2 * bias f' h a)) ≤ bias f h a - _) at u2
  rw [hA] at u1 u2 hA0
  set A := ∫ x, f' x ^ 2
  set b := bias f' h a
  have hη' : 0 < 1 / η := by positivity
  have p1 : 0 ≤ h ^ 2 * b := by positivity
  have p2 : η * (h ^ 2 / 12 * (A - b)) ≤ η * h ^ 2 * A := by
    have : η * h ^ 2 * A - η * (h ^ 2 / 12 * (A - b)) = η * h ^ 2 * (11 / 12 * (A - b) + b) := by ring
    have : 0 ≤ η * h ^ 2 * (11 / 12 * (A - b) + b) := by positivity
    linarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hη'.le p1]

theorem bias_le_sq' (hh : 0 < h) (hu : MemLp u 2 volume) : bias u h a ≤ ∫ x, u x ^ 2 := by
  have := bias_add_avg (a := a) hh hu
  have : 0 ≤ ∫ x, avg u h a x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith

theorem bias_add_le (hh : 0 < h) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    bias (fun x => u x + v x) h a ≤ 2 * bias u h a + 2 * bias v h a := by
  have e (x : ℝ) : avg (fun x => u x + v x) h a x = avg u h a x + avg v h a x := by
    have := finite_cell h a (bin h a x)
    simp only [avg, mass]
    rw [integral_add ((hu.restrict _).integrable one_le_two) ((hv.restrict _).integrable one_le_two)]
    ring
  have i1 : Integrable fun x => (u x - avg u h a x) ^ 2 :=
    (hu.sub (memLp_avg (a := a) hh hu)).integrable_sq
  have i2 : Integrable fun x => (v x - avg v h a x) ^ 2 :=
    (hv.sub (memLp_avg (a := a) hh hv)).integrable_sq
  simp only [bias]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((i1.const_mul 2).add (i2.const_mul 2)) (.of_forall fun x => ?_)
  simp only [e]
  nlinarith [sq_nonneg ((u x - avg u h a x) - (v x - avg v h a x))]

/-- **The bias of a square integrable function vanishes, uniformly in the origin.** -/
theorem bias_small (hu : MemLp u 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h a, 0 < h → h ≤ h₀ → bias u h a ≤ ε := by
  obtain ⟨g, hg, hug, hgc, hg2⟩ := MemLp.exists_hasCompactSupport_integral_rpow_sub_le
    (p := 2) two_pos (f := u) (μ := volume) (by simpa using hu) (show 0 < ε / 4 by positivity)
  have hg2 : MemLp g 2 volume := by simpa using hg2
  have hug : ∫ x, (u x - g x) ^ 2 ≤ ε / 4 := by simpa using hug
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall 0
  set R' := max R 0
  have hR0 : 0 ≤ R' := le_max_right _ _
  have hz (x : ℝ) (hx : R' < |x|) : g x = 0 := by
    by_contra h
    have := hR (subset_tsupport g h)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith [le_max_left R 0]
  set K := 2 * (R' + 1)
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.mp (hg.uniformContinuous_of_continuous hgc)
    (√(ε / (4 * K))) (by positivity)
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun h a hh hh0 => ?_⟩
  have hhδ : h < δ := by linarith [hh0.trans (min_le_left _ _)]
  have hh1 : h ≤ 1 := hh0.trans (min_le_right _ _)
  have b1 := bias_add_le (a := a) hh hg2 (hu.sub hg2)
  have b2 := bias_le_sq' (a := a) hh (hu.sub hg2)
  simp only [Pi.sub_apply, add_sub_cancel] at b1 b2
  have b1 : bias u h a ≤ 2 * bias g h a + 2 * bias (u - g) h a := b1
  have near (x y : ℝ) (hy : y ∈ cell h a (bin h a x)) : |x - y| ≤ h := by
    obtain ⟨h2, h3⟩ := (bin_eq_iff hh).mp (rfl : bin h a x = _)
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hd (x : ℝ) : g x - avg g h a x = (∫ y in cell h a (bin h a x), (g x - g y)) / h := by
    have := finite_cell h a (bin h a x)
    rw [integral_sub (integrable_const _) ((hg2.restrict _).integrable one_le_two),
      setIntegral_const_cell hh]
    simp only [avg, mass]; field_simp
  have b3 : bias g h a ≤ ε / 4 := by
    calc bias g h a ≤ ∫ x, (Icc (-(R' + 1)) (R' + 1)).indicator (fun _ => ε / (4 * K)) x := by
          refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
            ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp)))
            (.of_forall fun x => ?_)
          by_cases hx : x ∈ Icc (-(R' + 1)) (R' + 1)
          · simp only [indicator_of_mem hx]
            have h4 : |g x - avg g h a x| ≤ √(ε / (4 * K)) := by
              rw [hd, abs_div, abs_of_pos hh, div_le_iff₀ hh]
              have := norm_setIntegral_le_of_norm_le_const
                (volume_cell_ne_top (h := h) (a := a) (bin h a x)).lt_top
                (f := fun y => g x - g y) (C := √(ε / (4 * K))) fun y hy => by
                  have := h1 (a := x) (b := y) (by rw [Real.dist_eq]; exact (near x y hy).trans_lt hhδ)
                  exact this.le
              rwa [volume_cell hh] at this
            calc _ = |g x - avg g h a x| ^ 2 := (sq_abs _).symm
              _ ≤ √(ε / (4 * K)) ^ 2 := by gcongr
              _ = _ := sq_sqrt (by positivity)
          · simp only [indicator_of_notMem hx]
            have hx' : R' + 1 < |x| := by
              by_contra h5; exact hx (abs_le.mp (not_lt.mp h5))
            have h6 : ∫ y in cell h a (bin h a x), (g x - g y) = 0 := by
              rw [← integral_zero ℝ ℝ (μ := volume.restrict (cell h a (bin h a x)))]
              refine setIntegral_congr_fun (measurableSet_cell _ _ _) fun y hy => ?_
              have h7 := near x y hy
              have h8 := abs_sub_abs_le_abs_sub x y
              rw [hz x (by linarith), hz y (by linarith)]; simp
            rw [hd, h6]; simp
      _ = _ := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const,
            Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          simp only [K]; field_simp; ring
  have b2 : bias (u - g) h a ≤ ε / 4 := b2.trans hug
  linarith

/-- **Bigger bins have a bigger bias.** -/
theorem bias_merge (hh : 0 < h) (hf : MemLp f 2 volume) (hi : Integrable f) {r : ℕ} (hr : 0 < r) :
    bias f h a ≤ bias f (r * h) a := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have : NeZero r := ⟨hr.ne'⟩
  rw [bias_eq hh hf, bias_eq (mul_pos hr' hh) hf]
  have h1 := (summable_mass_sq (a := a) (mul_pos hr' hh) hf).hasSum
  have h2 := (summable_mass_sq (a := a) hh hf).hasSum
  have h3 := (((Int.divModEquiv r).symm.hasSum_iff.mpr h2).prod_fiberwise fun J =>
    hasSum_fintype _).mul_left (r:ℝ)
  have h4 : ∑' j, mass f (r * h) a j ^ 2 ≤ r * ∑' j, mass f h a j ^ 2 := by
    refine hasSum_le (fun J => ?_) h1 h3
    have e (i : Fin r) : (Int.divModEquiv r).symm (J, i) = J * r + i := by simp [Int.divModEquiv]
    simp only [Function.comp_apply, e]
    rw [mass_merge hh hi hr]
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
      (f := fun i => mass f h a (J * r + i))
  have : (∑' j, mass f (r * h) a j ^ 2) / (r * h) ≤ (∑' j, mass f h a j ^ 2) / h := by
    rw [div_le_div_iff₀ (by positivity) hh]
    calc _ ≤ (r * ∑' j, mass f h a j ^ 2) * h := by gcongr
      _ = _ := by ring
  linarith

end OracleCount.RegularSecond.LineFormula
