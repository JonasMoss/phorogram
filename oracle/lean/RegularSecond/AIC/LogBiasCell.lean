module
public import RegularSecond.AIC.LogSamplePeak

/-! # Quantitative control of the KL cell expansion
See oracle/notes/regular-ranking.md sections 14.1 and 15.11. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A C : ℝ}

theorem height_rate (hf : UnitH1 f f') (h : SlopeL2 v A) (hp : Prim f v)
    (hm : 0 < m) (hj : j < m) {x : ℝ} (hx : x ∈ ucell m j) :
    |f x - m*pr f m j| ≤ √A / √m := by
  have sub := ucell_subset hm hj
  have osc {y z : ℝ} (hy : y ∈ ucell m j) (hz : z ∈ ucell m j) (hle : y ≤ z) :
      |f z - f y| ≤ √A / √m := by
    have e : f z - f y = ∫ t in Set.Ioc y z, v t := by
      rw [← intervalIntegral.integral_of_le hle,
        ← intervalIntegral.integral_interval_sub_left (h.intervalIntegrable 0 _)
          (h.intervalIntegrable 0 _),hp z (Set.Ioc_subset_Icc_self (sub hz)),
        hp y (Set.Ioc_subset_Icc_self (sub hy))]
      ring
    have hs : Set.Ioc y z ⊆ Set.Ioc (0:ℝ) 1 :=
      fun _ hw => ⟨(sub hy).1.trans hw.1,hw.2.trans (sub hz).2⟩
    have hlen : volume.real (Set.Ioc y z) ≤ 1/(m:ℝ) := by
      rw [volume_real_Ioc_of_le hle]
      rw [mem_ucell] at hy hz
      linarith [hy.1,hz.2,show ((j:ℝ)+1)/m = j/m + 1/(m:ℝ) by ring]
    have hsq : (∫ t in Set.Ioc y z, v t ^ 2) ≤ A := by
      rw [← h.energy]
      exact setIntegral_mono_set h.sq.integrable_sq.integrableOn (.of_forall fun _ => sq_nonneg _)
        hs.eventuallySubset
    rw [e]
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [div_pow,sq_sqrt h.energy_nonneg,sq_sqrt (Nat.cast_nonneg _)]
    exact (sq_setIntegral_le measure_Ioc_lt_top.ne
      (h.sq.mono_measure (Measure.restrict_le_self))).trans
        ((mul_le_mul hlen hsq (integral_nonneg fun _ => sq_nonneg _) (by positivity)).trans_eq
          (by ring))
  have e : m*pr f m j - f x = m * ∫ y in ucell m j, (f y - f x) := by
    rw [integral_sub hf.integrable.integrableOn (integrableOn_const (volume_ucell_ne m j)),
      setIntegral_const,volume_ucell hm,smul_eq_mul]
    change _ = m * (pr f m j - _)
    field_simp
  have b := norm_setIntegral_le_of_norm_le_const (C := √A / √m) (f := fun y => f y - f x)
    (volume_ucell_ne m j).lt_top fun y hy => by
      rw [norm_eq_abs]
      rcases le_total x y with l|l
      · exact osc hx hy l
      · rw [abs_sub_comm]; exact osc hy hx l
  rw [volume_ucell hm,norm_eq_abs] at b
  rw [abs_sub_comm,e,abs_mul,Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg m)).trans_eq (by field_simp)

theorem freeze_weights {x y b δ : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y)
    (hd : |x-y| ≤ δ) (hs : δ ≤ c/2) :
    |reverse y x - (x-y)^2/(2*y)| ≤ 4*δ/c^2 * (x-y)^2 ∧
    |b^2/x - b^2/y| ≤ δ/c^2 * b^2 := by
  have xp := hc.trans_le hx
  have yp := hc.trans_le hy
  have dp := (abs_nonneg _).trans hd
  constructor
  · refine (cell_bounds one_pos yp (hd.trans (by linarith))).2.1.trans ?_
    unfold cubic
    rw [pow_succ, sq_abs]
    calc
      _ ≤ 4*((x-y)^2*δ/c^2) := by gcongr
      _ = _ := by ring
  · rw [div_sub_div _ _ xp.ne' yp.ne',mul_comm x (b^2),← mul_sub,abs_div,abs_mul,
      abs_of_nonneg (sq_nonneg _), abs_sub_comm y, abs_of_pos (mul_pos xp yp)]
    calc
      _ ≤ b^2*δ/(c*c) := by gcongr
      _ = _ := by ring

theorem cell_compare {g u w : ℝ → ℝ} {D : ℝ}
    (ig : IntegrableOn g (ucell m j)) (iu : IntegrableOn u (ucell m j))
    (iw : IntegrableOn w (ucell m j)) (h : ∀ x ∈ ucell m j, |g x-u x| ≤ D*w x) :
    |(∫ x in ucell m j, g x) - ∫ x in ucell m j, u x| ≤ D * ∫ x in ucell m j, w x := by
  rw [← integral_sub ig iu, ← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans
    (setIntegral_mono_on (ig.sub iu).abs (iw.const_mul D) (measurableSet_ucell _ _) h)

def cellKL (f : ℝ → ℝ) (m j : ℕ) :=
  (∫ x in ucell m j, f x * log (f x)) - pr f m j * log (m * pr f m j)

theorem cellKL_sum (hf : UnitH1 f f') (hm : 0 < m) :
    ∑ j ∈ range m, cellKL f m j = bias f m := by
  have ie : IntervalIntegrable (fun x => f x * log (f x)) volume 0 1 :=
    (continuous_mul_log.comp_continuousOn hf.continuousOn).intervalIntegrable_of_Icc zero_le_one
  unfold cellKL
  rw [sum_sub_distrib, ← integral_ucells hm ie,bias,base,empirical,sub_eq_add_neg]

def cellSq (f : ℝ → ℝ) (m j : ℕ) := ∫ x in ucell m j, (f x - m*pr f m j)^2
def energyCell (v : ℝ → ℝ) (m j : ℕ) := ∫ x in ucell m j, v x^2

theorem freeze_cell (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (h : SlopeL2 v A) (hp : Prim f v)
    (hm : 0 < m) (hj : j < m) (hs : √A / √m ≤ c/2) :
    |cellKL f m j - cellSq f m j / (2*(m*pr f m j))| ≤
      4*(√A / √m)/c^2 * cellSq f m j ∧
    |(∫ x in ucell m j, info f v x) - energyCell v m j / (m*pr f m j)| ≤
      (√A / √m)/c^2 * energyCell v m j := by
  let y := m*pr f m j
  have sub := ucell_subset hm hj
  have hy : c ≤ y := by
    simpa [y,mul_comm] using (div_le_iff₀ (by positivity)).mp
      (pr_lower hf hb hm (mem_range.mpr hj))
  have yp := hc.trans_le hy
  let g (x : ℝ) := f x * log (f x) - f x * log y + y - f x
  have ie : IntervalIntegrable (fun x => f x * log (f x)) volume 0 1 :=
    (continuous_mul_log.comp_continuousOn hf.continuousOn).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at ie
  have i1 := ie.mono_set sub
  have i2 : IntegrableOn f (ucell m j) := hf.integrable.integrableOn
  have i3 := i2.mul_const (log y)
  have i4 := integrableOn_const (C := y) (volume_ucell_ne m j)
  have ig : IntegrableOn g (ucell m j) := ((i1.sub i3).add i4).sub i2
  have e : (∫ x in ucell m j, g x) = cellKL f m j := by
    unfold g
    have i5 : IntegrableOn (fun x => f x * log (f x) - f x * log y) (ucell m j) :=
      i1.sub i3
    have i6 : IntegrableOn (fun x => f x * log (f x) - f x * log y + y) (ucell m j) :=
      i5.add i4
    rw [integral_sub i6 i2,integral_add i5 i4,
      integral_sub i1 i3,integral_mul_const,setIntegral_const,volume_ucell hm,smul_eq_mul]
    have eq : 1/(m:ℝ)*y = pr f m j := by unfold y; field_simp
    rw [eq]
    change cellKL f m j + pr f m j - pr f m j = _
    ring
  have iq : IntegrableOn (fun x => (f x-y)^2) (ucell m j) := by
    have a : ContinuousOn (fun x => (f x-y)^2) (Set.Icc (0:ℝ) 1) :=
      (hf.continuousOn.sub continuousOn_const).pow 2
    exact (a.integrableOn_Icc).mono_set (sub.trans Set.Ioc_subset_Icc_self)
  constructor
  · have r := cell_compare ig (iq.div_const (2*y)) iq (D := 4*(√A / √m)/c^2)
      (fun x hx => by
        have hfx := hb x (sub hx)
        have b := (freeze_weights (b := v x) hc hfx hy (height_rate hf h hp hm hj hx) hs).1
        rw [reverse,log_div (hc.trans_le hfx).ne' yp.ne',mul_sub] at b
        exact b)
    rw [e,integral_div] at r
    exact r
  · have ii := info_integrable hf hc hb h
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at ii
    have iv : IntegrableOn (fun x => v x ^ 2) (ucell m j) := h.sq.integrable_sq.integrableOn
    have r := cell_compare (ii.mono_set sub) (iv.div_const y) iv (D := (√A / √m)/c^2)
      (fun x hx => (freeze_weights (b := v x) hc (hb x (sub hx)) hy
        (height_rate hf h hp hm hj hx) hs).2)
    rw [integral_div] at r
    exact r

theorem cell_remainder (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (h : Slope v A C) (hp : Prim f v)
    (hm : 0 < m) (hj : j < m) (hs : √A / √m ≤ c/2) :
    |cellKL f m j - (∫ x in ucell m j, info f v x) / (24*(m:ℝ)^2)| ≤
      4*(√A/√m)/c^2 * cellSq f m j +
      (energyCell v m j / (m^2*√m) + 3*√m*wobble v m j / m^2)/(2*c) +
      (√A/√m)/c^2 * energyCell v m j / (24*m^2) := by
  have mp : (0:ℝ) < m := by positivity
  have h1 : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
  have hw := wobble_nonneg v m j
  have hv := h.toSlopeL2.wobble_eq hm j
  change wobble v m j = energyCell v m j - _ at hv
  have hr := h.toSlopeL2.rise_sq hm j
  have b : |cellSq f m j - energyCell v m j / (12*m^2)| ≤
      energyCell v m j / (m^2*√m) + 3*√m*wobble v m j / m^2 := by
    refine (abs_sub_le _ (rise v m j ^ 2 / (12*m)) _).trans ?_
    have e : rise v m j ^ 2 / (12*m) - energyCell v m j / (12*m^2) =
        -(wobble v m j / (12*m^2)) := by rw [hv]; field_simp; ring
    rw [e,abs_neg,abs_of_nonneg (by positivity : 0 ≤ wobble v m j / (12*m^2))]
    refine (add_le_add (bin_bias h hp hm hj) (le_refl _)).trans ?_
    have u : rise v m j ^ 2 / (m*√m) ≤ energyCell v m j / (m^2*√m) :=
      (div_le_div_of_nonneg_right hr (by positivity)).trans_eq (by unfold energyCell; field_simp)
    rw [add_assoc]
    refine add_le_add u ?_
    field_simp
    nlinarith
  set y := m * pr f m j
  have hy : c ≤ y := by
    simpa [y,mul_comm] using (div_le_iff₀ mp).mp (pr_lower hf hb hm (mem_range.mpr hj))
  have yp := hc.trans_le hy
  obtain ⟨r,s⟩ := freeze_cell hf hc hb h.toSlopeL2 hp hm hj hs
  refine (abs_sub_le _ (energyCell v m j / y / (24*m^2)) _).trans (add_le_add ?_ ?_)
  · refine (abs_sub_le _ (cellSq f m j / (2*y)) _).trans (add_le_add r ?_)
    rw [show energyCell v m j / y / (24*m^2) = energyCell v m j / (12*m^2) / (2*y)
      by ring, ← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*y)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hy zero_le_two)).trans
        (div_le_div_of_nonneg_right b (by positivity))
  · rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<24*m^2),abs_sub_comm]
    exact div_le_div_of_nonneg_right s (by positivity)

end OracleCount.RegularSecond.AIC.LogScore
