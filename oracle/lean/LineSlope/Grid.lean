module

public import LineSlope.Window
public import LineSlope.Main
public import KernelCv.Rate
public import KernelCv.Expand
public import KernelCv.Line
public import KernelPilot.Risk

/-! # Equal bins on the line

`cellBins q X` has one bin of length q for each occupied cell of the grid qℤ. `grid_second`: with q
about n^{-1/3} the squared loss has mean O(n^{-4/3}), for every density in H¹(ℝ). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk KernelCv FrequencyRule
variable {f : ℝ → ℝ} {n : ℕ} {q w : ℝ}

/-- The kernel of the histogram with equal bins. -/
def cellKernel (q x t : ℝ) : ℝ := if ⌊x / q⌋ = ⌊t / q⌋ then 1 / q else 0

/-- The occupied cells. -/
def cellBins (q : ℝ) (X : Fin n → ℝ) : Bins :=
  Finset.univ.image fun i => ((⌊X i / q⌋ : ℝ) * q, ((⌊X i / q⌋ : ℝ) + 1) * q)

theorem mem_cellBins {X : Fin n → ℝ} {e : ℝ × ℝ} : e ∈ cellBins q X ↔
    ∃ i, ((⌊X i / q⌋ : ℝ) * q, ((⌊X i / q⌋ : ℝ) + 1) * q) = e := by
  simp [cellBins]

theorem mem_cell (hq : 0 < q) (x : ℝ) (i : ℤ) : x ∈ Ico ((i:ℝ) * q) ((i + 1) * q) ↔ ⌊x / q⌋ = i := by
  rw [← cell_eq hq]; rfl

theorem cellBins_short (hq : 0 < q) (hw : q ≤ w) (X : Fin n → ℝ) :
    LineShort X w (cellBins q X) := by
  refine ⟨⟨?_, ?_, fun k => ⟨_, mem_cellBins.mpr ⟨k, rfl⟩, (mem_cell hq _ _).mpr rfl⟩⟩, ?_⟩
  · intro e he
    obtain ⟨i, rfl⟩ := mem_cellBins.mp he
    simp only; nlinarith
  · intro e he g hg
    obtain ⟨i, rfl⟩ := mem_cellBins.mp he
    obtain ⟨j, rfl⟩ := mem_cellBins.mp hg
    rcases lt_trichotomy ⌊X i / q⌋ ⌊X j / q⌋ with h | h | h
    · right; left
      have : (⌊X i / q⌋ : ℝ) + 1 ≤ ⌊X j / q⌋ := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_right this hq.le
    · left; rw [h]
    · right; right
      have : (⌊X j / q⌋ : ℝ) + 1 ≤ ⌊X i / q⌋ := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_right this hq.le
  · intro e he
    obtain ⟨i, rfl⟩ := mem_cellBins.mp he
    simp only; linarith

theorem cellBins_rat (q : ℚ) (X : Fin n → ℝ) : RatKnots (cellBins (q:ℝ) X) := by
  intro e he
  obtain ⟨i, rfl⟩ := mem_cellBins.mp he
  exact ⟨⟨(⌊X i / (q:ℝ)⌋ : ℚ) * q, by push_cast; rfl⟩,
    ⟨((⌊X i / (q:ℝ)⌋ : ℚ) + 1) * q, by push_cast; rfl⟩⟩

/-- The histogram is a kernel estimate. -/
theorem cell_histogram (hq : 0 < q) (X : Fin n → ℝ) (x : ℝ) :
    histogram X (cellBins q X) x = (∑ i, cellKernel q x (X i)) / n := by
  have hF := (cellBins_short hq le_rfl X).1
  have hb : (((⌊x / q⌋ : ℝ) + 1) * q - (⌊x / q⌋ : ℝ) * q) = q := by ring
  have key : (∑ i, cellKernel q x (X i)) / n =
      sampleHeight X ((⌊x / q⌋ : ℝ) * q) (((⌊x / q⌋ : ℝ) + 1) * q) := by
    rw [sampleHeight, hb, sampleMass, div_right_comm]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := mem_cell hq (X i) ⌊x / q⌋
    rw [mem_Ico] at h1
    simp only [cellKernel, h1, eq_comm (a := ⌊x / q⌋)]
    split <;> simp
  rw [key, histogram]
  by_cases hx : ∃ i, ⌊X i / q⌋ = ⌊x / q⌋
  · obtain ⟨i, hi⟩ := hx
    have he : ((⌊x / q⌋ : ℝ) * q, ((⌊x / q⌋ : ℝ) + 1) * q) ∈ cellBins q X :=
      mem_cellBins.mpr ⟨i, by rw [hi]⟩
    have hx' : x ∈ Ico ((⌊x / q⌋ : ℝ) * q) (((⌊x / q⌋ : ℝ) + 1) * q) := (mem_cell hq _ _).mpr rfl
    rw [Finset.sum_eq_single_of_mem _ he, indicator_of_mem hx']
    exact fun g hg hne => indicator_of_notMem
      (fun hy => disjoint_left.mp (hF.disjoint hg he hne) hy hx') _
  · push Not at hx
    rw [Finset.sum_eq_zero, sampleHeight, sampleMass, Finset.sum_eq_zero, zero_div, zero_div]
    · exact fun i _ => ite_eq_right fun h => hx i ((mem_cell hq _ _).mp h)
    · intro e he
      obtain ⟨i, rfl⟩ := mem_cellBins.mp he
      exact indicator_of_notMem (fun h => hx i ((mem_cell hq _ _).mp h).symm) _

/-! ### The kernel in L² -/

theorem cellKernel_symm (q x t : ℝ) : cellKernel q x t = cellKernel q t x := by
  simp only [cellKernel, eq_comm]

theorem cellKernel_meas (q : ℝ) : Measurable (Function.uncurry (cellKernel q)) := by
  have h (g : ℝ × ℝ → ℝ) (hg : Measurable g) : Measurable fun z => ⌊g z / q⌋ :=
    Int.measurable_floor.comp (hg.div_const q)
  exact Measurable.ite (measurableSet_eq_fun (h _ measurable_fst) (h _ measurable_snd))
    measurable_const measurable_const

theorem cellKernel_ind (q t : ℝ) : (fun x => cellKernel q x t) =
    (cell q ⌊t / q⌋).indicator fun _ => 1 / q := by
  funext x; simp only [cellKernel, cell, indicator, mem_ofPred_eq]; congr

theorem cell_vol (hq : 0 < q) (i : ℤ) : volume (cell q i) = ENNReal.ofReal q := by
  rw [cell_eq hq, Real.volume_Ico]; congr 1; ring

theorem cellKernel_col (hq : 0 < q) (t : ℝ) : ∫⁻ x, ENNReal.ofReal (cellKernel q x t) = 1 := by
  have h1 : (fun x => ENNReal.ofReal (cellKernel q x t)) =
      (cell q ⌊t / q⌋).indicator fun _ => ENNReal.ofReal (1 / q) := by
    funext x
    rw [congrFun (cellKernel_ind q t) x]
    simp only [indicator]; split <;> simp
  rw [h1, lintegral_indicator (cell_meas _ _), setLIntegral_const, cell_vol hq,
    ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hq.ne', ENNReal.ofReal_one]

theorem cell_setup (h : LineH1 f) (hq : 0 < q) :
    KerSetup volume (tailLaw f) f (1 + ((∫ y, f y ^ 2) + ∫ y, deriv f y ^ 2) / 2) 1 (1 / q)
      (cellKernel q) := by
  have hm (t : ℝ) : MemLp (fun x => cellKernel q x t) 2 volume := by
    rw [cellKernel_ind]
    exact memLp_indicator_const 2 (cell_meas _ _).nullMeasurableSet _ (Or.inr (by rw [cell_vol hq]; simp))
  refine KerSetup.of_schur (lineH1_cont h).measurable h.density.nonneg
    (fun x => (le_abs_self _).trans ((lineH1_pair h).bound x)) h.density.memLp rfl
    (cellKernel_meas q) (fun x t => by unfold cellKernel; split <;> positivity)
    (fun x => ?_) (fun t => (cellKernel_col hq t).le) hm fun t => ?_
  · simp only [cellKernel_symm q x]; exact (cellKernel_col hq x).le
  · have h1 : (fun x => cellKernel q x t ^ 2) = (cell q ⌊t / q⌋).indicator fun _ => (1 / q) ^ 2 := by
      funext x
      rw [congrFun (cellKernel_ind q t) x]
      simp only [indicator]; split <;> simp
    rw [h1, integral_indicator (cell_meas _ _), setIntegral_const, Measure.real, cell_vol hq,
      ENNReal.toReal_ofReal hq.le, smul_eq_mul]
    exact le_of_eq (by field_simp)

/-! ### Risk -/

theorem cell_bias (h : LineH1 f) (hq : 0 < q) :
    ∫ x, (cen (tailLaw f) (cellKernel q) x - f x) ^ 2 ≤ q ^ 2 * ∫ x, deriv f x ^ 2 := by
  have := h.density.prob
  have hf := lineH1_cont h
  have hK := cell_setup h hq
  have hJ : 0 ≤ ∫ x, deriv f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine integral_le_of_lintegral ((hK.cen_meas.sub hf.measurable).pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) (by positivity) ?_
  have hc (i : ℤ) : ∫⁻ x in cell q i, ENNReal.ofReal ((cen (tailLaw f) (cellKernel q) x - f x) ^ 2) ≤
      ENNReal.ofReal (q ^ 2) * ∫⁻ x in cell q i, ENNReal.ofReal (deriv f x ^ 2) := by
    set l := (i:ℝ) * q
    set r := ((i:ℝ) + 1) * q
    have hr : r - l = q := by simp only [l, r]; ring
    have hlr : l < r := by linarith
    have e1 : ∀ x ∈ cell q i, cen (tailLaw f) (cellKernel q) x = (prim f r - prim f l) / (r - l) := by
      intro x hx
      rw [cen, integral_tailLaw h.density, prim_sub hf, ← setIntegral_Ico_eq hlr.le, hr]
      have : (fun t => cellKernel q x t * f t) = (cell q i).indicator fun t => 1 / q * f t := by
        funext t
        have hx' : ⌊x / q⌋ = i := hx
        by_cases ht : ⌊t / q⌋ = i
        · simp [cellKernel, cell, indicator, hx', ht]
        · simp [cellKernel, cell, indicator, hx', ht, Ne.symm ht]
      rw [this, integral_indicator (cell_meas _ _), integral_const_mul, cell_eq hq]
      ring
    have hi1 : IntegrableOn (fun x => (f x - (prim f r - prim f l) / (r - l)) ^ 2) (Ico l r) :=
      ((intervalIntegrable_iff_integrableOn_Ico_of_le hlr.le).mp
        (((hf.sub continuous_const).pow 2).intervalIntegrable _ _))
    rw [setLIntegral_congr_fun (g := fun x => ENNReal.ofReal
      ((f x - (prim f r - prim f l) / (r - l)) ^ 2)) (cell_meas q i)
      fun x hx => by simp only; rw [e1 x hx, sub_sq_comm], cell_eq hq,
      ← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal h.deriv_sq.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg q)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := line_bias_le h hlr.le
    rw [SharpRisk.bias, hr] at this
    rw [setIntegral_Ico_eq hlr.le, setIntegral_Ico_eq hlr.le, hr]
    exact this
  rw [← cell_sum q, ENNReal.ofReal_mul (sq_nonneg q), ofReal_integral_eq_lintegral_ofReal h.deriv_sq
    (ae_of_all _ fun _ => sq_nonneg _), ← cell_sum q (fun x => ENNReal.ofReal (deriv f x ^ 2)),
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum hc

/-- A rational length between n^{-1/3}/2 and n^{-1/3}. -/
def gridWidth (n : ℕ) : ℚ := 1 / (⌈cbrt n⌉₊ : ℚ)

theorem gridWidth_spec (hn : 1 ≤ n) : 0 < (gridWidth n : ℝ) ∧ (gridWidth n : ℝ) ≤ 1 / cbrt n ∧
    1 / (gridWidth n : ℝ) ≤ 2 * cbrt n := by
  have hT := FrequencyRule.cbrt_ge_one hn
  have h1 : cbrt n ≤ ⌈cbrt n⌉₊ := Nat.le_ceil _
  have h2 : (⌈cbrt n⌉₊ : ℝ) < cbrt n + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : (gridWidth n : ℝ) = 1 / (⌈cbrt n⌉₊ : ℝ) := by unfold gridWidth; push_cast; rfl
  have h4 : (0:ℝ) < ⌈cbrt n⌉₊ := by linarith
  rw [h3, one_div_one_div]
  exact ⟨by positivity, by gcongr, by linarith⟩

/-- **The second moment of the loss of equal bins.** -/
theorem grid_second (h : LineH1 f) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ n : ℕ, 2 ≤ n →
    Integrable (fun X : Fin n → ℝ => cbrt n ^ 4 * lineLoss f X (cellBins (gridWidth n : ℝ) X) ^ 2)
      (sampleLaw n (tailLaw f)) ∧
    ∫ X : Fin n → ℝ, cbrt n ^ 4 * lineLoss f X (cellBins (gridWidth n : ℝ) X) ^ 2
      ∂sampleLaw n (tailLaw f) ≤ Y := by
  have := h.density.prob
  set P := tailLaw f
  set J := ∫ x, deriv f x ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  set F := 1 + ((∫ y, f y ^ 2) + J) / 2
  have hF : 0 ≤ F := (abs_nonneg _).trans ((lineH1_pair h).bound 0)
  set E := KerData.errConst F 1 2 (∫ x, f x ^ 2)
  have hG : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ E := by simp only [E, KerData.errConst]; positivity
  refine ⟨2 * (J + 2) ^ 2 + 2 * (E * (J + 2)), by positivity, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hT := FrequencyRule.cbrt_ge_one hn1
  obtain ⟨q0, q1, q2⟩ := gridWidth_spec hn1
  set q : ℝ := (gridWidth n : ℝ)
  have hc := FrequencyRule.cbrt_cube n
  set T := cbrt n
  have hT0 : 0 < T := by linarith
  have hK := cell_setup h q0
  have hD : 1 / q ≤ 2 * n := by
    rw [hc]; exact q2.trans (by gcongr; exact le_self_pow₀ hT (by norm_num))
  obtain ⟨a1, a2⟩ := hK.error_sq_le hn hD
  set G := genRisk volume P f (cellKernel q) n
  have hG0 : 0 ≤ G := KerSetup.genRisk_nonneg n
  have hG1 : T ^ 2 * G ≤ J + 2 := by
    have b1 := cell_bias h q0
    have b2 := hK.colVar_le.trans q2
    have b3 : q ^ 2 ≤ (1 / T) ^ 2 := by gcongr
    have b4 : G ≤ (1 / T) ^ 2 * J + 2 * T / T ^ 3 := by
      refine add_le_add (b1.trans (mul_le_mul_of_nonneg_right b3 hJ)) ?_
      rw [hc]; gcongr
    refine (mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ T ^ 2)).trans (le_of_eq ?_)
    field_simp
  have hL (X : Fin n → ℝ) : lineLoss f X (cellBins q X) = genLoss volume f (cellKernel q) X := by
    simp only [lineLoss, cell_histogram q0]; rfl
  have m1 : MemLp (genLoss (n := n) volume f (cellKernel q)) 2 (Measure.pi fun _ => P) :=
    ((memLp_const G).add hK.lossErr_memLp).ae_eq
      ((hK.loss_eq (n := n) (by omega)).mono fun X hX => hX.symm)
  have i0 : Integrable (fun X : Fin n → ℝ => T ^ 4 * lineLoss f X (cellBins q X) ^ 2)
      (sampleLaw n P) := by
    simp only [hL]; exact m1.integrable_sq.const_mul _
  refine ⟨i0, ?_⟩
  have i1 : Integrable (fun X : Fin n → ℝ => 2 * T ^ 4 * G ^ 2 + 2 * T ^ 4 *
      ((genScore volume P f (cellKernel q) X - G) ^ 2 + (genLoss volume f (cellKernel q) X - G) ^ 2))
      (sampleLaw n P) := (integrable_const _).add (a1.const_mul _)
  have : IsProbabilityMeasure (sampleLaw n P) := by unfold sampleLaw; infer_instance
  refine (integral_mono i0 i1 fun X => ?_).trans ?_
  · dsimp only
    rw [hL]
    set l := genLoss volume f (cellKernel q) X
    have h1 : l ^ 2 ≤ 2 * G ^ 2 + 2 * ((genScore volume P f (cellKernel q) X - G) ^ 2 + (l - G) ^ 2) := by
      nlinarith [sq_nonneg (l - 2 * G), sq_nonneg (genScore volume P f (cellKernel q) X - G)]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T ^ 4)
    linarith
  rw [integral_add (integrable_const _) (a1.const_mul _), integral_const,
    probReal_univ, one_smul]
  have c1 : 2 * T ^ 4 * G ^ 2 ≤ 2 * (J + 2) ^ 2 := by
    have : (T ^ 2 * G) ^ 2 ≤ (J + 2) ^ 2 := pow_le_pow_left₀ (by positivity) hG1 2
    calc _ = 2 * (T ^ 2 * G) ^ 2 := by ring
      _ ≤ _ := by linarith
  have c2 : 2 * T ^ 4 * (E * G / n) ≤ 2 * (E * (J + 2)) := by
    have e : 2 * T ^ 4 * (E * G / n) = 2 * E * (T ^ 2 * G) / T := by rw [hc]; field_simp
    rw [e]
    refine (div_le_self (by positivity) hT).trans ?_
    calc _ ≤ 2 * E * (J + 2) := by gcongr
      _ = _ := by ring
  rw [integral_const_mul]
  exact add_le_add c1 ((mul_le_mul_of_nonneg_left a2 (by positivity)).trans c2)

end OracleCount.LineSlope
