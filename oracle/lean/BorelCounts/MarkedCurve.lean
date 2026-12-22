module

public import BorelCounts.Closure
public import BorelCounts.Contact
public import BorelCounts.BlockCompare
public import BorelCounts.TubeTime
import Mathlib.Tactic

/-! The fitted curve of a marked minimizer for `f(x) = 1/2 + x`, in the form used by the
block argument. Its consecutive knot ranks give the occupied bin sizes. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {n N : ℕ} {X : Fin n → ℝ} {B : Bins} {σ : ℝ → Bool} {T : ℝ}

/-! Ranks of a weakly increasing list. -/

theorem image_range_succ (c : ℕ → ℤ) (N : ℕ) :
    (Finset.range (N + 1 + 1)).image c = insert (c (N + 1)) ((Finset.range (N + 1)).image c) := by
  rw [Finset.range_add_one, Finset.image_insert]

theorem ranks_gaps {c : ℕ → ℤ} (hc : Monotone c) {k : ℤ} (hk : k ≠ 0) (N : ℕ) :
    setGaps k ((Finset.range (N + 1)).image c) =
      ∑ i ∈ Finset.range N, if c (i + 1) - c i = k then 1 else 0 := by
  induction N with
  | zero => simp [setGaps]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, image_range_succ]
    have hm : c N ∈ (Finset.range (N + 1)).image c := Finset.mem_image_of_mem _ (by simp)
    have hmax : ∀ a ∈ (Finset.range (N + 1)).image c, a ≤ c N := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rcases (hc (Nat.le_succ N)).eq_or_lt with h | h
    · rw [Nat.succ_eq_add_one] at h
      rw [← h, Finset.insert_eq_of_mem hm, sub_self, ite_eq_right hk.symm, add_zero]
    · exact setGaps_insert_max hm hmax h

theorem ranks_card {c : ℕ → ℤ} (hc : Monotone c) (N : ℕ) :
    ((Finset.range (N + 1)).image c).card =
      (∑ i ∈ Finset.range N, if c i < c (i + 1) then 1 else 0) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, image_range_succ]
    rcases (hc (Nat.le_succ N)).eq_or_lt with h | h
    · rw [Nat.succ_eq_add_one] at h
      rw [← h, Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ (by simp)), ih]
      simp
    · have hnot : c (N + 1) ∉ (Finset.range (N + 1)).image c := by
        intro ha
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ha
        have := hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        exact (h.trans_le (he ▸ this)).false
      rw [Finset.card_insert_of_notMem hnot, ih, ite_eq_left h]

/-! The inverse of `F(x) = (x + x²)/2`. -/

def cdfInv (y : ℝ) : ℝ := (√(1 + 8 * y) - 1) / 2

theorem continuous_cdfInv : Continuous cdfInv := by unfold cdfInv; fun_prop

theorem monotone_cdfInv : Monotone cdfInv := fun a b h => by
  unfold cdfInv
  have := Real.sqrt_le_sqrt (show 1 + 8 * a ≤ 1 + 8 * b by linarith)
  linarith

theorem cdfInv_cdf {x : ℝ} (hx : 0 ≤ x) : cdfInv (cdf x) = x := by
  unfold cdfInv cdf
  rw [show 1 + 8 * ((x + x ^ 2) / 2) = (2 * x + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

theorem cdf_cdfInv {y : ℝ} (hy : 0 ≤ y) : cdf (cdfInv y) = y := by
  unfold cdfInv cdf
  have := Real.sq_sqrt (show 0 ≤ 1 + 8 * y by linarith)
  linear_combination this / 8

theorem cdfInv_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : cdfInv y ∈ Icc (0 : ℝ) 1 := by
  have h0 : cdfInv 0 = 0 := by simp [cdfInv]
  have h1 : cdfInv 1 = 1 := by
    have : cdf 1 = 1 := by norm_num [cdf]
    rw [← this, cdfInv_cdf zero_le_one, this]
  exact ⟨h0 ▸ monotone_cdfInv hy.1, h1 ▸ monotone_cdfInv hy.2⟩

/-! The fitted density and distribution function. -/

def markedHist (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) : ℝ → ℝ :=
  stepFun B fun e => markedMass X σ e / (e.2 - e.1)

def markedCurve (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, markedHist X σ B s

theorem markedHist_integrable (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) (a b : ℝ) :
    IntervalIntegrable (markedHist X σ B) volume a b := by
  refine (intervalIntegrable_const (c := ∑ e ∈ B, |markedMass X σ e / (e.2 - e.1)|)).mono_fun
    (measurable_stepFun _ _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change |markedHist X σ B x| ≤ |_|
  exact (stepFun_bounded _ _ x).trans (le_abs_self _)

theorem markedHist_nonneg (h : FreePartition B) (x : ℝ) : 0 ≤ markedHist X σ B x :=
  Finset.sum_nonneg fun e he => indicator_nonneg (fun _ _ =>
    div_nonneg (markedMass_nonneg (h.proper e he).2.1) (sub_pos.mpr (h.proper e he).2.1).le) _

theorem markedCurve_continuous (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) :
    Continuous (markedCurve X σ B) :=
  intervalIntegral.continuous_primitive (markedHist_integrable X σ B) 0

theorem markedCurve_sub (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) (a b : ℝ) :
    markedCurve X σ B b - markedCurve X σ B a = ∫ s in a..b, markedHist X σ B s :=
  intervalIntegral.integral_interval_sub_left (markedHist_integrable _ _ _ _ _)
    (markedHist_integrable _ _ _ _ _)

theorem markedCurve_mono (h : FreePartition B) : Monotone (markedCurve X σ B) := fun a b hab => by
  rw [← sub_nonneg, markedCurve_sub]
  exact intervalIntegral.integral_nonneg_of_forall hab (markedHist_nonneg h)

theorem markedCurve_bin (h : FreePartition B) {e : ℝ × ℝ} (he : e ∈ B) {x : ℝ}
    (hx : x ∈ Icc e.1 e.2) : markedCurve X σ B x - markedCurve X σ B e.1 =
      (x - e.1) * (markedMass X σ e / (e.2 - e.1)) := by
  rw [markedCurve_sub, ← smul_eq_mul, ← intervalIntegral.integral_const,
    intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico
    (fun t ht => h.stepFun_eq _ he ⟨ht.1, ht.2.trans_le hx.2⟩)

theorem markedLoss_integral (h : FreePartition B) :
    IntervalIntegrable (fun z => (markedHist X σ B z - density z) ^ 2) volume 0 1 ∧
    ∫ z in (0 : ℝ)..1, (markedHist X σ B z - density z) ^ 2 = markedLoss density X σ B := by
  have hint (e : ℝ × ℝ) (he : e ∈ B) :
      IntegrableOn (fun z => (markedHist X σ B z - density z) ^ 2) (Ico e.1 e.2) volume := by
    rw [integrableOn_congr_fun (g := fun z => (density z - markedMass X σ e / (e.2 - e.1)) ^ 2)
      (fun z hz => by simp only [markedHist, h.stepFun_eq _ he hz]; ring) measurableSet_Ico,
      integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (density_squareInt.shift _ e.1 e.2).1
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      ← integrableOn_congr_set_ae Ico_ae_eq_Ioc, ← h.union_eq]
    exact integrableOn_finset_iUnion.mpr hint
  unfold markedLoss
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, ← h.union_eq,
    integral_biUnion_finset B (fun _ _ => measurableSet_Ico) h.disjoint hint]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [fitLoss, intervalIntegral.integral_of_le (h.proper e he).2.1.le,
    ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun z hz => by
    simp only [markedHist, h.stepFun_eq _ he hz]; ring

/-- Deviation of the fitted curve in probability time, scaled by `√n`. -/
def markedDev (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) (y : ℝ) : ℝ :=
  √(n : ℝ) * (markedCurve X σ B (cdfInv y) - y)

theorem markedDev_energy (h : FreePartition B) (hT : 0 < T) (hn : (n : ℝ) = T ^ 3) :
    HasEnergyOn (markedDev X σ B) 0 1 (2 * n * markedLoss density X σ B) := by
  obtain ⟨hi, hl⟩ := markedLoss_integral (X := X) (σ := σ) h
  let u : ℝ → ℝ := fun t => T ^ 2 * (markedCurve X σ B (cdfInv (t / T)) - t / T)
  have hu : HasEnergyOn u (T * cdf 0) (T * cdf 1)
      (2 * n * ∫ z in (0 : ℝ)..1, (markedHist X σ B z - density z) ^ 2) := by
    refine HasEnergyOn.of_histogram hT hn (markedHist_integrable _ _ _ _ _) hi
      (fun x hx => ?_) le_rfl zero_le_one le_rfl
    simp only [u]
    rw [mul_div_cancel_left₀ _ hT.ne', cdfInv_cdf hx.1]
    rfl
  have h₀ : cdf 0 = 0 := by norm_num [cdf]
  have h₁ : cdf 1 = 1 := by norm_num [cdf]
  rw [hl, h₀, h₁, mul_zero, mul_one] at hu
  have hu' : HasEnergyOn u 0 (0 + T) (2 * n * markedLoss density X σ B) := by simpa using hu
  have h := hu'.rescale hT 0
  convert h using 1
  ext y
  simp only [u, markedDev, zero_add, sub_zero]
  rw [mul_div_cancel_left₀ _ hT.ne', hn, show T ^ 3 = T ^ 2 * T by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le, eq_div_iff (Real.sqrt_pos.mpr hT).ne']
  linear_combination (T * (markedCurve X σ B (cdfInv y) - y)) * Real.mul_self_sqrt hT.le

/-! Transfer to the time scale `[0,n]`. -/

def scaledObs (X : Fin n → ℝ) (i : Fin n) : ℝ := n * cdf (X i)

def scaledFit (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) (t : ℝ) : ℝ :=
  n * markedCurve X σ B (cdfInv (t / n))

theorem scaledObs_lt (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (i : Fin n) : scaledObs X i < n * cdf x ↔ X i < x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [scaledObs, mul_lt_mul_iff_right₀ hn']
  exact strictMonoOn_cdf.lt_iff_lt (Ioo_subset_Icc_self (hX i)) hx

theorem scaledObs_le (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (i : Fin n) : scaledObs X i ≤ n * cdf x ↔ X i ≤ x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [scaledObs, mul_le_mul_iff_right₀ hn']
  exact strictMonoOn_cdf.le_iff_le (Ioo_subset_Icc_self (hX i)) hx

theorem countLt_scaled (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : (countLt (scaledObs X) (n * cdf x) : ℝ) = n * leftCDF X x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [leftCDF, mul_div_cancel₀ _ hn', Finset.sum_boole]
  simp only [countLt, scaledObs_lt hn hX hx]

theorem countLe_scaled (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : (countLe (scaledObs X) (n * cdf x) : ℝ) = n * rightCDF X x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [rightCDF, mul_div_cancel₀ _ hn', Finset.sum_boole]
  simp only [countLe, scaledObs_le hn hX hx]

/-- The count gap of the tube estimate, on the time scale `[0,n]`. -/
theorem markedDev_gap (hn : 0 < n) (t : ℝ) : countGap (sampleTimes n X) (markedDev X σ B) (t / n) =
      countLt (scaledObs X) t - scaledFit X σ B t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : before (sampleTimes n X) (t / n) = countLt (scaledObs X) t := by
    change (∑ i, if cdf (X i) < t / n then (1 : ℝ) else 0) = _
    rw [Finset.sum_boole]
    simp only [countLt, scaledObs, lt_div_iff₀ hn', mul_comm]
    congr!
  have h₂ : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  rw [countGap, h₁, markedDev, scaledFit]
  change (countLt (scaledObs X) t : ℝ) - n * (t / n) - √(n : ℝ) * (√(n : ℝ) * _) = _
  rw [← mul_assoc, h₂]
  ring

/-- **The data extracted from a marked minimizer.** -/
theorem MarkedMin.fitData (h : MarkedMin density X σ B) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) :
    ∃ (S : Finset ℤ) (y : ℤ → ℝ), FitData (scaledObs X) (scaledFit X σ B) S y ∧
      (∀ k : ℕ, 1 ≤ k → markedSize X σ B k = setGaps k S) ∧ markedOccupied X σ B + 1 = S.card := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨t, hm, h0, h1, hB⟩ := h.valid.exists_seq (N := B.card) le_rfl
  set N := B.card
  have htI (i : ℕ) : t i ∈ Icc (0 : ℝ) 1 :=
    ⟨h0 ▸ hm (Nat.zero_le i), h1 (max N i) (le_max_left _ _) ▸ hm (le_max_right _ _)⟩
  let c : ℕ → ℤ := fun i => if σ (t i) then countLe (scaledObs X) (n * cdf (t i))
    else countLt (scaledObs X) (n * cdf (t i))
  have hc (i : ℕ) : (c i : ℝ) = n * markedCDF X σ (t i) := by
    simp only [c, markedCDF]
    split_ifs
    · rw [← countLe_scaled hn hX (htI i)]; norm_cast
    · rw [← countLt_scaled hn hX (htI i)]; norm_cast
  have hbin (i : ℕ) (hi : i < N) (hlt : t i < t (i + 1)) : (t i, t (i + 1)) ∈ B := by
    rw [hB]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hlt⟩)
  have hcm : Monotone c := monotone_nat_of_le_succ fun i => by
    have : (c i : ℝ) ≤ c (i + 1) := by
      rw [hc, hc]
      refine mul_le_mul_of_nonneg_left ?_ hn'.le
      rcases (hm (Nat.le_succ i)).eq_or_lt with h' | h'
      · rw [h']
      · exact sub_nonneg.mp (markedMass_nonneg (X := X) (σ := σ) h')
    exact_mod_cast this
  have hcurve (i : ℕ) (hi : i ≤ N) : markedCurve X σ B (t i) = markedCDF X σ (t i) := by
    induction i with
    | zero =>
      rw [h0, markedCDF, h.zero]
      simp [markedCurve, leftCDF, fun j => not_lt.mpr (hX j).1.le]
    | succ i ih =>
      rcases (hm (Nat.le_succ i)).eq_or_lt with h' | h'
      · rw [Nat.succ_eq_add_one] at h'
        rw [← h']; exact ih (by omega)
      · have := markedCurve_bin (X := X) (σ := σ) h.valid (hbin i (by omega) h') ⟨h'.le, le_rfl⟩
        simp only at this
        rw [mul_div_cancel₀ _ (sub_pos.mpr h').ne', ih (by omega), markedMass] at this
        linarith
  let S := (Finset.range (N + 1)).image c
  let y : ℤ → ℝ := fun r => if h : ∃ i, c i = r then n * cdf (t (Nat.find h)) else 0
  have hy (r : ℤ) (hr : r ∈ S) : ∃ i ≤ N, c i = r ∧ y r = n * cdf (t i) ∧ ∀ j, c j = r → i ≤ j := by
    obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp hr
    have hex : ∃ i, c i = r := ⟨j, hjr⟩
    refine ⟨Nat.find hex, (Nat.find_min' hex hjr).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      Nat.find_spec hex, by simp only [y, dite_eq_left hex], fun j hj => Nat.find_min' hex hj⟩
  have hc1 : cdf 1 = 1 := by norm_num [cdf]
  have hc0 : cdf 0 = 0 := by norm_num [cdf]
  have hcdfI {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cdf x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← hc0]; exact strictMonoOn_cdf.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
    · rw [← hc1]; exact strictMonoOn_cdf.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
  have hfit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      scaledFit X σ B (n * cdf x) = n * markedCurve X σ B x := by
    rw [scaledFit, mul_div_cancel_left₀ _ hn'.ne', cdfInv_cdf hx.1]
  have hle_total (x : ℝ) : countLt (scaledObs X) x ≤ countLe (scaledObs X) x :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h' => le_of_lt h')
  refine ⟨S, y, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (continuous_const.mul ((markedCurve_continuous X σ B).comp
      (continuous_cdfInv.comp (continuous_id.div_const _)))).continuousOn
  · intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left (markedCurve_mono h.valid
      (monotone_cdfInv (div_le_div_of_nonneg_right hab hn'.le))) hn'.le
  · intro r hr
    obtain ⟨i, _, _, hyi, _⟩ := hy r hr
    have := hcdfI (htI i)
    rw [hyi]
    exact ⟨mul_nonneg hn'.le this.1, mul_le_of_le_one_right hn'.le this.2⟩
  · intro r hr
    obtain ⟨i, hi, hcr, hyi, _⟩ := hy r hr
    rw [hyi, hfit (htI i), hcurve i hi, ← hc, hcr]
  · intro r hr
    obtain ⟨i, _, hcr, hyi, _⟩ := hy r hr
    rw [hyi, ← hcr]
    simp only [c]
    have := hle_total (n * cdf (t i))
    split_ifs
    · exact_mod_cast this
    · exact le_rfl
  · intro r hr
    obtain ⟨i, _, hcr, hyi, _⟩ := hy r hr
    rw [hyi, ← hcr]
    simp only [c]
    have := hle_total (n * cdf (t i))
    split_ifs
    · exact le_rfl
    · exact_mod_cast this
  · intro s hs hcontact
    have hsn : s / n ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hs.1 hn'.le, (div_lt_one hn').mpr hs.2⟩
    set x := cdfInv (s / n) with hxdef
    have hxI : x ∈ Icc (0 : ℝ) 1 := cdfInv_mem ⟨hsn.1, hsn.2.le⟩
    have hxs : n * cdf x = s := by rw [hxdef, cdf_cdfInv hsn.1, mul_div_cancel₀ _ hn'.ne']
    have hx1 : x < 1 := by
      refine lt_of_le_of_ne hxI.2 fun h' => ?_
      rw [h', hc1, mul_one] at hxs
      exact hs.2.ne' hxs
    obtain ⟨i, hi, hix, hxi⟩ := exists_step h0 (h1 N le_rfl) ⟨hxI.1, hx1⟩
    have hmem := hbin i hi (hix.trans_lt hxi)
    have hA : markedFit X σ (t i) (t (i + 1)) x = markedCurve X σ B x := by
      have := markedCurve_bin (X := X) (σ := σ) h.valid hmem ⟨hix, hxi.le⟩
      simp only at this
      rw [markedFit, ← this, hcurve i hi.le]; ring
    rw [← hxs, hfit hxI, countLe_scaled hn hX hxI, mul_right_inj' hn'.ne', ← hA] at hcontact
    have hrank := h.contact_rank_linear hmem ⟨hix, hxi⟩ hcontact
    have hr : c i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    refine ⟨c i, hr, ?_, ?_⟩
    · rw [hc, hrank, ← hxs, hfit hxI, ← hcontact, hA]
    · obtain ⟨j, _, _, hyj, hmin⟩ := hy _ hr
      rw [hyj, ← hxs]
      exact mul_le_mul_of_nonneg_left (strictMonoOn_cdf.monotoneOn (htI j) hxI
        ((hm (hmin i rfl)).trans hix)) hn'.le
  · intro k hk
    have hk' : (0 : ℝ) ≠ k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      exact this.ne
    rw [ranks_gaps hcm (by exact_mod_cast (show k ≠ 0 by omega)), markedSize, Finset.card_filter]
    conv_lhs => rw [hB]
    rw [seqBins_sum hm (fun e => if (n : ℝ) * markedMass X σ e = k then 1 else 0)
      (fun x => by simp [markedMass, hk'])]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [markedMass, mul_sub, ← hc, ← hc]
    exact_mod_cast Iff.rfl
  · rw [ranks_card hcm, markedOccupied, Finset.card_filter]
    conv_lhs => rw [hB]
    rw [seqBins_sum hm (fun e => if 0 < markedMass X σ e then 1 else 0)
      (fun x => by simp [markedMass])]
    congr 1
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [markedMass, ← mul_pos_iff_of_pos_left hn', mul_sub, ← hc, ← hc, sub_pos]
    exact_mod_cast Iff.rfl

end OracleCount
