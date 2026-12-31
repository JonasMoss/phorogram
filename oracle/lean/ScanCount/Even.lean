import ScanCount.Fourth
import ScanCount.Facts
import CountCurve.Sizes
import SharpRisk.MassVar
import Mathlib.Tactic

/-! # Equal bins: the mean and the lower deviation of the squared error, and the cross term -/

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber
open Penalised.Extreme (PrefixBudget)
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain minus)
open CountCurve (evenCuts evenCuts_wide evenCuts_len)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n k : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w a b z : ℝ}

/-- A function on a bin, 0 elsewhere. -/
def on (ψ : ℝ → ℝ) (z : ℝ) (e : ℝ × ℝ) : ℝ := if e.1 ≤ z ∧ z < e.2 then ψ z else 0

theorem on_meas {ψ : ℝ → ℝ} (hψ : Continuous ψ) (e : ℝ × ℝ) : Measurable fun z => on ψ z e :=
  Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) hψ.measurable measurable_const

theorem Reg.on_int (h : Reg f g c F K) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {e : ℝ × ℝ} (h0 : 0 ≤ e.1)
    (h2 : e.2 ≤ 1) : Integrable (fun z => on ψ z e) (densLaw f) := by
  have := h.dens.prob
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ.continuousOn (s := Icc (0:ℝ) 1))
  refine Integrable.of_bound (on_meas hψ e).aestronglyMeasurable (max M 0) (ae_of_all _ fun z => ?_)
  unfold on
  split_ifs with h'
  · exact (hM z ⟨h0.trans h'.1, h'.2.le.trans h2⟩).trans (le_max_left _ _)
  · simp

theorem Reg.on_mean (h : Reg f g c F K) (ψ : ℝ → ℝ) {e : ℝ × ℝ} (h0 : 0 ≤ e.1)
    (h1 : e.1 ≤ e.2) (h2 : e.2 ≤ 1) : ∫ z, on ψ z e ∂densLaw f = ∫ x in e.1..e.2, f x*ψ x := by
  rw [law_mean h.dens.cont fun x hx => h.c_pos.le.trans (h.low x hx), intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le h1, ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  have e1 : (fun x => f x*on ψ x e) = (Ico e.1 e.2).indicator fun x => f x*ψ x := by
    funext x; simp only [on, indicator, mem_Ico]; split_ifs <;> simp
  rw [e1, setIntegral_indicator measurableSet_Ico]
  congr 2
  ext x; simp only [mem_inter_iff, mem_Ico]
  exact ⟨fun h => h.2, fun h => ⟨⟨h0.trans h.1, h.2.trans_le h2⟩, h⟩⟩

/-- The mean of a sum over a list. -/
theorem int_total {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → ℝ × ℝ → ℝ} :
    ∀ l : List (ℝ × ℝ), (∀ e ∈ l, Integrable (fun x => G x e) μ) →
      Integrable (fun x => ShortBins.total (G x) l) μ ∧
        ∫ x, ShortBins.total (G x) l ∂μ = ShortBins.total (fun e => ∫ x, G x e ∂μ) l
  | [], _ => by simp [ShortBins.total]
  | e :: l, h => by
    obtain ⟨h1, h2⟩ := int_total l fun e' he => h e' (List.mem_cons_of_mem _ he)
    have h0 := h e List.mem_cons_self
    simp only [ShortBins.total_cons]
    exact ⟨h0.add h1, by rw [integral_add h0 h1, h2]⟩

/-- The local error of the density on the bins of a list. -/
def loc (f : ℝ → ℝ) (l : List (ℝ × ℝ)) (z : ℝ) : ℝ := ShortBins.total (fun e => on (fun x => f x - avg f e) z e) l

theorem loc_sq (h : Chain w a b l) (hw : 0 < w) :
    (z < a → loc f l z = 0 ∧ ShortBins.total (fun e => on (fun x => (f x - avg f e)^2) z e) l = 0) ∧
      loc f l z^2 = ShortBins.total (fun e => on (fun x => (f x - avg f e)^2) z e) l := by
  induction h with
  | nil a => simp [loc, ShortBins.total]
  | @cons a r b l h t ih =>
    obtain ⟨i1, i2⟩ := ih
    simp only [loc, ShortBins.total_cons, on] at i1 i2 ⊢
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨j1, j2⟩ := i1 (by linarith)
      rw [j1, j2, ite_eq_right (fun h' => absurd h'.1 hz.not_ge), ite_eq_right (fun h' => absurd h'.1 hz.not_ge)]
      simp
    · by_cases hz : a ≤ z ∧ z < r
      · obtain ⟨j1, j2⟩ := i1 hz.2
        rw [j1, j2, ite_eq_left hz, ite_eq_left hz]; ring
      · rw [ite_eq_right hz, ite_eq_right hz, zero_add, zero_add]; exact i2

theorem cen_loc (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ) : ∀ l : List (ℝ × ℝ), ShortBins.total (cen f X) l =
    (∑ i, loc f l (X i))/n - ShortBins.total (fun e => ∫ x in e.1..e.2, f x*(f x - avg f e)) l
  | [] => by simp [loc, ShortBins.total]
  | e :: l => by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have ih := cen_loc hf hn X l
    have h1 : cen f X e = (∑ i, on (fun x => f x - avg f e) (X i) e)/n - ∫ x in e.1..e.2, f x*(f x - avg f e) := by
      have e1 : ∫ x in e.1..e.2, f x*(f x - avg f e) = (∫ x in e.1..e.2, f x*f x) -
          avg f e*(prim f e.2 - prim f e.1) := by
        rw [prim_sub hf, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
        refine intervalIntegral.integral_congr fun x _ => ?_
        ring
      have e2 : ∑ i, on (fun x => f x - avg f e) (X i) e = (∑ i, if e.1 ≤ X i ∧ X i < e.2 then f (X i) else 0) -
          avg f e*∑ i, (if e.1 ≤ X i ∧ X i < e.2 then (1:ℝ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold on; split_ifs <;> ring
      rw [e1, e2]
      simp only [cen, lin, Penalised.Extreme.Fast.localTerm, massErr, sampleMass]
      field_simp; ring
    have h2 : ∑ i, loc f (e :: l) (X i) = ∑ i, on (fun x => f x - avg f e) (X i) e + ∑ i, loc f l (X i) := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [ShortBins.total_cons, ShortBins.total_cons, h1, ih, h2]; ring

/-- **The cross term of a fixed partition.** -/
theorem Reg.cen_second (h : Reg f g c F K) (hn : 0 < n) (hw : 0 < w) (hl : Chain w 0 1 l) :
    Integrable (fun X => |ShortBins.total (cen f X) l|) (sampleLaw f n) ∧
    (∫ X, |ShortBins.total (cen f X) l| ∂sampleLaw f n)^2 ≤ F/n*ShortBins.total (ShortBins.bias f) l := by
  have hprob := h.dens.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF := h.F_pos
  have hcf := h.dens.cont
  have hin := Chain.mem hl hw
  have hLm : Measurable (loc f l) := by
    have : ∀ l : List (ℝ × ℝ), Measurable (loc f l) := fun l => by
      induction l with
      | nil => exact measurable_const
      | cons e l ih => exact (on_meas (by fun_prop) e).add ih
    exact this l
  obtain ⟨s1, s2⟩ := int_total (μ := densLaw f) (G := fun z e => on (fun x => (f x - avg f e)^2) z e) l
    fun e he => h.on_int (by fun_prop) (hin e he).1 (hin e he).2.2
  obtain ⟨m1, m2⟩ := int_total (μ := densLaw f) (G := fun z e => on (fun x => f x - avg f e) z e) l
    fun e he => h.on_int (by fun_prop) (hin e he).1 (hin e he).2.2
  have hsq : (fun z => loc f l z^2) = fun z => ShortBins.total (fun e => on (fun x => (f x - avg f e)^2) z e) l :=
    funext fun z => (loc_sq hl hw).2
  have hL2 : MemLp (loc f l) 2 (densLaw f) := (memLp_two_iff_integrable_sq hLm.aestronglyMeasurable).mpr (by
    rw [hsq]; exact s1)
  have hq : ∫ z, loc f l z^2 ∂densLaw f ≤ F*ShortBins.total (ShortBins.bias f) l := by
    rw [hsq, s2, ← total_mul]
    refine total_mono fun e he => ?_
    obtain ⟨q1, q2, q3⟩ := hin e he
    have q4 : e.1 ≤ e.2 := by linarith
    rw [h.on_mean _ q1 q4 q3]
    simp only [ShortBins.bias, SharpRisk.bias, avg]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on q4 (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (h.high x ⟨q1.trans hx.1, hx.2.trans q3⟩) (sq_nonneg _)
  set m := ∫ z, loc f l z ∂densLaw f with hm
  have hm' : ShortBins.total (fun e => ∫ x in e.1..e.2, f x*(f x - avg f e)) l = m := by
    rw [hm]
    change _ = ∫ z, ShortBins.total (fun e => on (fun x => f x - avg f e) z e) l ∂densLaw f
    rw [m2]
    refine le_antisymm (total_mono fun e he => ?_) (total_mono fun e he => ?_) <;>
    · obtain ⟨q1, q2, q3⟩ := hin e he
      rw [h.on_mean _ q1 (by linarith) q3]
  have hLp (i : Fin n) : MemLp (fun X : Fin n → ℝ => loc f l (X i)) 2 (sampleLaw f n) :=
    hL2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => densLaw f) i)
  have hLs : MemLp (∑ i, fun X : Fin n → ℝ => loc f l (X i)) 2 (sampleLaw f n) :=
    memLp_finsetSum' _ fun i _ => hLp i
  have hv := variance_sum_pi (μ := fun _ : Fin n => densLaw f) (X := fun _ => loc f l) fun _ => hL2
  have hmean : (∫ X, (∑ i, fun X : Fin n → ℝ => loc f l (X i)) X ∂sampleLaw f n) = n*m := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hLp i).integrable (by norm_num)]
    have : ∀ i : Fin n, ∫ X : Fin n → ℝ, loc f l (X i) ∂sampleLaw f n = m := fun i => by
      have h1 := measurePreserving_eval (fun _ : Fin n => densLaw f) i
      rw [hm]
      conv_rhs => rw [← h1.map_eq]
      rw [integral_map h1.measurable.aemeasurable hLm.aestronglyMeasurable]; rfl
    simp [this]
  set S := ∑ i, fun X : Fin n → ℝ => loc f l (X i) with hS
  have hform : ∀ X, ShortBins.total (cen f X) l = (S X - n*m)/n := fun X => by
    rw [cen_loc hcf hn X l, hm', hS, Finset.sum_apply]; field_simp
  have hW2 : MemLp (fun X => ShortBins.total (cen f X) l) 2 (sampleLaw f n) := by
    simp only [hform, div_eq_mul_inv]
    exact (hLs.sub (memLp_const _)).mul_const _
  have hvar : ∫ X, (S X - n*m)^2 ∂sampleLaw f n ≤ n*(F*ShortBins.total (ShortBins.bias f) l) := by
    have e1 := variance_eq_integral hLs.aestronglyMeasurable.aemeasurable (μ := sampleLaw f n)
    rw [hmean] at e1
    rw [← e1]
    refine hv.trans_le ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
    refine le_trans ?_ hq
    have := variance_le_expectation_sq (μ := densLaw f) hLm.aestronglyMeasurable
    simpa using this
  refine ⟨(hW2.integrable (by norm_num)).abs, ?_⟩
  have h1 : (∫ X, |ShortBins.total (cen f X) l| ∂sampleLaw f n)^2 ≤
      ∫ X, |ShortBins.total (cen f X) l|^2 ∂sampleLaw f n := by
    have := variance_nonneg (fun X => |ShortBins.total (cen f X) l|) (sampleLaw f n)
    have hW3 : MemLp (fun X => |ShortBins.total (cen f X) l|) 2 (sampleLaw f n) := hW2.abs
    rw [variance_eq_sub hW3] at this
    simpa using this
  refine h1.trans ?_
  have e3 : ∀ X, |ShortBins.total (cen f X) l|^2 = 1/(n:ℝ)^2*(S X - n*m)^2 := fun X => by
    rw [sq_abs, hform]; ring
  simp only [e3]
  rw [integral_const_mul]
  calc _ ≤ 1/(n:ℝ)^2*(n*(F*ShortBins.total (ShortBins.bias f) l)) := by gcongr
    _ = _ := by field_simp

end OracleCount.ScanCount
