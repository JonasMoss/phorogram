module

public import AlmostSure.Sequence
public import GeneralPilot.PairMoment
public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic

/-! # A maximal inequality along one infinite sample

Let s n be a function of the first n observations such that the mean of s (n+1) over the last
observation is s n. The squares form a submartingale, so Doob's inequality bounds the probability
that |s n| is large for some n ≤ N by the second moment of s N. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.SplineSure
open AlmostSure GeneralPilot

variable {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ}

/-- The sample X with one more observation x. -/
def app (X : Fin n → ℝ) (x : ℝ) : Fin (n+1) → ℝ :=
  (Fin.last n).insertNth (α := fun _ => ℝ) x X

@[simp] theorem app_last (X : Fin n → ℝ) (x : ℝ) : app X x (Fin.last n) = x :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _

@[simp] theorem app_castSucc (X : Fin n → ℝ) (x : ℝ) (i : Fin n) : app X x i.castSucc = X i := by
  rw [← Fin.succAbove_last_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ _

/-- The law of a sample of size n+1 is a product. -/
theorem app_law : MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => app z.2 z.1)
    (P.prod (Measure.pi fun _ => P)) (Measure.pi fun _ => P) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) (Fin.last n)).symm

theorem first_app (ω : ℕ → ℝ) : app (first n ω) (ω n) = first (n+1) ω := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [app_last]; rfl
  · rw [app_castSucc]; rfl

/-- The information in the first n observations. -/
def past : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq n := MeasurableSpace.comap (first n) inferInstance
  mono' := by
    intro n m hnm
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro s hs
    refine ⟨(fun (X : Fin m → ℝ) (i : Fin n) => X ⟨i, i.isLt.trans_le hnm⟩) ⁻¹' s, ?_, rfl⟩
    exact (Measurable.of_eval fun i => measurable_pi_apply _) hs
  le' n := (measurable_first n).comap_le

/-- A martingale that is a function of the first n observations. -/
structure Walk (P : Measure ℝ) (s : ∀ n : ℕ, (Fin n → ℝ) → ℝ) : Prop where
  meas : ∀ n, Measurable (s n)
  sq : ∀ n, MemLp (s n) 2 (Measure.pi fun _ : Fin n => P)
  step : ∀ n, ∀ᵐ X ∂(Measure.pi fun _ : Fin n => P), ∫ x, s (n+1) (app X x) ∂P = s n X

theorem first_pres (n : ℕ) : MeasurePreserving (first n) (Measure.infinitePi fun _ : ℕ => P)
    (Measure.pi fun _ => P) := ⟨measurable_first n, first_law P n⟩

/-- The squares of a walk do not decrease in mean on events of the past. -/
theorem Walk.step_le {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (h : Walk P s) (n : ℕ) {E : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) :
    ∫ ω in first n ⁻¹' E, s n (first n ω) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      ∫ ω in first n ⁻¹' E, s (n+1) (first (n+1) ω) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) := by
  let E' : Set (Fin (n+1) → ℝ) := (fun Y i => Y (Fin.castSucc i)) ⁻¹' E
  have hE' : MeasurableSet E' := (Measurable.of_eval fun i => measurable_pi_apply _) hE
  have e : first n ⁻¹' E = first (n+1) ⁻¹' E' := rfl
  rw [← integral_indicator (measurable_first n hE)]
  conv_rhs => rw [e, ← integral_indicator (measurable_first (n+1) hE')]
  have i1 : Integrable (E.indicator fun X => s n X ^ 2) (Measure.pi fun _ => P) :=
    (h.sq n).integrable_sq.indicator hE
  have i2 : Integrable (E'.indicator fun X => s (n+1) X ^ 2) (Measure.pi fun _ => P) :=
    (h.sq (n+1)).integrable_sq.indicator hE'
  have e1 : ∫ ω, (first n ⁻¹' E).indicator (fun ω => s n (first n ω) ^ 2) ω
      ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ X, E.indicator (fun X => s n X ^ 2) X ∂(Measure.pi fun _ => P) := by
    rw [← (first_pres (P := P) n).map_eq, integral_map (measurable_first n).aemeasurable
      (by rw [(first_pres n).map_eq]; exact i1.aestronglyMeasurable)]
    rfl
  have e2 : ∫ ω, (first (n+1) ⁻¹' E').indicator (fun ω => s (n+1) (first (n+1) ω) ^ 2) ω
      ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ X, E'.indicator (fun X => s (n+1) X ^ 2) X ∂(Measure.pi fun _ => P) := by
    rw [← (first_pres (P := P) (n+1)).map_eq, integral_map (measurable_first (n+1)).aemeasurable
      (by rw [(first_pres (n+1)).map_eq]; exact i2.aestronglyMeasurable)]
    rfl
  rw [e1, e2]
  have i3 : Integrable (fun z : ℝ × (Fin n → ℝ) => E'.indicator (fun X => s (n+1) X ^ 2)
      (app z.2 z.1)) (P.prod (Measure.pi fun _ => P)) := app_law.integrable_comp_of_integrable i2
  have i4 : Integrable (fun z : ℝ × (Fin n → ℝ) => s (n+1) (app z.2 z.1) ^ 2)
      (P.prod (Measure.pi fun _ => P)) :=
    app_law.integrable_comp_of_integrable (h.sq (n+1)).integrable_sq
  have e3 : ∫ X, E'.indicator (fun X => s (n+1) X ^ 2) X ∂(Measure.pi fun _ => P) =
      ∫ z : ℝ × (Fin n → ℝ), E'.indicator (fun X => s (n+1) X ^ 2) (app z.2 z.1)
        ∂(P.prod (Measure.pi fun _ => P)) := by
    rw [← (app_law (P := P) (n := n)).map_eq, integral_map
      (app_law (P := P)).measurable.aemeasurable
      (by rw [app_law.map_eq]; exact i2.aestronglyMeasurable)]
  rw [e3, integral_prod_symm _ i3]
  refine integral_mono_ae i1 i3.integral_prod_right ?_
  filter_upwards [h.step n, i4.prod_left_ae] with X h2 h3
  by_cases hX : X ∈ E
  · have hX' (x : ℝ) : app X x ∈ E' := by
      change (fun i => app X x (Fin.castSucc i)) ∈ E
      simpa only [app_castSucc] using hX
    simp only [indicator_of_mem hX, indicator_of_mem (hX' _)]
    rw [← h2]
    have hm : AEStronglyMeasurable (fun x => s (n+1) (app X x)) P :=
      ((h.meas (n+1)).comp ((app_law (P := P)).measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    have h4 := variance_nonneg (fun x => s (n+1) (app X x)) P
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hm).mpr h3)] at h4
    simpa only [Pi.pow_apply, sub_nonneg] using h4
  · rw [indicator_of_notMem hX]
    exact integral_nonneg fun x => indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- **Doob's inequality**: |s n| ≥ l for some n ≤ N has probability at most E (s N)² / l². -/
theorem Walk.max_le {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (h : Walk P s) (N : ℕ) {l : ℝ} (hl : 0 < l) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | ∃ n ≤ N, l ≤ |s n (first n ω)|} ≤
      (∫ X, s N X ^ 2 ∂(Measure.pi fun _ : Fin N => P)) / l ^ 2 := by
  set Q := Measure.infinitePi fun _ : ℕ => P
  have hi (n : ℕ) : Integrable (fun ω => s n (first n ω) ^ 2) Q :=
    (first_pres n).integrable_comp_of_integrable (h.sq n).integrable_sq
  have hsub : Submartingale (fun n ω => s n (first n ω) ^ 2) past Q := by
    refine submartingale_of_setIntegral_le_succ (fun n => ?_) hi fun n E hE => ?_
    · have : Measurable[past n] (first n) := comap_measurable _
      exact (((h.meas n).comp this).pow_const 2).stronglyMeasurable
    · obtain ⟨E', hE', rfl⟩ := hE
      exact h.step_le n hE'
  let r : ℝ≥0 := ⟨l^2, sq_nonneg l⟩
  have h1 := maximal_ineq hsub (fun n ω => sq_nonneg _) (ε := r) N
  set A := {ω | (r:ℝ) ≤ (Finset.range (N+1)).sup' Finset.nonempty_range_add_one
    fun k => s k (first k ω) ^ 2}
  have h2 : {ω | ∃ n ≤ N, l ≤ |s n (first n ω)|} ⊆ A := by
    rintro ω ⟨n, hn, h3⟩
    refine le_trans ?_ (Finset.le_sup' (fun k => s k (first k ω) ^ 2)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
    change l^2 ≤ _
    rw [← sq_abs (s n _)]
    exact pow_le_pow_left₀ hl.le h3 2
  have h3 : ∫ ω in A, s N (first N ω) ^ 2 ∂Q ≤ ∫ X, s N X ^ 2 ∂(Measure.pi fun _ : Fin N => P) := by
    refine (setIntegral_le_integral (hi N) (ae_of_all _ fun ω => sq_nonneg _)).trans_eq ?_
    rw [← (first_pres (P := P) N).map_eq, integral_map (measurable_first N).aemeasurable
      (by rw [(first_pres N).map_eq]; exact (h.sq N).integrable_sq.aestronglyMeasurable)]
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (measureReal_mono h2) (sq_nonneg l)).trans
    (le_trans ?_ h3)
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg _)] at h4
  rw [mul_comm]
  exact h4

end OracleCount.SplineSure
