module
public import Penalised.Secant
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Expected optimism and subsample calibration. See oracle/notes/count-optimism.md. -/
open MeasureTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC

/-- Predictive contrast on a fresh block, for the fit trained on x. -/
def validation {X Y : Type*} (m : ℕ) (score : X → Y → ℝ) (x : X) (y : Fin m → Y) :=
  (∑ i, score x (y i)) / m

/-- Exact mean of the subsample versus full-data correction. The data used
to fit are x, with training contrast train x. The independent remaining m
observations enter the full contrast with weight 1-r. -/
theorem overlap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) (r : ℝ) (train : X → ℝ) (score : X → Y → ℝ)
    (ht : Integrable train μ) (hs : ∀ᵐ x ∂μ, Integrable (score x) ν)
    (hv : Integrable (fun z : X × (Fin m → Y) => validation m score z.1 z.2)
      (μ.prod (Measure.pi fun _ : Fin m => ν))) :
    (∫ z : X × (Fin m → Y), (r * train z.1 + (1-r) * validation m score z.1 z.2)
        - train z.1 ∂μ.prod (Measure.pi fun _ : Fin m => ν)) =
      (1-r) * ((∫ x, ∫ y, score x y ∂ν ∂μ) - ∫ x, train x ∂μ) := by
  let ρ := Measure.pi fun _ : Fin m => ν
  have hval : (∫ z : X × (Fin m → Y), validation m score z.1 z.2 ∂μ.prod ρ) =
      ∫ x, ∫ y, score x y ∂ν ∂μ := by
    rw [integral_prod _ hv]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    have hp (i : Fin m) := measurePreserving_eval (fun _ : Fin m => ν) i
    have he (i : Fin m) : (∫ y, score x (y i) ∂ρ) = ∫ y, score x y ∂ν := by
      have h := hx.aestronglyMeasurable
      rw [← (hp i).map_eq] at h
      exact (integral_map (hp i).measurable.aemeasurable h).symm.trans
        (by rw [(hp i).map_eq])
    unfold validation
    rw [integral_div, integral_finsetSum (f := fun i (y : Fin m → Y) => score x (y i)) _ (fun i _ => (hp i).integrable_comp_of_integrable hx)]
    change (∑ i, ∫ y, score x (y i) ∂ρ) / m = _
    simp_rw [he]
    simp [nsmul_eq_mul]
    field_simp
  have hi := ht.comp_fst ρ
  erw [integral_sub ((hi.const_mul r).add (hv.const_mul (1-r))) hi,
    integral_add (hi.const_mul r) (hv.const_mul (1-r)), integral_const_mul,
    integral_const_mul, hval, integral_fun_fst, probReal_univ, one_smul]
  ring

/-- The tilt charges population excess risk. F is the expected scaled
minimum relative to the fixed population optimiser. A and B are the
scaled expected excess risk and training improvement. The transfer needs
only expected values of optima, not moment convergence of argmaxes. -/
theorem cube_root_correction {F : ℕ → ℝ → ℝ} {A B d : ℕ → ℝ} {C : ℝ}
    (hv : ∀ q : ℝ, |q| ≤ 1/2 →
      Tendsto (fun n => F n q) atTop (𝓝 (-C * (1 + q) ^ (-1/3 : ℝ))))
    (hd : Tendsto d atTop (𝓝 0))
    (hfit : ∀ n, F n 0 ≤ -B n ∧ -B n ≤ F n 0 + d n)
    (htest : ∀ n (q : ℝ), |q| ≤ 1/2 → F n q ≤ -B n + q * A n) :
    Tendsto A atTop (𝓝 (C/3)) ∧ Tendsto B atTop (𝓝 C) ∧
    Tendsto (fun n => A n + B n) atTop (𝓝 (4*C/3)) := by
  have hder : HasDerivAt (fun q : ℝ => -C * (1+q) ^ (-1/3 : ℝ)) (C/3) 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const
      (p := (-1/3:ℝ)) (Or.inl (by norm_num))).const_mul (-C)
    convert h using 1
    norm_num
    ring
  have ha := Penalised.Local.secant_limit hv hder hd
    (L := A) fun n q hq => (htest n q hq).trans (add_le_add_left (hfit n).2 _)
  have hz : Tendsto (fun n => F n 0) atTop (𝓝 (-C)) := by
    simpa using hv 0 (by norm_num)
  have hb : Tendsto B atTop (𝓝 C) := by
    have h : Tendsto (fun n => -B n) atTop (𝓝 (-C)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hz (by simpa using hz.add hd)
        (fun n => (hfit n).1) (fun n => (hfit n).2)
    simpa using h.neg
  exact ⟨ha,hb,by convert ha.add hb using 2; ring⟩

end OracleCount.HistogramAIC
