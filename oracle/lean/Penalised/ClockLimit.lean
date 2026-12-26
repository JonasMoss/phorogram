module
public import Penalised.ClockCoupling
import Mathlib.Tactic

/-! A vanishing sequence of tolerances, chosen before testing the coupling
at any fixed threshold. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem choose_errors (Q : ℕ → ℝ → Prop)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, Q n e) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 < d n ∧ Q n (d n) := by
  let S := fun n => {e | 0 < e ∧ Q n e}
  have hb (n) : BddBelow (S n) := ⟨0,fun _ he => he.1.le⟩
  have hs : ∀ᶠ n in atTop, (S n).Nonempty := by
    filter_upwards [h 1 one_pos] with n hn using ⟨1,one_pos,hn⟩
  have hh (n : ℕ) : ∃ e : ℝ, (S n).Nonempty → e ∈ S n ∧ e < sInf (S n) + 1/((n:ℝ)+1) := by
    by_cases hn : (S n).Nonempty
    · obtain ⟨e,he,he'⟩ := exists_lt_of_csInf_lt hn
        (lt_add_of_pos_right (sInf (S n)) (by positivity : 0 < 1/((n:ℝ)+1)))
      exact ⟨e,fun _ => ⟨he,he'⟩⟩
    exact ⟨0,fun h' => (hn h').elim⟩
  choose d hd using hh
  refine ⟨d,Metric.tendsto_nhds.mpr ?_,hs.mono fun n hn => (hd n hn).1⟩
  intro e he
  filter_upwards [hs,h _ (half_pos he),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos he)] with n hn hq hr
  obtain ⟨hm,hu⟩ := hd n hn
  rw [Real.dist_eq,sub_zero,abs_of_pos hm.1]
  have hl := csInf_le (hb n) (show e/2 ∈ S n from ⟨half_pos he,hq⟩)
  linarith

def pathError {n k : ℕ} (f : ℝ → ℝ) (x : Fin k → ℝ) (w : ℝ) (J : ℕ)
    (X : Fin n → ℝ) (P : Fin k → Path) :=
  w * ∑ i, ⨆ t : Icc (0:ℝ) J, |empiricalPath X (x i) w (f (x i)) t.val -
    observation (P i) (blockSlope f n (x i) w J) t.val|^2

theorem goodApprox.bound {n k J : ℕ} {f : ℝ → ℝ} {x : Fin k → ℝ} {w ε : ℝ}
    {X : Fin n → ℝ} {P : Fin k → Path} (h : goodApprox f x w J X P ε) (hw : 0 < w) :
    pathError f x w J X P ≤ ε := by
  obtain ⟨R,hR,hr⟩ := h
  let _ : Nonempty (Icc (0:ℝ) J) := ⟨⟨0,le_rfl,by positivity⟩⟩
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => ciSup_le fun t => hr i t.val t.property) hw.le).trans hR

/-- Equation (15) with a single vanishing bound on error and failure probability. -/
theorem coupling_limit {f : ℝ → ℝ} {c a : ℝ} {J : ℕ}
    {w : ℕ → ℝ} {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}
    (hf : H1Density f) (hc : 0 < c) (ha : 0 < a) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : ∀ᶠ n in atTop, (∀ i, 0 ≤ x n i) ∧ (∀ i, x n i+w n*J ≤ 1) ∧
      (∀ i, a ≤ f (x n i)) ∧ (∀ i j, i<j → x n i+w n*J ≤ x n j)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, 0 < d n ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (P : Fin (k n) → Ω → Path),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧
        (∀ i, HasLaw (P i) wiener μ) ∧
        iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ ∧
        μ.real {ω | d n < pathError f (x n) (w n) J (X ω) (fun i => P i ω)} ≤ d n := by
  let Q := fun (n : ℕ) (e : ℝ) =>
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (P : Fin (k n) → Ω → Path),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧
        (∀ i, HasLaw (P i) wiener μ) ∧
        iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ ∧
        μ.real {ω | ¬goodApprox f (x n) (w n) J (X ω) (fun i => P i ω) e} ≤ e
  obtain ⟨d,hd,hQ⟩ := choose_errors Q (fun _ he => empirical_coupling hf hc ha hJ hw hx he he)
  refine ⟨d,hd,?_⟩
  filter_upwards [hQ,width_window hc zero_lt_one hw] with n hn hpos
  obtain ⟨hε,Ω,m,μ,prob,X,P,hX,hP,hi,herr⟩ := hn
  refine ⟨hε,Ω,m,μ,prob,X,P,hX,hP,hi,le_trans (measureReal_mono ?_) herr⟩
  exact fun _ hgt h => not_lt_of_ge (goodApprox.bound h hpos.2.1) hgt

end OracleCount.Penalised.Local
