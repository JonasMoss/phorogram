import SharpRisk.Weak
import SharpRisk.BlockCounts
import RandomCuts.NoTies

/-! # A limit theorem for functions that change with n

Weak convergence of laws, functions φ n that converge almost everywhere together with their
arguments, and dominating functions whose integrals converge. The limit need not be continuous. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [HasOuterApproxClosed E] [BorelSpace E]
  {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}

/-- Fatou's lemma for laws that converge weakly. -/
theorem fatou_varying (h : Tendsto μ atTop (𝓝 ν)) {φ : ℕ → E → ℝ} {φ' : E → ℝ}
    (hm : ∀ n, Measurable (φ n)) (hm' : Measurable φ') (h0 : ∀ n y, 0 ≤ φ n y) (h0' : ∀ y, 0 ≤ φ' y)
    (hc : ∀ᵐ y ∂(ν : Measure E), Tendsto (fun p : ℕ × E => φ p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (φ' y))) :
    ∫⁻ y, ENNReal.ofReal (φ' y) ∂(ν : Measure E) ≤
      liminf (fun n => ∫⁻ y, ENNReal.ofReal (φ n y) ∂(μ n : Measure E)) atTop := by
  have key (t : ℝ) : (ν : Measure E) {y | t < φ' y} ≤ liminf (fun n => (μ n : Measure E) {y | t < φ n y}) atTop := by
    let A (N : ℕ) : Set E := interior {z | ∀ n ≥ N, t < φ n z}
    have hA : Monotone A := fun a b hab => interior_mono fun z hz n hn => hz n (hab.trans hn)
    have h1 : {y | t < φ' y} ≤ᵐ[(ν : Measure E)] ⋃ N, A N := by
      filter_upwards [hc] with y hy (hty : t < φ' y)
      obtain ⟨s, hs, u, hu, H⟩ := Filter.eventually_prod_iff.mp (hy.eventually_const_lt hty)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hs
      exact mem_iUnion.mpr ⟨N, mem_interior_iff_mem_nhds.mpr (mem_of_superset hu fun z hz n hn => H (hN n hn) hz)⟩
    refine (measure_mono_ae h1).trans ?_
    rw [hA.measure_iUnion]
    refine iSup_le fun N => (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h isOpen_interior).trans ?_
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact measure_mono fun z hz => interior_subset hz n hn
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ h0') hm'.aemeasurable]
  simp_rw [fun n => lintegral_eq_lintegral_meas_lt (μ n : Measure E) (ae_of_all _ (h0 n)) (hm n).aemeasurable]
  refine (lintegral_mono fun t => key t).trans (lintegral_liminf_le fun n => ?_)
  exact Antitone.measurable fun a b hab => measure_mono fun y (hy : b < _) => hab.trans_lt hy

/-- Weak convergence, convergence of the functions, and domination. -/
theorem weak_varying (h : Tendsto μ atTop (𝓝 ν)) {φ G : ℕ → E → ℝ} {φ' G' : E → ℝ}
    (hm : ∀ n, Measurable (φ n)) (hm' : Measurable φ') (gm : ∀ n, Measurable (G n)) (gm' : Measurable G')
    (h0 : ∀ n y, 0 ≤ φ n y) (h0' : ∀ y, 0 ≤ φ' y) (hle : ∀ n y, φ n y ≤ G n y) (hle' : ∀ y, φ' y ≤ G' y)
    (hc : ∀ᵐ y ∂(ν : Measure E), Tendsto (fun p : ℕ × E => φ p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (φ' y)))
    (gc : ∀ᵐ y ∂(ν : Measure E), Tendsto (fun p : ℕ × E => G p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (G' y)))
    (hi : ∀ n, Integrable (G n) (μ n : Measure E)) (hi' : Integrable G' (ν : Measure E)) {b : ℕ → ℝ}
    (hb : ∀ n, ∫ y, G n y ∂(μ n : Measure E) ≤ b n) (hbl : Tendsto b atTop (𝓝 (∫ y, G' y ∂(ν : Measure E)))) :
    Tendsto (fun n => ∫ y, φ n y ∂(μ n : Measure E)) atTop (𝓝 (∫ y, φ' y ∂(ν : Measure E))) := by
  have dom {ρ : Measure E} {u U : E → ℝ} (mu : Measurable u) (hU : Integrable U ρ) (u0 : ∀ y, 0 ≤ u y)
      (uU : ∀ y, u y ≤ U y) : Integrable u ρ :=
    hU.mono' mu.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (u0 y)]; exact uU y)
  have i1 (n) := dom (hm n) (hi n) (h0 n) (hle n)
  have i2 := dom hm' hi' h0' hle'
  have low {ψ : ℕ → E → ℝ} {ψ' : E → ℝ} (m : ∀ n, Measurable (ψ n)) (m' : Measurable ψ')
      (p : ∀ n y, 0 ≤ ψ n y) (p' : ∀ y, 0 ≤ ψ' y)
      (c : ∀ᵐ y ∂(ν : Measure E), Tendsto (fun p : ℕ × E => ψ p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (ψ' y)))
      (hj : ∀ n, Integrable (ψ n) (μ n : Measure E)) (hj' : Integrable ψ' (ν : Measure E)) :
      ENNReal.ofReal (∫ y, ψ' y ∂(ν : Measure E)) ≤
        liminf (fun n => ENNReal.ofReal (∫ y, ψ n y ∂(μ n : Measure E))) atTop := by
    simp_rw [fun n => ofReal_integral_eq_lintegral_ofReal (hj n) (ae_of_all _ (p n))]
    rw [ofReal_integral_eq_lintegral_ofReal hj' (ae_of_all _ p')]
    exact fatou_varying h m m' p p' c
  refine SharpRisk.tendsto_of_two_liminf (v := fun n => ∫ y, (G n y - φ n y) ∂(μ n : Measure E))
    (v' := ∫ y, (G' y - φ' y) ∂(ν : Measure E)) (b := b) (fun n => integral_nonneg (h0 n))
    (fun n => integral_nonneg fun y => sub_nonneg.mpr (hle n y)) (low hm hm' h0 h0' hc i1 i2)
    (low (fun n => (gm n).sub (hm n)) (gm'.sub hm') (fun n y => sub_nonneg.mpr (hle n y))
      (fun y => sub_nonneg.mpr (hle' y)) ?_ (fun n => (hi n).sub (i1 n)) (hi'.sub i2)) (fun n => ?_) ?_
  · filter_upwards [hc, gc] with y a b using b.sub a
  · rw [integral_sub (hi n) (i1 n), add_sub_cancel]; exact hb n
  · rw [integral_sub hi' i2, add_sub_cancel]; exact hbl

end OracleCount.RandomCuts
