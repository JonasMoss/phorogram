module

public import RegularSecond.LineSpline.Assemble
public import RegularSecond.LineSpline.Kernel

/-! # From Ω to its interior

Nothing depends on the value of the density at 0, so f and f' are replaced by functions that vanish off
the open set U. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {Ω U : Set ℝ} {f f' g v : ℝ → ℝ} {C c δ : ℝ} {k : ℝ → ℝ → ℝ} {m n : ℕ}

theorem Pair.ae_eq (P : Pair Ω U) (h : ∀ x ∉ Ω, f x = 0) : U.indicator f =ᵐ[volume] f := by
  classical
  filter_upwards [P.ae] with x hx
  by_cases hU : x ∈ U
  · exact indicator_of_mem hU f
  · rw [indicator_of_notMem hU, h x fun hc => hU (hx hc)]

theorem Pair.restrict (P : Pair Ω U) : volume.restrict U = volume.restrict Ω := by
  refine Measure.restrict_congr_set ?_
  filter_upwards [P.ae] with x hx
  exact ⟨fun h => P.sub h, hx⟩

/-- The data on U. -/
theorem exists_dens (P : Pair Ω U) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f') :
    ∃ v C, Dens U (U.indicator f) v C ∧ v =ᵐ[volume] f' := by
  classical
  obtain ⟨C, hC⟩ := hs
  have hU := P.dom
  have hm := hf.slope.aestronglyMeasurable
  set g := hm.mk f' with hg
  have hgm : Measurable g := hm.stronglyMeasurable_mk.measurable
  have hge : g =ᵐ[volume] f' := hm.ae_eq_mk.symm
  set v := U.indicator g with hv
  have he : v =ᵐ[volume] f' := by
    filter_upwards [P.ae_eq fun x hx => (hf.outside x hx).2, hge] with x h1 h2
    rw [← h1, hv]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx, h2]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hfe := P.ae_eq (f := f) fun x hx => (hf.outside x hx).1
  have hvsq : MemLp v 2 volume := hf.slope.ae_eq he.symm
  refine ⟨v, |C|, ⟨hU, ⟨hf.sq.ae_eq hfe.symm, hvsq, fun x hx => indicator_of_notMem hx _,
    fun x hx => indicator_of_notMem hx _, fun x hx y hy => ?_⟩,
    ⟨hgm.indicator hU.meas, hvsq, fun x hx => indicator_of_notMem hx _, abs_nonneg C, fun t ht => ?_⟩,
    fun x => indicator_nonneg (fun x _ => hf.nonneg x) x, hf.integrable.congr hfe.symm, ?_⟩, he⟩
  · rw [indicator_of_mem hx, indicator_of_mem hy, hf.ftc x (P.sub hx) y (P.sub hy)]
    exact intervalIntegral.integral_congr_ae (he.mono fun t h _ => h.symm)
  · have h1 : (fun x => v (x + t)) =ᵐ[volume] fun x => f' (x + t) :=
      (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp he
    rw [P.restrict]
    refine (le_of_eq (integral_congr_ae (ae_restrict_of_ae ?_))).trans ((hC t ht).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) ht.1.le))
    filter_upwards [he, h1] with x h2 h3
    rw [h2, h3]
  · rw [integral_congr_ae hfe]; exact hf.mass

/-! Nothing changes under a null set. -/

theorem law_congr (h : f =ᵐ[volume] g) (n : ℕ) : sampleLaw f n = sampleLaw g n := by
  have : (volume.withDensity fun x => ENNReal.ofReal (f x)) = volume.withDensity fun x =>
      ENNReal.ofReal (g x) := withDensity_congr_ae (h.mono fun x hx => by simp only [hx])
  unfold sampleLaw; rw [this]

theorem loss_congr (h : f =ᵐ[volume] g) (m : ℕ) (X : Fin n → ℝ) : lossAt f m X = lossAt g m X :=
  integral_congr_ae (h.mono fun x hx => by simp only [hx])

theorem risk_congr (h : f =ᵐ[volume] g) (n m : ℕ) : riskAt f n m = riskAt g n m := by
  have e (X : Fin n → ℝ) : loss f (1 / m) 0 X = loss g (1 / m) 0 X := loss_congr h m X
  rw [riskAt, riskAt, risk, risk, law_congr h]
  simp only [e]

theorem sq_congr (h : f =ᵐ[volume] g) : ∫ x, f x ^ 2 = ∫ x, g x ^ 2 :=
  integral_congr_ae (h.mono fun x hx => by simp only [hx])

theorem count_congr (h : f' =ᵐ[volume] v) (n : ℕ) : lineCount f' n = lineCount v n := by
  rw [lineCount, lineCount, sq_congr h]

theorem scale_congr (h : f =ᵐ[volume] g) (h' : f' =ᵐ[volume] v) (n : ℕ) :
    lineScale f f' n = lineScale g v n := by
  rw [lineScale, lineScale, count_congr h', sq_congr h]

theorem moment_congr (h : f =ᵐ[volume] g) {θ : ℝ} (H : LogMoment f θ) : LogMoment g θ :=
  H.congr (h.mono fun x hx => by simp only [hx])

/-! The criteria. -/

theorem cut_ae (P : Pair Ω U) (H : SplineKernel Ω δ k) {y : ℝ} (hy : y ∈ U) :
    (fun x => cut U k x y) =ᵐ[volume] fun x => k x y := by
  filter_upwards [P.ae] with x hx
  by_cases hU : x ∈ U
  · exact cut_in hU hy
  · rw [(H.spline y (P.sub hy)).outside x fun hc => hU (hx hc)]
    simp [cut, hU]

theorem crit_cut (P : Pair Ω U) (H : SplineKernel Ω δ k) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ U) (m : ℕ) :
    lineCrit k m X = lineCrit (cut U k) m X := by
  refine integral_congr_ae ?_
  have h : ∀ᵐ x, ∀ i : Fin n, cut U k x (X i) = k x (X i) := ae_all_iff.mpr fun i => cut_ae P H (hX i)
  filter_upwards [h] with x hx
  simp only [linePilot, hx]

theorem critOut_cut (P : Pair Ω U) (H : SplineKernel Ω δ k) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ U)
    (m : ℕ) : lineCritOut k m X = lineCritOut (cut U k) m X := by
  have h (j : Fin n) (x : ℝ) : avg (fun u => k u (X j)) (1 / m) 0 x =
      avg (fun u => cut U k u (X j)) (1 / m) 0 x := by
    rw [avg, avg, mass, mass]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae (cut_ae P H (hX j)).symm)
  simp only [lineCritOut, h]

end OracleCount.RegularSecond.LineSpline
