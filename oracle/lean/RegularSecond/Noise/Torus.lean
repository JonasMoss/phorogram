module

public import Mathlib

/-! # Two multiples of one phase: characters and continuous functions

For integers m, m' such that every nontrivial combination cm + dm' leaves every finite set, the
points (mx, m'x) become uniform on the torus, tested against products of bounded functions and any
integrable weight. Characters are explicit and everything else is approximation in L¹, since
x ↦ mx preserves the measure of the circle. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

local notation "𝕋" => UnitAddCircle

variable {ι : Type*} {l : Filter ι} {p q : ι → ℤ}

/-- No nontrivial integer combination stays in a finite set. -/
def Free (l : Filter ι) (p q : ι → ℤ) : Prop :=
  (∀ᶠ i in l, p i ≠ 0) ∧ (∀ᶠ i in l, q i ≠ 0) ∧
    ∀ c d : ℤ, (c ≠ 0 ∨ d ≠ 0) → ∀ e : ℤ, ∀ᶠ i in l, c * p i + d * q i ≠ e

theorem tendsto_of_approx {I : ι → ℂ} {L : ℂ} (h : ∀ ε > (0:ℝ), ∃ (J : ι → ℂ) (M : ℂ),
    Tendsto J l (𝓝 M) ∧ (∀ᶠ i in l, ‖I i - J i‖ ≤ ε) ∧ ‖M - L‖ ≤ ε) : Tendsto I l (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, M, h1, h2, h3⟩ := h (ε / 4) (by positivity)
  filter_upwards [h2, Metric.tendsto_nhds.mp h1 (ε / 4) (by positivity)] with i hi hj
  rw [dist_eq_norm] at hj ⊢
  calc ‖I i - L‖ = ‖(I i - J i) + (J i - M) + (M - L)‖ := by congr 1; ring
    _ ≤ ‖I i - J i‖ + ‖J i - M‖ + ‖M - L‖ := norm_add₃_le
    _ < ε := by linarith

/-- The trilinear integral. -/
def tri (u g g' : 𝕋 → ℂ) (m m' : ℤ) : ℂ := ∫ x : 𝕋, u x * g (m • x) * g' (m' • x)

theorem mp_smul {m : ℤ} (hm : m ≠ 0) : MeasurePreserving (fun x : 𝕋 => m • x) :=
  Measure.measurePreserving_zsmul volume hm

theorem integral_smul_eq {m : ℤ} (hm : m ≠ 0) {g : 𝕋 → ℂ} (hg : AEStronglyMeasurable g) :
    ∫ x : 𝕋, g (m • x) = ∫ x, g x := by
  have h := mp_smul hm
  rw [← integral_map h.measurable.aemeasurable (by rwa [h.map_eq]), h.map_eq]

theorem integral_fourier (n : ℤ) : ∫ x : 𝕋, (AddCircle.fourier n x : ℂ) = if n = 0 then 1 else 0 := by
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := 1) n) 0
  have hv : (volume : Measure 𝕋) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [hv]
  simpa [AddCircle.fourierCoeff, Pi.single_apply, eq_comm] using h

/-- Limits of bounded linear functionals of continuous functions need only be checked on
characters. -/
theorem limit_of_fourier (T : ι → C(𝕋, ℂ) → ℂ) (S : C(𝕋, ℂ) → ℂ) {B : ℝ}
    (hT : ∀ᶠ i in l, (∀ u v, T i (u + v) = T i u + T i v) ∧ (∀ (c : ℂ) u, T i (c • u) = c * T i u) ∧
      ∀ u, ‖T i u‖ ≤ B * ‖u‖)
    (hS : (∀ u v, S (u + v) = S u + S v) ∧ (∀ (c : ℂ) u, S (c • u) = c * S u) ∧
      ∀ u, ‖S u‖ ≤ B * ‖u‖)
    (h : ∀ n : ℤ, Tendsto (fun i => T i (AddCircle.fourier n)) l (𝓝 (S (AddCircle.fourier n)))) (u : C(𝕋, ℂ)) :
    Tendsto (fun i => T i u) l (𝓝 (S u)) := by
  have hsub {R : C(𝕋, ℂ) → ℂ} (h1 : ∀ u v, R (u + v) = R u + R v)
      (h2 : ∀ (c : ℂ) u, R (c • u) = c * R u) (u v : C(𝕋, ℂ)) : R u - R v = R (u - v) := by
    rw [sub_eq_add_neg u v, h1, ← neg_one_smul ℂ v, h2]; ring
  have hs (v : C(𝕋, ℂ)) (hv : v ∈ Submodule.span ℂ (range (@AddCircle.fourier 1))) :
      Tendsto (fun i => T i v) l (𝓝 (S v)) := by
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h n
    | zero =>
      have h0 : S 0 = 0 := by
        have := hS.1 0 0
        rwa [add_zero, left_eq_add] at this
      rw [h0]
      refine tendsto_const_nhds.congr' (hT.mono fun i hi => ?_)
      have := hi.1 0 0
      rw [add_zero, left_eq_add] at this
      exact this.symm
    | add x y _ _ hx hy =>
      rw [hS.1]
      exact (hx.add hy).congr' (hT.mono fun i hi => (hi.1 x y).symm)
    | smul c x _ hx =>
      rw [hS.2.1]
      exact (hx.const_mul c).congr' (hT.mono fun i hi => (hi.2.1 c x).symm)
  refine tendsto_of_approx fun ε hε => ?_
  have hu : u ∈ closure (Submodule.span ℂ (range (@AddCircle.fourier 1)) : Set C(𝕋, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp hu (ε / (|B| + 1)) (by positivity)
  have hb : B * ‖u - v‖ ≤ ε := by
    rw [dist_eq_norm] at hd
    calc B * ‖u - v‖ ≤ (|B| + 1) * (ε / (|B| + 1)) := by
          refine mul_le_mul ?_ hd.le (norm_nonneg _) (by positivity)
          linarith [le_abs_self B]
      _ = ε := by field_simp
  refine ⟨fun i => T i v, S v, hs v hv, hT.mono fun i hi => ?_, ?_⟩
  · rw [hsub hi.1 hi.2.1]; exact (hi.2.2 _).trans hb
  · rw [← norm_neg, neg_sub, hsub hS.1 hS.2.1]; exact (hS.2.2 _).trans hb

theorem cont_integrable (u : C(𝕋, ℂ)) : Integrable u :=
  u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem norm_integral_cont (u : C(𝕋, ℂ)) : ‖∫ x, u x‖ ≤ ‖u‖ := by
  refine (norm_integral_le_of_norm_le_const (.of_forall u.norm_coe_le_norm)).trans_eq ?_
  rw [measureReal_def, UnitAddCircle.measure_univ, ENNReal.toReal_one, mul_one]

/-- u(x) g(mx) g'(m'x) as a continuous function. -/
def triC (u g g' : C(𝕋, ℂ)) (m m' : ℤ) : C(𝕋, ℂ) :=
  ⟨fun x => u x * g (m • x) * g' (m' • x), by fun_prop⟩

theorem triC_norm (u g g' : C(𝕋, ℂ)) (m m' : ℤ) : ‖triC u g g' m m'‖ ≤ ‖u‖ * ‖g‖ * ‖g'‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  simp only [triC, ContinuousMap.coe_mk, norm_mul]
  gcongr <;> exact ContinuousMap.norm_coe_le_norm _ _

theorem tri_cont (hf : Free l p q) (u g g' : C(𝕋, ℂ)) :
    Tendsto (fun i => tri u g g' (p i) (q i)) l
      (𝓝 ((∫ x, u x) * (∫ x, g x) * ∫ x, g' x)) := by
  have hb (u g g' : C(𝕋, ℂ)) (m m') : ‖tri u g g' m m'‖ ≤ ‖u‖ * ‖g‖ * ‖g'‖ :=
    (norm_integral_cont (triC u g g' m m')).trans (triC_norm _ _ _ _ _)
  have hi (u g g' : C(𝕋, ℂ)) (m m' : ℤ) :
      Integrable fun x => u x * g (m • x) * g' (m' • x) := cont_integrable (triC u g g' m m')
  have hS (u g g' : C(𝕋, ℂ)) : ‖(∫ x, u x) * (∫ x, g x) * ∫ x, g' x‖ ≤ ‖u‖ * ‖g‖ * ‖g'‖ := by
    rw [norm_mul, norm_mul]
    gcongr <;> exact norm_integral_cont _
  have ha (u v : C(𝕋, ℂ)) : ∫ x, (u + v) x = (∫ x, u x) + ∫ x, v x :=
    integral_add (cont_integrable u) (cont_integrable v)
  have hc (c : ℂ) (u : C(𝕋, ℂ)) : ∫ x, (c • u) x = c * ∫ x, u x := integral_const_mul c _
  have h1 (c a b : ℤ) : Tendsto (fun i => tri (AddCircle.fourier c) (AddCircle.fourier a) (AddCircle.fourier b) (p i) (q i)) l
      (𝓝 ((∫ x : 𝕋, (AddCircle.fourier c x : ℂ)) * (∫ x : 𝕋, (AddCircle.fourier a x : ℂ)) * ∫ x : 𝕋, (AddCircle.fourier b x : ℂ))) := by
    have e (m m' : ℤ) : tri (AddCircle.fourier c) (AddCircle.fourier a) (AddCircle.fourier b) m m' =
        if c + a * m + b * m' = 0 then 1 else 0 := by
      rw [← integral_fourier, tri]
      congr 1; ext x
      rw [AddCircle.fourier_add, AddCircle.fourier_add]
      simp only [AddCircle.fourier_apply, mul_smul]
    simp only [e, integral_fourier]
    by_cases hab : a ≠ 0 ∨ b ≠ 0
    · refine tendsto_const_nhds.congr' ((hf.2.2 a b hab (-c)).mono fun i hi => ?_)
      have hn : ¬ c + a * p i + b * q i = 0 := fun h => hi (by linarith)
      simp only [hn, ite_false]
      rcases hab with h | h <;> simp [h]
    · push Not at hab
      simp only [hab.1, hab.2, zero_mul, add_zero, ite_true, mul_one]
      exact tendsto_const_nhds
  have h2 (c a : ℤ) := limit_of_fourier (l := l) (B := ‖(AddCircle.fourier c : C(𝕋, ℂ))‖ * ‖(AddCircle.fourier a : C(𝕋, ℂ))‖)
    (fun i g' => tri (AddCircle.fourier c) (AddCircle.fourier a) g' (p i) (q i)) 
    (fun g' => (∫ x : 𝕋, (AddCircle.fourier c x : ℂ)) * (∫ x : 𝕋, (AddCircle.fourier a x : ℂ)) * ∫ x, g' x)
    (.of_forall fun i => ⟨fun u v => ?_, fun c u => ?_, fun u => hb _ _ _ _ _⟩)
    ⟨fun u v => ?_, fun c u => ?_, fun u => hS _ _ _⟩ (h1 c a)
  have h3 (c : ℤ) (g' : C(𝕋, ℂ)) := limit_of_fourier (l := l) (B := ‖(AddCircle.fourier c : C(𝕋, ℂ))‖ * ‖g'‖)
    (fun i g => tri (AddCircle.fourier c) g g' (p i) (q i)) 
    (fun g => (∫ x : 𝕋, (AddCircle.fourier c x : ℂ)) * (∫ x, g x) * ∫ x, g' x)
    (.of_forall fun i => ⟨fun u v => ?_, fun c u => ?_, fun u => (hb _ _ _ _ _).trans_eq (by ring)⟩)
    ⟨fun u v => ?_, fun c u => ?_, fun u => (hS _ _ _).trans_eq (by ring)⟩ (fun a => h2 c a g')
  · exact limit_of_fourier (l := l) (B := ‖g‖ * ‖g'‖)
      (fun i u => tri u g g' (p i) (q i)) (fun u => (∫ x, u x) * (∫ x, g x) * ∫ x, g' x)
      (.of_forall fun i => ⟨fun u v => by
        simp only [tri, _root_.add_apply, add_mul]
        exact integral_add (hi _ _ _ _ _) (hi _ _ _ _ _), fun c u => by
        simp only [tri, _root_.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul _ _, fun u => (hb _ _ _ _ _).trans_eq (by ring)⟩)
      ⟨fun u v => by rw [ha]; ring, fun c u => by rw [hc]; ring,
        fun u => (hS _ _ _).trans_eq (by ring)⟩ (fun c => h3 c g' g) u
  all_goals first
    | (rw [ha]; ring)
    | (rw [hc]; ring)
    | (simp only [tri, _root_.add_apply, add_mul, mul_add]
       exact integral_add (hi _ _ _ _ _) (hi _ _ _ _ _))
    | (simp only [tri, _root_.smul_apply, smul_eq_mul]
       rw [← integral_const_mul]
       congr 1; ext x; ring)

end OracleCount.RegularSecond.Noise
