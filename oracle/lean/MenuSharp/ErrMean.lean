module

public import MenuSharp.BadKnots
public import MenuSharp.FarProb
public import PhiFinite.SumsBelowMean
import Mathlib.Tactic

/-! # The mean of the small terms

`err_mean`: the mean of the sum of `winErr` over all windows and both signs, from bounds for its
parts. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst)

variable {k N M : ℕ} {d e ρ s U Y h η η₁ Λ T A Kw : ℝ}

theorem lint_sgn (b : Bool) (F : (ℕ → ℝ) → ℝ≥0∞) :
    ∫⁻ f, F (sgn b f) ∂gaussLaw = ∫⁻ f, F f ∂gaussLaw := by
  cases b
  · exact lintegral_neg F
  · rfl

theorem lint_group (hk : 0 < k) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ f, F (groupSum k f) ∂gaussLaw = ∫⁻ g, F g ∂gaussLaw := by
  rw [← lintegral_map hF (groupSum_measurable k), gaussLaw_group hk]

theorem missVol_measurable {δ : ℝ} (hδ : 0 < δ) (he : 0 < e) (ρ s U Y h : ℝ) (N M c : ℕ) :
    Measurable (missVol δ e ρ s U Y h N M c) :=
  vol_measurable ((firm_measurable hδ he ρ Y h ∅ (c*N) N M).inter
    ((hasMild_measurable δ e ρ Y ∅ (c*N) N M).compl.preimage measurable_snd)) s U

theorem badFar_measurable (d T A Kw : ℝ) (k N J₁ L n c : ℕ) :
    MeasurableSet {f | BadFar d T A Kw k N J₁ L n c f} := by
  have h1 : {f | BadFar d T A Kw k N J₁ L n c f} =
      ⋃ τ ∈ (Finset.Ico (c*N) (c*N+N)).filter fun τ => 2*L ≤ τ,
      {f | FarEv (3*Kw) (T+4*A) (2*Kw*√(k*d)+2*A) (2*Kw*√(k*d)) (2*k) L J₁ n
        (τ/2) (k*τ) (groupSum (2*k) f) (noise (2*k) f)} := by
    ext f
    simp only [BadFar, mem_iUnion, mem_ofPred_eq, Finset.mem_filter, Finset.mem_Ico, exists_prop, and_assoc]
  rw [h1]
  refine Finset.measurableSet_biUnion _ fun τ _ => ?_
  have h2 : Measurable fun f : ℕ → ℝ => (groupSum (2*k) f, noise (2*k) f) :=
    (groupSum_measurable _).prodMk (noise_measurable _)
  have h3 := (farEv_measurable (3*Kw) (T+4*A) (2*Kw*√(k*d)+2*A) (2*Kw*√(k*d)) (2*k) L J₁ n
        (τ/2) (k*τ)).preimage h2
  exact h3

/-- The far event in one window. -/
theorem badFar_mean {J₁ L n : ℕ} {y : ℝ≥0∞} (hy : ∀ τ : ℕ, 2*L ≤ τ → gaussLaw {f | FarEv (3*Kw) (T+4*A)
      (2*Kw*√(k*d)+2*A) (2*Kw*√(k*d)) (2*k) L J₁ n (τ/2) (k*τ) (groupSum (2*k) f)
      (noise (2*k) f)} ≤ y) (c : ℕ) :
    gaussLaw {f | BadFar d T A Kw k N J₁ L n c f} ≤ N*y := by
  have h1 : {f | BadFar d T A Kw k N J₁ L n c f} ⊆
      ⋃ τ ∈ (Finset.Ico (c*N) (c*N+N)).filter fun τ => 2*L ≤ τ,
      {f | FarEv (3*Kw) (T+4*A) (2*Kw*√(k*d)+2*A) (2*Kw*√(k*d)) (2*k) L J₁ n
        (τ/2) (k*τ) (groupSum (2*k) f) (noise (2*k) f)} := by
    rintro f ⟨τ, h1, h2, h3, h4⟩
    exact mem_iUnion₂.2 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, h3⟩, h4⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun τ hτ => hy τ (Finset.mem_filter.1 hτ).2).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul' (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans_eq ?_)) le_rfl
  rw [Nat.card_Ico, Nat.add_sub_cancel_left]

open scoped Classical in
theorem err_alg {ι : Type*} (S : Finset ι) (t u : ℝ≥0∞) (a b : ι → ℝ≥0∞) (p : ι → Prop) :
    ∑ y ∈ S, (t*a y + u*(b y + if p y then 1 else 0)) =
      t*∑ y ∈ S, a y + u*(∑ y ∈ S, b y + ((S.filter p).card : ℝ≥0∞)) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_boole]

open scoped Classical in
/-- **The mean of the small terms**, for a partition K that depends on the path. bad is a bound of
the number of windows with a bad knot. -/
theorem err_mean {J₁ L n H R m : ℕ} (hk : 0 < k) (hd : 0 < d) (he : 0 < e) {K : (ℕ → ℝ) → Finset ℕ}
    {y₁ y₂ y₃ y₄ : ℝ≥0∞} {bad : (ℕ → ℝ) → ℝ≥0∞}
    (h1 : ∀ c < m, ∫⁻ g, nearVol (k*d) e ρ s U Y h ∅ N M c g ∂gaussLaw ≤ y₁)
    (h2 : ∫⁻ g, ∑ c ∈ Finset.range m, missVol (k*d) e ρ s U Y h N M c g ∂gaussLaw ≤ y₂)
    (h3 : ∀ c < m, gaussLaw {g | ¬ Quiet (k*d) Y (c*N) g} ≤ y₃)
    (h4 : ∀ c < m, gaussLaw {f | BadFar d T A Kw k N J₁ L n c f} ≤ y₄)
    (h5 : ∀ f, (((Finset.range m ×ˢ (Finset.univ : Finset Bool)).filter fun y =>
        BadCalm d e ρ Y η η₁ Λ k N M H R (K f) y.1 (sgn y.2 f)).card : ℝ≥0∞) ≤ bad f) :
    ∫⁻ f, ∑ y ∈ Finset.range m ×ˢ (Finset.univ : Finset Bool),
        winErr d e ρ s U Y h η η₁ Λ T A Kw k N M H R J₁ L n (K f) y.1 (sgn y.2 f) ∂gaussLaw ≤
      ENNReal.ofReal T*(2*(m*y₁ + y₂)) +
        ENNReal.ofReal T*ENNReal.ofReal U*(2*(m*(y₃ + y₄)) + ∫⁻ f, bad f ∂gaussLaw) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < k*d := mul_pos hk0 hd
  set Y' := Finset.range m ×ˢ (Finset.univ : Finset Bool)
  let F₁ (c : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ := nearVol (k*d) e ρ s U Y h ∅ N M c g +
    missVol (k*d) e ρ s U Y h N M c g
  let F₂ (c : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ := {g | ¬ Quiet (k*d) Y (c*N) g}.indicator 1 g
  let F₃ (c : ℕ) (f : ℕ → ℝ) : ℝ≥0∞ := {f | BadFar d T A Kw k N J₁ L n c f}.indicator 1 f
  have m0 (c : ℕ) := nearVol_measurable hδ he ρ s U Y h ∅ N M c
  have m0' (c : ℕ) := missVol_measurable hδ he ρ s U Y h N M c
  have m1 (c : ℕ) : Measurable (F₁ c) := (m0 c).add (m0' c)
  have m2 (c : ℕ) : Measurable (F₂ c) := measurable_one.indicator (quiet_measurable _ _ _)
  have m3 (c : ℕ) : Measurable (F₃ c) := measurable_one.indicator (badFar_measurable d T A Kw k N J₁ L n c)
  have mg := groupSum_measurable k
  have ms (b : Bool) : Measurable (sgn b) := by
    cases b
    · exact measurable_neg
    · exact measurable_id
  let G₁ (f : ℕ → ℝ) : ℝ≥0∞ := ∑ y ∈ Y', F₁ y.1 (groupSum k (sgn y.2 f))
  let G₂ (f : ℕ → ℝ) : ℝ≥0∞ := ∑ y ∈ Y', (F₂ y.1 (groupSum k (sgn y.2 f)) + F₃ y.1 (sgn y.2 f))
  have n1 : Measurable G₁ := Finset.measurable_fun_sum _ fun y _ => (m1 y.1).comp (mg.comp (ms y.2))
  have n2 : Measurable G₂ := Finset.measurable_fun_sum _ fun y _ =>
    ((m2 y.1).comp (mg.comp (ms y.2))).add ((m3 y.1).comp (ms y.2))
  have pt (f : ℕ → ℝ) : ∑ y ∈ Y', winErr d e ρ s U Y h η η₁ Λ T A Kw k N M H R J₁ L n (K f) y.1
      (sgn y.2 f) ≤ ENNReal.ofReal T*G₁ f + ENNReal.ofReal T*ENNReal.ofReal U*(G₂ f + bad f) := by
    have e1 : ∀ y ∈ Y', winErr d e ρ s U Y h η η₁ Λ T A Kw k N M H R J₁ L n (K f) y.1 (sgn y.2 f) =
        ENNReal.ofReal T*F₁ y.1 (groupSum k (sgn y.2 f)) + ENNReal.ofReal T*ENNReal.ofReal U*
          ((F₂ y.1 (groupSum k (sgn y.2 f)) + F₃ y.1 (sgn y.2 f)) +
            if BadCalm d e ρ Y η η₁ Λ k N M H R (K f) y.1 (sgn y.2 f) then 1 else 0) := by
      intro y _
      have e2 : F₂ y.1 (groupSum k (sgn y.2 f)) =
          if Quiet (k*d) Y (y.1*N) (groupSum k (sgn y.2 f)) then 0 else 1 := by
        simp only [F₂, indicator_apply, mem_ofPred_eq, Pi.one_apply, ite_not]
      have e3 : F₃ y.1 (sgn y.2 f) = if BadFar d T A Kw k N J₁ L n y.1 (sgn y.2 f) then 1 else 0 := by
        simp only [F₃, indicator_apply, mem_ofPred_eq, Pi.one_apply]
      rw [winErr, e2, e3]
      simp only [F₁]
      congr 2; ring
    rw [Finset.sum_congr rfl e1, err_alg]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (h5 f)))
  have two (F : ℕ → ℝ≥0∞) : ∑ y ∈ Y', F y.1 = 2*∑ c ∈ Finset.range m, F c := by
    rw [Finset.sum_product_right]; simp [two_mul]
  have i1 : ∫⁻ f, G₁ f ∂gaussLaw ≤ 2*(m*y₁ + y₂) := by
    rw [lintegral_finsetSum _ fun y _ => (m1 y.1).comp (mg.comp (ms y.2))]
    have e1 (y : ℕ × Bool) : ∫⁻ f, F₁ y.1 (groupSum k (sgn y.2 f)) ∂gaussLaw =
        ∫⁻ g, F₁ y.1 g ∂gaussLaw := by
      rw [lint_sgn y.2 fun f => F₁ y.1 (groupSum k f), lint_group hk (m1 y.1)]
    simp only [e1]
    rw [two fun c => ∫⁻ g, F₁ c g ∂gaussLaw]
    have e2 (c : ℕ) : ∫⁻ g, F₁ c g ∂gaussLaw = ∫⁻ g, nearVol (k*d) e ρ s U Y h ∅ N M c g ∂gaussLaw +
        ∫⁻ g, missVol (k*d) e ρ s U Y h N M c g ∂gaussLaw := lintegral_add_left (m0 c) _
    simp only [e2]
    rw [Finset.sum_add_distrib, ← lintegral_finsetSum _ fun c _ => m0' c]
    refine mul_le_mul' le_rfl (add_le_add ?_ h2)
    refine (Finset.sum_le_sum fun c hc => h1 c (Finset.mem_range.1 hc)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have i2 : ∫⁻ f, G₂ f ∂gaussLaw ≤ 2*(m*(y₃ + y₄)) := by
    rw [lintegral_finsetSum _ fun y _ => ((m2 y.1).comp (mg.comp (ms y.2))).add
      ((m3 y.1).comp (ms y.2))]
    have e1 (y : ℕ × Bool) : ∫⁻ f, (F₂ y.1 (groupSum k (sgn y.2 f)) + F₃ y.1 (sgn y.2 f)) ∂gaussLaw =
        ∫⁻ g, F₂ y.1 g ∂gaussLaw + ∫⁻ g, F₃ y.1 g ∂gaussLaw := by
      have h7 : Measurable fun f => F₃ y.1 (sgn y.2 f) := (m3 y.1).comp (ms y.2)
      rw [lintegral_add_right _ h7, lint_sgn y.2 (F₃ y.1),
        lint_sgn y.2 fun f => F₂ y.1 (groupSum k f), lint_group hk (m2 y.1)]
    simp only [e1]
    rw [two fun c => ∫⁻ g, F₂ c g ∂gaussLaw + ∫⁻ g, F₃ c g ∂gaussLaw]
    refine mul_le_mul' le_rfl ?_
    refine (Finset.sum_le_card_nsmul _ _ (y₃+y₄) fun c hc => ?_).trans (le_of_eq ?_)
    · have hc := Finset.mem_range.1 hc
      refine add_le_add ?_ ?_
      · rw [lintegral_indicator_one (quiet_measurable _ _ _)]; exact h3 c hc
      · rw [lintegral_indicator_one (badFar_measurable d T A Kw k N J₁ L n c)]; exact h4 c hc
    · rw [Finset.card_range, nsmul_eq_mul]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left (n1.const_mul _), lintegral_const_mul _ n1,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), lintegral_add_left n2]
  gcongr

end OracleCount.MenuSharp
