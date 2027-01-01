import Greedy.GrownStop
import Greedy.GrownOnly

/-!
# The expected loss of the stopped tree

`weights_mean` bounds the expected weight of the rough cells by the probabilities for one cell.
`scales_risk` puts this into `stop_loss`.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {f g : ℝ → ℝ} {b B K : ℝ}

/-- An event for the counts, with a weight. -/
theorem event_mean (hf : Dens f g) {n : ℕ} (hn : 0 < n) (Q : (ℕ → ℝ) → Prop)
    [DecidablePred Q] {c p : ℝ} (hc : 0 ≤ c)
    (hp : (iidLaw uniformTime n).real {y | Q (tal y)} ≤ p) :
    Integrable (fun Y => if Q (tal (unif f Y)) then c else 0) (iidLaw (densLaw f) n) ∧
      ∫ Y, (if Q (tal (unif f Y)) then c else 0) ∂iidLaw (densLaw f) n ≤ c*p := by
  have := hf.prob
  have mS : MeasurableSet {y : Fin n → ℝ | Q (tal y)} := tal_measurable hn Q
  have hU := uniform_law hf n
  have mS' : MeasurableSet (unif f ⁻¹' {y : Fin n → ℝ | Q (tal y)}) := hU.measurable mS
  have e : (fun Y => if Q (tal (unif f Y)) then c else 0) =
      (unif f ⁻¹' {y : Fin n → ℝ | Q (tal y)}).indicator fun _ => c := by
    funext Y; simp [indicator]
  rw [e]
  refine ⟨(integrable_const _).indicator mS', ?_⟩
  rw [integral_indicator_const _ mS', smul_eq_mul, hU.measureReal_preimage mS.nullMeasurableSet,
    mul_comm]
  gcongr

variable {n u J J' m : ℕ} {H₁ x θ V₀ : ℝ} {V : ℕ → ℝ}

theorem weights_mean (hf : Dens f g) (hn : 0 < n) (hH : 0 ≤ H₁) {p₁ : ℝ} {p : ℕ → ℝ}
    (h1 : ∀ k, (iidLaw uniformTime n).real {y | RoughPeak n u J J' x θ V₀ (tal y) k} ≤ p₁)
    (h2 : ∀ i < m, ∀ k ≤ n,
      (iidLaw uniformTime n).real {y | Rough n u (V i) (2^(J'+(i+1))*u) (tal y) k} ≤ p i) :
    Integrable (fun Y => ∑ k ∈ Finset.range (n/u+1), weight n u J J' m H₁ x θ V₀ V (tal (unif f Y)) k)
      (iidLaw (densLaw f) n) ∧
    ∫ Y, ∑ k ∈ Finset.range (n/u+1), weight n u J J' m H₁ x θ V₀ V (tal (unif f Y)) k
      ∂iidLaw (densLaw f) n ≤
        (n/u+1 : ℕ)*(H₁^3*p₁ + ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*p i) := by
  classical
  have one (k : ℕ) (hk : k ∈ Finset.range (n/u+1)) :
      Integrable (fun Y => weight n u J J' m H₁ x θ V₀ V (tal (unif f Y)) k) (iidLaw (densLaw f) n) ∧
      ∫ Y, weight n u J J' m H₁ x θ V₀ V (tal (unif f Y)) k ∂iidLaw (densLaw f) n ≤
        H₁^3*p₁ + ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*p i := by
    have hk' : k*u ≤ n := (Nat.mul_le_mul_right u
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans (Nat.div_mul_le_self n u)
    have a1 := event_mean hf hn (fun τ => RoughPeak n u J J' x θ V₀ τ (k*u)) (c := H₁^3)
      (by positivity) (h1 (k*u))
    have a2 (i : ℕ) (hi : i ∈ Finset.range m) := event_mean hf hn
      (fun τ => Rough n u (V i) (2^(J'+(i+1))*u) τ (k*u)) (c := (2^(i+1)*H₁)^3) (by positivity)
      (h2 i (Finset.mem_range.mp hi) (k*u) hk')
    have i2 := integrable_finsetSum _ fun i hi => (a2 i hi).1
    have e : (fun Y : Fin n → ℝ => weight n u J J' m H₁ x θ V₀ V (tal (unif f Y)) k) = fun Y =>
        (if RoughPeak n u J J' x θ V₀ (tal (unif f Y)) (k*u) then H₁^3 else 0) +
        ∑ i ∈ Finset.range m, if Rough n u (V i) (2^(J'+(i+1))*u) (tal (unif f Y)) (k*u) then
          (2^(i+1)*H₁)^3 else 0 := by
      funext Y; unfold weight; congr! 1
    rw [e]
    refine ⟨a1.1.add i2, ?_⟩
    rw [integral_add a1.1 i2, integral_finsetSum _ fun i hi => (a2 i hi).1]
    exact add_le_add a1.2 (Finset.sum_le_sum fun i hi => (a2 i hi).2)
  refine ⟨integrable_finsetSum _ fun k hk => (one k hk).1, ?_⟩
  rw [integral_finsetSum _ fun k hk => (one k hk).1]
  refine (Finset.sum_le_sum fun k hk => (one k hk).2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The expected loss, for sizes that fit.** -/
theorem scales_risk (hf : H1Density f) (h : Shape (ext f) b B K) {κ : ℝ}
    (hs : SlopeOn (ext f) 0 1 κ) :
    ∃ a β Λ A w₀ : ℝ, 0 < a ∧ 0 < β ∧ β ≤ 1/2 ∧ 0 < Λ ∧ 0 ≤ A ∧ 0 < w₀ ∧
      ∀ {n u J J' m : ℕ} {w ρ H₁ H θ V₀ x q p₁ : ℝ} {V p : ℕ → ℝ}, 2 ≤ n →
      Scales n u J J' m b B a β Λ w ρ H₁ H θ V₀ V → 0 < ρ → ρ ≤ 1 → ρ ≤ w₀ → 1 ≤ n*(β*ρ) →
      (2:ℝ)^J'*u+u ≤ n*b*q → 0 ≤ q →
      (∀ k, (iidLaw uniformTime n).real {y | RoughPeak n u J J' x θ V₀ (tal y) k} ≤ p₁) →
      (∀ i < m, ∀ k ≤ n,
        (iidLaw uniformTime n).real {y | Rough n u (V i) (2^(J'+(i+1))*u) (tal y) k} ≤ p i) →
      ∀ s : ∀ X : List ℝ, Cut X → Cut X → ℝ, (∀ X, s X = lsScore ∨ s X = logScore) →
        RiskLe f n (2*K^2*(ρ^2 + 2*((n/u+1 : ℕ)*(H₁^3*p₁ +
            ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*p i)) + H₁^2*(q+H₁) + H₁^3*(2+2/(β*H))) +
          2*(A/(n*(β*ρ)))) fun X => BestCart f (s X) (realRule w) := by
  obtain ⟨g, hD⟩ : ∃ g, Dens (ext f) g := ⟨_, hf.dens⟩
  obtain ⟨a, β, Λ, ha, hβ, hβ1, hΛ, H⟩ := stop_loss h hs
  obtain ⟨A, hA, w₀, hw₀, hw₁, N⟩ := tree_noise hD
  have := hD.prob
  refine ⟨a, β, Λ, A, w₀, ha, hβ, hβ1, hΛ, hA, hw₀,
    fun {n u J J' m w ρ H₁ Hh θ V₀ x q p₁ V p} hn z hρ hρ1 hρw hnρ hq hq0 h1 h2 s hsc => ?_⟩
  obtain ⟨Z, i1, m1, a1⟩ := N n hn (β*ρ) (by positivity) (by nlinarith) hnρ
  obtain ⟨i2, m2⟩ := weights_mean (V := V) hD z.n0 z.H₁0.le h1 h2
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → ℝ) → ℝ, S = fun Y => ∑ k ∈ Finset.range (n/u+1),
    weight n u J J' m H₁ x θ V₀ V (tal (unif (ext f) Y)) k := ⟨_, rfl⟩
  rw [← hS] at i2 m2
  obtain ⟨R, hRd⟩ : ∃ R, R = ρ^2 + H₁^2*(q+H₁) + H₁^3*(2+2/(β*Hh)) := ⟨_, rfl⟩
  have i3 : Integrable (fun Y => 2*K^2*(R + 2*S Y))
    (iidLaw (densLaw (ext f)) n) := ((integrable_const _).add (i2.const_mul 2)).const_mul _
  have i4 : Integrable (fun Y => 2*K^2*(R + 2*S Y) + 2*Z Y) (iidLaw (densLaw (ext f)) n) :=
    i3.add (i1.const_mul 2)
  unfold RiskLe
  rw [← hf.law_ext]
  refine ⟨fun Y => 2*K^2*(R + 2*S Y) + 2*Z Y, i4, ?_, ?_⟩
  · rw [integral_add i3 (i1.const_mul 2),
      integral_const_mul, integral_const_mul, integral_add (integrable_const _) (i2.const_mul 2),
      integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have := h.lip_pos
    calc _ ≤ 2*K^2*(R + 2*((n/u+1 : ℕ)*(H₁^3*p₁ +
            ∑ i ∈ Finset.range m, (2^(i+1)*H₁)^3*p i))) + 2*(A/(n*(β*ρ))) := by gcongr
      _ = _ := by rw [hRd]; ring
  · have hns : NullSingletonClass (densLaw (ext f)) := ⟨fun x =>
      ((withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (μ := volume) x)⟩
    filter_upwards [a1, pi_ae_injective (μ := densLaw (ext f)) n, mem_unit hD n]
      with Y hY hinj hmem l r P hroot ⟨T, hT, hP⟩
    obtain ⟨P', p1, p2, p3⟩ := H (x := x) (hsc _) (by simp) (reads_tal h z.n0 hinj hmem) hroot z hρ
      hρ1 hq hq0 hT
    rw [treeLoss_ext hroot] at p3
    refine (hP.2 P' p1).trans (p3.trans ?_)
    have := hY l r P' hroot p2
    refine (add_le_add_right (mul_le_mul_of_nonneg_left this zero_le_two) _).trans (le_of_eq ?_)
    simp only [hRd, hS]; ring

end GrownTree
