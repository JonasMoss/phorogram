import PilotFine

/-! Theorem 2(b) of `oracle/notes/grid-pilots.md`: the axioms and the statements. -/

open MeasureTheory Set Filter Real OracleCount OracleCount.PilotFine OracleCount.GridGeneral
open OracleCount.GeneralPilot OracleCount.KernelSlope OracleCount.FrequencyRule
open scoped Topology

#print axioms pilot_upper_all
#print axioms pilot_upper
#print axioms pilot_upper_probability
#print axioms pilot_vs_oracle
#print axioms condS_upper
#print axioms kernel_upper

variable {f : ℝ → ℝ} {R : ℝ}

/-- What the hypothesis on a pilot says. -/
example (p r : ℝ → ℝ) (d : ℕ) (a : ℕ → ℝ) : SlopeNear f p r d a ↔
    AbsolutelyContinuousOnInterval p 0 1 ∧
    ∀ᵐ x ∂unitVol, |deriv (fun y => p y - f y) x| ≤ r x + a (⌈x*2^d⌉₊ - 1) :=
  ⟨fun h => ⟨h.ac, h.bound⟩, fun h => ⟨h.1, h.2⟩⟩

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^d →
    (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) → ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
    ∀ r, MemLp r 2 unitVol → ∫ x in (0:ℝ)..1, r x ^ 2 ≤ R →
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M (iidLaw (densLaw f) n) ∧
      ∫ X, M X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, 0 ≤ M X ∧ ∀ a : ℕ → ℝ,
        ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        ∀ p, SlopeNear f p r d a → gridMaxOf p G X ≤ M X :=
  pilot_upper_all h h0 E hR

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
    ∀ r, MemLp r 2 unitVol → ∫ x in (0:ℝ)..1, r x ^ 2 ≤ R →
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M (iidLaw (densLaw f) n) ∧
      ∫ X, M X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ p, AbsolutelyContinuousOnInterval p 0 1 →
        (∀ᵐ x ∂unitVol, |deriv (fun y => p y - f y) x| ≤ r x) → gridMaxOf p G X ≤ M X :=
  pilot_upper h h0 E hR

example {pil : ∀ n : ℕ, (Fin n → ℝ) → Set (ℝ → ℝ)} {rn : ℕ → ℝ → ℝ}
    {dn : ℕ → ℕ} {an : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℝ} (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hr : ∀ n, MemLp (rn n) 2 unitVol) (hrR : ∀ᶠ n in atTop, ∫ x in (0:ℝ)..1, rn n x ^ 2 ≤ R)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real
      {X | ¬ (∑ i ∈ Finset.range (2^dn n), an n X i ^ 2 ≤ K*2^dn n ∧
        ∀ p ∈ pil n X, SlopeNear f p (rn n) (dn n) (an n X))} ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
      (iidLaw (densLaw f) n).real
        {X | ∃ p ∈ pil n X, C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) < gridMaxOf p G X} ≤ ε :=
  pilot_upper_probability h h0 E hd hr hrR ha hε

example {pil : ∀ n : ℕ, (Fin n → ℝ) → Set (ℝ → ℝ)} {rn : ℕ → ℝ → ℝ}
    {dn : ℕ → ℕ} {an : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℝ} (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hr : ∀ n, MemLp (rn n) 2 unitVol) (hrR : ∀ᶠ n in atTop, ∫ x in (0:ℝ)..1, rn n x ^ 2 ≤ R)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop, (iidLaw (densLaw f) n).real
      {X | ¬ (∑ i ∈ Finset.range (2^dn n), an n X i ^ 2 ≤ K*2^dn n ∧
        ∀ p ∈ pil n X, SlopeNear f p (rn n) (dn n) (an n X))} ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
      (iidLaw (densLaw f) n).real
        {X | ∃ p ∈ pil n X, C*gridMinOf f G X < gridMaxOf p G X} ≤ ε :=
  pilot_vs_oracle h h0 hne hd hr hrR ha hε

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) {dn : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {r : ℕ → ℝ → ℝ} {ν : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hS : CondS f g (fun n => 2^dn n) r ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
      (sampleLaw f n).real
        {X | C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) < gridMaxOf (g n X) G X} ≤ ε :=
  condS_upper h h0 E hd hS hε

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) {b₁ b₂ : ℕ → ℝ}
    (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n) (hb0 : Tendsto b₂ atTop (𝓝 0)) {a : ℝ}
    (ha : 0 < a) (hnb : ∀ᶠ n : ℕ in atTop, a ≤ n*b₁ n^3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
      (sampleLaw f n).real {X | ∃ b ∈ Icc (b₁ n) (b₂ n),
        C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) < gridMaxOf (kernelPilot b X) G X} ≤ ε :=
  kernel_upper h h0 E hb hb' hb0 ha hnb hε
