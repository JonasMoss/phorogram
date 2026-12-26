import PilotLower

/-! Theorem 2(a) of `oracle/notes/grid-pilots.md`: the axioms and the statements. -/

open MeasureTheory Set Filter Real OracleCount OracleCount.PilotLower OracleCount.PilotFine
open OracleCount.GridGeneral OracleCount.GeneralPilot OracleCount.KernelSlope
open OracleCount.FrequencyRule
open scoped Topology

#print axioms pilot_lower_all
#print axioms pilot_lower_probability
#print axioms condS_lower
#print axioms condS_order
#print axioms condS_vs_oracle
#print axioms kernel_order
#print axioms kernel_vs_oracle
#print axioms kernel_lower_all
#print axioms cv_order
#print axioms cv_both

variable {f : ℝ → ℝ} {dn : ℕ → ℕ} {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {rn : ℕ → ℝ → ℝ}
  {ν : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {b₁ b₂ : ℕ → ℝ} {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ}

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D ε : ℝ, 0 < c ∧ 1 ≤ D ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^d →
    (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) → ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
    ∀ r, MemLp r 2 unitVol → ∫ x in (0:ℝ)..1, r x ^ 2 ≤ ε →
    (iidLaw (densLaw f) n).real {X | ∃ a : ℕ → ℝ, ∃ p,
      ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ ε*2^d ∧ SlopeNear f p r d a ∧
      gridMinOf p G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ :=
  pilot_lower_all h h0 hne E hδ

example {pil : ∀ n : ℕ, (Fin n → ℝ) → Set (ℝ → ℝ)} {rn : ℕ → ℝ → ℝ}
    {dn : ℕ → ℕ} {an : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℝ} (h : H1Density f)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hr : ∀ n, MemLp (rn n) 2 unitVol)
    (hr0 : Tendsto (fun n => ∫ x in (0:ℝ)..1, rn n x ^ 2) atTop (𝓝 0))
    (ha : ∀ η : ℝ, 0 < η → Tendsto (fun n => (iidLaw (densLaw f) n).real
      {X | ¬ (∑ i ∈ Finset.range (2^dn n), an n X i ^ 2 ≤ η*2^dn n ∧
        ∀ p ∈ pil n X, SlopeNear f p (rn n) (dn n) (an n X))}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (iidLaw (densLaw f) n).real
        {X | ∃ p ∈ pil n X, gridMinOf p G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ :=
  pilot_lower_probability h h0 hne E hd hr hr0 ha hδ

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hS : CondS f g (fun n => 2^dn n) rn ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | gridMinOf (g n X) G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ :=
  condS_lower h h0 hne E hd hS hδ

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hS : CondS f g (fun n => 2^dn n) rn ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ gridMinOf (g n X) G X ∧
          gridMaxOf (g n X) G X ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)))} ≤ δ :=
  condS_order h h0 hne E hd hS hδ

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hS : CondS f g (fun n => 2^dn n) rn ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (gridMaxOf f G X ≤ C*gridMinOf (g n X) G X ∧
          gridMaxOf (g n X) G X ≤ C*gridMinOf f G X)} ≤ δ :=
  condS_vs_oracle h h0 hne E hd hS hδ

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (E : ℝ) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n) (hb0 : Tendsto b₂ atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop) (hbh : ∀ n X, 0 < bh n X)
    (hr : Tendsto (fun n => sampleLaw f n {X | bh n X ∉ Icc (b₁ n) (b₂ n)}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ gridMinOf (kernelPilot (bh n X) X) G X ∧
          gridMaxOf (kernelPilot (bh n X) X) G X ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)))} ≤ δ :=
  kernel_order h h0 hne E hb hb' hb0 hnb hbh hr hδ

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (E : ℝ) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n) (hb0 : Tendsto b₂ atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop) (hbh : ∀ n X, 0 < bh n X)
    (hr : Tendsto (fun n => sampleLaw f n {X | bh n X ∉ Icc (b₁ n) (b₂ n)}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (gridMaxOf f G X ≤ C*gridMinOf (kernelPilot (bh n X) X) G X ∧
          gridMaxOf (kernelPilot (bh n X) X) G X ≤ C*gridMinOf f G X)} ≤ δ :=
  kernel_vs_oracle h h0 hne E hb hb' hb0 hnb hbh hr hδ

example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (E : ℝ) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n) (hb0 : Tendsto b₂ atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real {X | ∃ b ∈ Icc (b₁ n) (b₂ n),
        gridMinOf (kernelPilot b X) G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ :=
  kernel_lower_all h h0 hne E hb hb' hb0 hnb hδ

/-- The bandwidth is a minimizer of the cross-validation criterion, see `PilotCvCheck`. -/
example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (E : ℝ) (hbh : ∀ n X, PilotCv.CvMin X (bh n X)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (gridMaxOf f G X ≤ C*gridMinOf (kernelPilot (bh n X) X) G X ∧
          gridMaxOf (kernelPilot (bh n X) X) G X ≤ C*gridMinOf f G X)} ≤ δ :=
  cv_both h h0 hne E hbh hδ
